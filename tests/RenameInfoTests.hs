-- Copyright (c) 2026 Simon Horlick
--
-- This source code is licensed under the MIT license found in the
-- LICENSE file in the root directory of this source tree.
--
module RenameInfoTests (applyRenamed, renameInfoTests) where

import Control.Monad
import Control.Monad.IO.Class (liftIO)
import Data.List (sort)
import GHC
import System.Directory (canonicalizePath)
import System.FilePath
import System.IO.Temp (withSystemTempDirectory)
import Test.HUnit

import Fixity
import Retrie
import Retrie.CPP
import Retrie.ExactPrint (parseContent)
import Retrie.Monad
import Retrie.Options (defaultOptions, getTargetFiles)
import Retrie.Rewrites

-- | What a run with the renamer's help rewrites is in the @.renamer@ goldens.
renameInfoTests :: LibDir -> Test
renameInfoTests libdir = TestLabel "RenameInfo" $ TestList
  [ selectionTest libdir "a file is found however it qualifies a name"
      [RuleForward "Defs.sorted"]
      [ ( "Defs"
        , [ "module Defs where"
          , ""
          , "import qualified Data.List as L"
          , ""
          , "sorted :: [[Int]] -> [[Int]]"
          , "sorted = map L.sort"
          , ""
          , "{-# RULES \"sorted\" forall xss. map L.sort xss = sorted xss #-}"
          ]
        )
      , user "Same" "qualified Data.List as L" "L.sort"
      , user "Other" "qualified Data.List" "Data.List.sort"
      , user "Bare" "Data.List (sort)" "sort"
      , user "None" "Data.List (nub)" "nub"
      ]
      ["Bare", "Defs", "Other", "Same"]
  , selectionTest libdir "built-in syntax is not searched for by name"
      [TypeBackward "Defs.Many"]
      [ ( "Defs"
        , [ "module Defs where"
          , ""
          , "import qualified Data.Functor.Compose as C"
          , ""
          , "type Many = C.Compose Maybe []"
          ]
        )
      , ( "Other"
        , [ "module Other where"
          , ""
          , "import Data.Functor.Compose (Compose)"
          , ""
          , "other :: Compose Maybe [] Int -> Int"
          , "other _ = 0"
          ]
        )
      ]
      ["Defs", "Other"]
  ]
  where
    user name imported f =
      ( name
      , [ "module " ++ name ++ " where"
        , ""
        , "import " ++ imported
        , ""
        , "use :: [[Int]]"
        , "use = map " ++ f ++ " [[2, 1]]"
        ]
      )

-- | Typecheck the modules, and name those that a run with the renamer's
-- help would open.
selectionTest
  :: LibDir
  -> String
  -> [RewriteSpec]
  -> [(String, [String])]
  -> [String]
  -> Test
selectionTest libdir label specs modules expected =
  TestLabel label $ TestCase $
    withRetrie libdir specs modules $ \dir retrie -> do
      files <- getTargetFiles (quiet dir) (getGroundTerms retrie)
      assertEqual "" expected (sort (map takeBaseName files))
  where
    quiet dir = (defaultOptions dir :: Options) { Retrie.verbosity = Silent }

-- | Typecheck the modules in a directory of their own, and pass it on with
-- the rewrites, which apply with the renamer's help.
withRetrie
  :: LibDir
  -> [RewriteSpec]
  -> [(String, [String])]
  -> (FilePath -> Retrie () -> IO a)
  -> IO a
withRetrie libdir specs modules k =
  withSystemTempDirectory "retrie" $ \tmp -> do
    dir <- canonicalizePath tmp
    let paths = [ dir </> name <.> "hs" | (name, _) <- modules ]
    zipWithM_ writeFile paths (map (unlines . snd) modules)
    ri <- renameInfo libdir dir paths
    rrs <- parseRewriteSpecs libdir (parseModuleFile libdir . (dir </>))
      defaultFixityEnv specs
    k dir (applyWithRenameInfo ri rrs)

parseModuleFile :: LibDir -> FilePath -> IO (CPP AnnotatedModule)
parseModuleFile libdir = parseCPPFile (parseContent libdir defaultFixityEnv)

-- | Apply the rewrites to the target files, with the renamer's help.
applyRenamed :: LibDir -> Options -> IO (Retrie ())
applyRenamed libdir opts = do
  ri <- renameInfo libdir (targetDir opts) (targetFiles opts)
  return $ applyWithRenameInfo ri (rewrites opts)

-- | Typecheck the files, and what they import from the directory, for what
-- the renamer made of them.
renameInfo :: LibDir -> FilePath -> [FilePath] -> IO RenameInfo
renameInfo libdir dir paths = runGhc (Just libdir) $ do
  dflags <- getSessionDynFlags
  setSessionDynFlags dflags
    { backend = noBackend
    , ghcLink = NoLink
    , importPaths = [dir]
    }
  setTargets =<< mapM (\p -> guessTarget p Nothing Nothing) paths
  ok <- load LoadAllTargets
  when (failed ok) $ liftIO $ assertFailure "the modules do not compile"
  graph <- getModuleGraph
  fmap (foldMap mkRenameInfo) $ forM (mgModSummaries graph) $ \ms -> do
    tm <- typecheckModule =<< parseModule ms
    maybe (liftIO $ assertFailure "no renamed source") return $
      tm_renamed_source tm
