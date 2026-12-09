-- Copyright (c) 2026 Simon Horlick
--
-- This source code is licensed under the MIT license found in the
-- LICENSE file in the root directory of this source tree.
--
module RenameInfoTests (renameInfoTests) where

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
import Retrie.Replace (Change(..))
import Retrie.Rewrites

renameInfoTests :: LibDir -> Test
renameInfoTests libdir = TestLabel "RenameInfo" $ TestList
  [ check "unfold matches the name, not the spelling" [Unfold "Defs.double"]
      [ ( "Defs"
        , [ "module Defs where"
          , ""
          , "double :: Int -> Int"
          , "double x = x + x"
          ]
        )
      , ( "Use"
        , [ "module Use where"
          , ""
          , "import qualified Defs as D"
          , ""
          , "double :: Int -> Int"
          , "double x = x * 2"
          , ""
          , "a :: Int"
          , "a = double 1 * D.double 2"
          ]
        )
      ]
      [ "module Use where"
      , ""
      , "import qualified Defs as D"
      , ""
      , "double :: Int -> Int"
      , "double x = x * 2"
      , ""
      , "a :: Int"
      , "a = double 1 * (2 + 2)"
      ]
  , check "fold matches a name however it is imported" [Fold "Defs.total"]
      [ ( "Defs"
        , [ "module Defs where"
          , ""
          , "import qualified Data.List as L"
          , ""
          , "total :: [Int] -> Int"
          , "total xs = L.foldl' (+) 0 xs"
          ]
        )
      , ( "Use"
        , [ "module Use where"
          , ""
          , "import qualified Data.List"
          , "import Data.List (foldl')"
          , "import Defs"
          , ""
          , "a :: Int"
          , "a = foldl' (+) 0 [1] + Data.List.foldl' (+) 0 [2]"
          ]
        )
      ]
      [ "module Use where"
      , ""
      , "import qualified Data.List"
      , "import Data.List (foldl')"
      , "import Defs"
      , ""
      , "a :: Int"
      , "a = total [1] + total [2]"
      ]
  , check "record wildcard binders are renamed to avoid capture"
      [Unfold "Wild.viaLet", Unfold "Wild.viaCase", Unfold "Wild.viaDo"]
      [ ( "Wild"
        , wild ++
          [ "f :: Int -> [Maybe Int]"
          , "f x ="
          , "  [ viaLet (Config 1 2) x"
          , "  , viaCase (Config 1 2) x"
          , "  , viaDo (Config 1 2) x"
          , "  ]"
          ]
        )
      ]
      ( wild ++
        [ "f :: Int -> [Maybe Int]"
        , "f x ="
        , "  [ let Config{x = x1, ..} = Config 1 2 in Just (x1 + x + z)"
        , "  , case Config 1 2 of Config{z = 0, x = x1, ..} -> Just (x1 + x)"
        , "  , do { Config{x = x1, ..} <- Just (Config 1 2); Just (x1 + x + z) }"
        , "  ]"
        ]
      )
  , check "a written-out wildcard keeps its dots" [Unfold "Dots.port"]
      [ ( "Dots"
        , dots ++
          [ "f :: Int -> Int"
          , "f envPort = port (Env \"srv\" 80) envPort"
          ]
        )
      ]
      ( dots ++
        [ "f :: Int -> Int"
        , "f envPort = case Env \"srv\" 80 of"
        , "  Env{envPort = envPort1, ..} -> envPort1 + envPort"
        ]
      )
  , check "record pun binders are renamed to avoid capture"
      [Unfold "Pun.sumWith"]
      [ ( "Pun"
        , pun ++
          [ "f :: Int -> Int"
          , "f x = sumWith (Config 1 2) x"
          ]
        )
      ]
      ( pun ++
        [ "f :: Int -> Int"
        , "f x = let Config{x = x1, z} = Config 1 2 in x1 + x + z"
        ]
      )
  , check "wildcard binders stay inside an expression, clause or guard"
      [ Unfold "Scope.viaView", Unfold "Scope.viaGuard"
      , Unfold "Scope.viaClause"
      ]
      [ ( "Scope"
        , scope ++
          [ "f :: Config -> [Int]"
          , "f c ="
          , "  [ viaView c 100"
          , "  , viaGuard c 100"
          , "  , viaClause c 100"
          , "  ]"
          ]
        )
      ]
      ( scope ++
        [ "f :: Config -> [Int]"
        , "f c ="
        , "  [ case 0 of ((let Config{..} = c in (+ z)) -> n) -> n + 100"
        , "  , let (n, _) | Config{..} <- c = (z, ()) in n + 100"
        , "  , let h Config{..} = z in h c + 100"
        , "  ]"
        ]
      )
  , check "wildcard binders of parallel and recursive statements are renamed"
      [Unfold "Scope.viaPar", Unfold "Scope.viaRec"]
      [ ( "Scope"
        , scope ++
          [ "g :: Config -> Int -> ([Int], Maybe Int)"
          , "g c x ="
          , "  ( viaPar c x"
          , "  , viaRec c x"
          , "  )"
          ]
        )
      ]
      ( scope ++
        [ "g :: Config -> Int -> ([Int], Maybe Int)"
        , "g c x ="
        , "  ( [ x1 + x | Config{x = x1, ..} <- [c] | _ <- [()] ]"
        , "  , mdo { rec { Config{x = x1, ..} <- Just c }; Just (x1 + x) }"
        , "  )"
        ]
      )
  , check "a global spelled like a quantifier is not a hole"
      [Fold "Defs.bump", Fold "Defs.apply2"]
      [ ( "Defs"
        , [ "module Defs where"
          , ""
          , "import qualified Data.Map as Map"
          , "import qualified Prelude"
          , "import Prelude hiding (id)"
          , ""
          , "bump :: Map.Map Int Int -> Map.Map Int Int"
          , "bump map = Map.map (+1) map"
          , ""
          , "apply2 :: (Int -> Int) -> Int -> Int"
          , "apply2 id x = Prelude.id (id x)"
          ]
        )
      , ("Use", quantifier "bumped m = Map.map (+1) m")
      ]
      (quantifier "bumped m = bump m")
  , check "a global spelled like a binder of the pattern is not that binder"
      [Fold "Defs.twice"]
      [ ( "Defs"
        , [ "module Defs where"
          , ""
          , "import qualified Prelude"
          , "import Prelude hiding (id)"
          , ""
          , "twice :: (Int -> Int) -> Int"
          , "twice = \\id -> Prelude.id (id 1)"
          ]
        )
      , ("Use", binder "b = \\f -> Prelude.id (f 1)")
      ]
      (binder "b = twice")
  , check "type variables of the pattern match by spelling" [Fold "Defs.noop"]
      [ ( "Defs"
        , [ "module Defs where"
          , ""
          , "noop :: Int -> Int"
          , "noop n = (id :: a -> a) n"
          ]
        )
      , ("Use", ["module Use where", "", "k :: Int", "k = (id :: a -> a) 3"])
      ]
      ["module Use where", "", "k :: Int", "k = noop 3"]
  -- GHC 9.6 names this selector $sel:fld:R.
  , check "a duplicate record field's selector matches by name"
      [Fold "Defs.getF"]
      [ ( "Defs"
        , [ "{-# LANGUAGE DuplicateRecordFields #-}"
          , "module Defs where"
          , ""
          , "data R = R { fld :: Int }"
          , ""
          , "getF :: R -> Int"
          , "getF r = fld r"
          ]
        )
      , ( "Use"
        , [ "module Use where"
          , ""
          , "import qualified Defs as D"
          , "import Defs (getF)"
          , ""
          , "u :: D.R -> Int"
          , "u r = D.fld r"
          ]
        )
      ]
      [ "module Use where"
      , ""
      , "import qualified Defs as D"
      , "import Defs (getF)"
      , ""
      , "u :: D.R -> Int"
      , "u r = getF r"
      ]
  , check "a CPP macro moves no name onto its neighbour" [Unfold "Defs.foo"]
      [ ( "Defs"
        , [ "module Defs where"
          , ""
          , "foo, bar :: Int -> Int"
          , "foo = (+ 100)"
          , "bar = (* 2)"
          ]
        )
      , ("Use", macro)
      ]
      macro
  , check "a naked splice is not taken for a name it generates"
      [Fold "Gen.myneg"]
      [ ( "Gen"
        , [ "{-# LANGUAGE TemplateHaskell #-}"
          , "module Gen where"
          , ""
          , "import Language.Haskell.TH"
          , ""
          , "genDecls :: Q [Dec]"
          , "genDecls = [d| helper = negate |]"
          , ""
          , "myneg :: Int -> Int"
          , "myneg = negate"
          ]
        )
      , ("Use", splice "negate 2")
      ]
      (splice "myneg 2")
  , selectionTest libdir "a file is found however it qualifies a name"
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
  , check "a variable read by pun or wildcard is not renamed or substituted"
      [ Unfold "Uses.viaWild", Unfold "Uses.viaPun", Unfold "Uses.viaUpdate"
      , Unfold "Uses.ofParam", Unfold "Uses.ofField"
      ]
      [ ( "Uses"
        , uses ++
          [ "f :: Int -> [(Int, Config)]"
          , "f x ="
          , "  [ viaWild (Config 1 2) x"
          , "  , viaPun (Config 1 2) x"
          , "  , viaUpdate (Config 1 2) x"
          , "  , (x, ofParam 5)"
          , "  , (x, ofField x)"
          , "  , viaWild (Config 1 2) 3"
          , "  ]"
          ]
        )
      ]
      ( uses ++
        [ "f :: Int -> [(Int, Config)]"
        , "f x ="
        , "  [ (\\ y -> let Config{..} = Config 1 2 in (y, Config{..})) x"
        , "  , (\\ y -> let Config{x, z} = Config 1 2 in (y, Config{x, z})) x"
        , "  , (\\ y -> let Config{x} = Config 1 2 in (y, (Config 1 2){x})) x"
        , "  , (x, (\\ x -> Config{x, z = 0}) 5)"
        , "  , (x, Config{x = x, z = 0})"
        , "  , let Config{..} = Config 1 2 in (3, Config{..})"
        , "  ]"
        ]
      )
  ]
  where
    check = renameInfoTest libdir

    -- GHC sees foo where the text has bar, and nothing where it has foo.
    macro =
      [ "{-# LANGUAGE CPP #-}"
      , "module Use where"
      , ""
      , "import Defs"
      , ""
      , "#define N negate"
      , ""
      , "r :: Int"
      , "r = N (foo (bar 1))"
      ]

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

    splice e =
      [ "{-# LANGUAGE TemplateHaskell #-}"
      , "module Use where"
      , ""
      , "import Gen"
      , ""
      , "genDecls"
      , ""
      , "use :: Int"
      , "use = helper (1 :: Int) + " ++ e
      ]

    uses =
      [ "{-# LANGUAGE NamedFieldPuns, RecordWildCards #-}"
      , "module Uses where"
      , ""
      , "data Config = Config { x :: Int, z :: Int }"
      , ""
      , "viaWild, viaPun, viaUpdate :: Config -> Int -> (Int, Config)"
      , "viaWild c y = let Config{..} = c in (y, Config{..})"
      , "viaPun c y = let Config{x, z} = c in (y, Config{x, z})"
      , "viaUpdate c y = let Config{x} = c in (y, c{x})"
      , ""
      , "ofParam, ofField :: Int -> Config"
      , "ofParam x = Config{x, z = 0}"
      , "ofField y = Config{x = y, z = 0}"
      , ""
      ]

    quantifier e =
      [ "module Use where"
      , ""
      , "import qualified Data.Map as Map"
      , ""
      , "bumped :: Map.Map Int Int -> Map.Map Int Int"
      , e
      , ""
      , "negated :: Int"
      , "negated = negate (negate 3)"
      ]

    binder e =
      [ "module Use where"
      , ""
      , "import qualified Prelude"
      , "import Prelude hiding (id)"
      , ""
      , "a, b :: (Int -> Int) -> Int"
      , "a = \\id -> id (id 1)"
      , e
      ]

    wild =
      [ "{-# LANGUAGE RecordWildCards #-}"
      , "module Wild where"
      , ""
      , "data Config = Config { x :: Int, z :: Int }"
      , ""
      , "viaLet, viaCase, viaDo :: Config -> Int -> Maybe Int"
      , "viaLet c y = let Config{..} = c in Just (x + y + z)"
      , "viaCase c y = case c of Config{z = 0, ..} -> Just (x + y)"
      , "viaDo c y = do { Config{..} <- Just c; Just (x + y + z) }"
      , ""
      ]

    scope =
      [ "{-# LANGUAGE ParallelListComp, RecordWildCards, RecursiveDo #-}"
      , "{-# LANGUAGE ViewPatterns #-}"
      , "module Scope where"
      , ""
      , "data Config = Config { x :: Int, z :: Int }"
      , ""
      , "viaView, viaGuard, viaClause :: Config -> Int -> Int"
      , "viaView c x = case 0 of ((let Config{..} = c in (+ z)) -> n) -> n + x"
      , "viaGuard c x = let (n, _) | Config{..} <- c = (z, ()) in n + x"
      , "viaClause c x = let h Config{..} = z in h c + x"
      , ""
      , "viaPar :: Config -> Int -> [Int]"
      , "viaPar c y = [ x + y | Config{..} <- [c] | _ <- [()] ]"
      , ""
      , "viaRec :: Config -> Int -> Maybe Int"
      , "viaRec c y = mdo { rec { Config{..} <- Just c }; Just (x + y) }"
      , ""
      ]

    dots =
      [ "{-# LANGUAGE RecordWildCards #-}"
      , "module Dots where"
      , ""
      , "data Env = Env { envName :: String, envPort :: Int }"
      , ""
      , "port :: Env -> Int -> Int"
      , "port env extra = case env of"
      , "  Env{..} -> envPort + extra"
      , ""
      ]

    pun =
      [ "{-# LANGUAGE NamedFieldPuns #-}"
      , "module Pun where"
      , ""
      , "data Config = Config { x :: Int, z :: Int }"
      , ""
      , "sumWith :: Config -> Int -> Int"
      , "sumWith c y = let Config{x, z} = c in x + y + z"
      , ""
      ]

-- | Typecheck the modules, rewrite the last of them with the renamer's
-- help, and compare what is printed.
renameInfoTest
  :: LibDir
  -> String
  -> [RewriteSpec]
  -> [(String, [String])]
  -> [String]
  -> Test
renameInfoTest libdir label specs modules expected =
  TestLabel label $ TestCase $
    withRetrie libdir specs modules $ \dir retrie -> do
      target <- parseModuleFile libdir (dir </> fst (last modules) <.> "hs")
      (_, cpp, change) <- runRetrie defaultFixityEnv retrie target
      assertEqual "" (unlines expected) (printCPP (replacements change) cpp)
  where
    -- A module with CPP is printed by splicing these into its text.
    replacements (Change rs _) = rs
    replacements NoChange = []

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
    ri <- foldMap mkRenameInfo <$> rename libdir paths
    rrs <- parseRewriteSpecs libdir (parseModuleFile libdir . (dir </>))
      defaultFixityEnv specs
    k dir (applyWithRenameInfo ri rrs)

parseModuleFile :: LibDir -> FilePath -> IO (CPP AnnotatedModule)
parseModuleFile libdir = parseCPPFile (parseContent libdir defaultFixityEnv)

rename :: LibDir -> [FilePath] -> IO [RenamedSource]
rename libdir paths = runGhc (Just libdir) $ do
  dflags <- getSessionDynFlags
  setSessionDynFlags dflags
    { backend = noBackend
    , ghcLink = NoLink
    }
  setTargets =<< mapM (\p -> guessTarget p Nothing Nothing) paths
  ok <- load LoadAllTargets
  when (failed ok) $ liftIO $ assertFailure "the modules do not compile"
  graph <- getModuleGraph
  forM (mgModSummaries graph) $ \ms -> do
    tm <- typecheckModule =<< parseModule ms
    maybe (liftIO $ assertFailure "no renamed source") return $
      tm_renamed_source tm
