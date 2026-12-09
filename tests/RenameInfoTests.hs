-- Copyright (c) 2026 Simon Horlick
--
-- This source code is licensed under the MIT license found in the
-- LICENSE file in the root directory of this source tree.
--
module RenameInfoTests (renameInfoTests) where

import Control.Monad
import Control.Monad.IO.Class (liftIO)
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
    withSystemTempDirectory "retrie" $ \tmp -> do
      dir <- canonicalizePath tmp
      let
        paths = [ dir </> name <.> "hs" | (name, _) <- modules ]
        parse = parseCPPFile (parseContent libdir fixities)
      zipWithM_ writeFile paths (map (unlines . snd) modules)
      ri <- foldMap mkRenameInfo <$> rename libdir paths
      rrs <- parseRewriteSpecs libdir (parse . (dir </>)) fixities specs
      target <- parse (last paths)
      (_, cpp, _) <- runRetrie fixities (applyWithRenameInfo ri rrs) target
      assertEqual "" (unlines expected) (printCPP [] cpp)
  where
    fixities = defaultFixityEnv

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
