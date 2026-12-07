-- Copyright (c) 2026 Simon Horlick
--
-- This source code is licensed under the MIT license found in the
-- LICENSE file in the root directory of this source tree.
--
{-# LANGUAGE CPP #-}
module RenameInfoTests (renameInfoTests) where

import Control.Monad
import Control.Monad.IO.Class (liftIO)
import qualified GHC
import GHC.Driver.Backend (noBackend)
import System.Directory (canonicalizePath)
import System.FilePath
import System.IO.Temp (withSystemTempDirectory)
import Test.HUnit

import Fixity
import Retrie
import Retrie.CPP
import Retrie.ExactPrint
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
#if __GLASGOW_HASKELL__ < 912
        -- exactprint misplaces the dots
        , "  [ let Config{x = x1,    ..} = Config 1 2 in Just (x1 + x + z)"
        , "  , case Config 1 2 of Config{z = 0, x = x1,..} -> Just (x1 + x)"
        , "  , do { Config{x = x1,    ..} <- Just (Config 1 2); Just (x1 + x + z) }"
#else
        , "  [ let Config{x = x1, ..} = Config 1 2 in Just (x1 + x + z)"
        , "  , case Config 1 2 of Config{z = 0, x = x1, ..} -> Just (x1 + x)"
        , "  , do { Config{x = x1, ..} <- Just (Config 1 2); Just (x1 + x + z) }"
#endif
        , "  ]"
        ]
      )
  , check "record pun binders are renamed to avoid capture" [Unfold "Pun.sumWith"]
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
  ]
  where
    check = renameInfoTest libdir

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
  :: LibDir -> String -> [RewriteSpec] -> [(String, [String])] -> [String] -> Test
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

rename :: LibDir -> [FilePath] -> IO [GHC.RenamedSource]
rename libdir paths = GHC.runGhc (Just libdir) $ do
  dflags <- GHC.getSessionDynFlags
  _ <- GHC.setSessionDynFlags dflags
    { GHC.backend = noBackend
    , GHC.ghcLink = GHC.NoLink
    }
  GHC.setTargets =<< mapM (\p -> GHC.guessTarget p Nothing Nothing) paths
  ok <- GHC.load GHC.LoadAllTargets
  when (GHC.failed ok) $ liftIO $ assertFailure "the modules do not compile"
  graph <- GHC.getModuleGraph
  forM (GHC.mgModSummaries graph) $ \ms -> do
    tm <- GHC.typecheckModule =<< GHC.parseModule ms
    maybe (liftIO $ assertFailure "no renamed source") return $
      GHC.tm_renamed_source tm
