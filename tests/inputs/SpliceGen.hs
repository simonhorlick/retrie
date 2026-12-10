-- Copyright (c) 2026 Simon Horlick
--
-- This source code is licensed under the MIT license found in the
-- LICENSE file in the root directory of this source tree.
--
{-# LANGUAGE TemplateHaskell #-}
module SpliceGen where

import Language.Haskell.TH

genDecls :: Q [Dec]
genDecls = [d| helper = negate |]

myneg :: Int -> Int
myneg = negate
