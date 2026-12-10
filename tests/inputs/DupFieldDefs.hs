-- Copyright (c) 2026 Simon Horlick
--
-- This source code is licensed under the MIT license found in the
-- LICENSE file in the root directory of this source tree.
--
{-# LANGUAGE DuplicateRecordFields #-}
module DupFieldDefs where

data R = R { fld :: Int }

getF :: R -> Int
getF r = fld r
