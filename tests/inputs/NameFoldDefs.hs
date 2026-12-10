-- Copyright (c) 2026 Simon Horlick
--
-- This source code is licensed under the MIT license found in the
-- LICENSE file in the root directory of this source tree.
--
module NameFoldDefs where

import qualified Data.List as L

total :: [Int] -> Int
total xs = L.foldl' (+) 0 xs
