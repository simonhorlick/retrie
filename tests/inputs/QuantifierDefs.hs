-- Copyright (c) 2026 Simon Horlick
--
-- This source code is licensed under the MIT license found in the
-- LICENSE file in the root directory of this source tree.
--
module QuantifierDefs where

import qualified Data.Map as Map
import qualified Prelude
import Prelude hiding (id)

bump :: Map.Map Int Int -> Map.Map Int Int
bump map = Map.map (+1) map

apply2 :: (Int -> Int) -> Int -> Int
apply2 id x = Prelude.id (id x)
