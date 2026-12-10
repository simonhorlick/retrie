-- Copyright (c) 2026 Simon Horlick
--
-- This source code is licensed under the MIT license found in the
-- LICENSE file in the root directory of this source tree.
--
module TyVarDefs where

noop :: Int -> Int
noop n = (id :: a -> a) n
