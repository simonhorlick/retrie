-- Copyright (c) 2026 Simon Horlick
--
-- This source code is licensed under the MIT license found in the
-- LICENSE file in the root directory of this source tree.
--
module BinderDefs where

import qualified Prelude
import Prelude hiding (id)

twice :: (Int -> Int) -> Int
twice = \id -> Prelude.id (id 1)
