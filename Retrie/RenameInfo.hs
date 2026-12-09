-- Copyright (c) 2026 Simon Horlick
--
-- This source code is licensed under the MIT license found in the
-- LICENSE file in the root directory of this source tree.
--
{-# LANGUAGE CPP #-}
{-# LANGUAGE RankNTypes #-}
-- | What the renamer knows and the parser does not. Source spans survive
-- renaming, so a parsed node finds the renamer's verdict under its own span.
module Retrie.RenameInfo
  ( RenameInfo
  , mkRenameInfo
  , riNameMap
  , lookupName
  , resolveNames
  , implicitBinders
  , recordBinders
  ) where

import Data.Generics
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import GHC (RenamedSource)

import Retrie.GHC

-- | Renamer output for any number of modules, combined with '<>'. Every
-- module must come from the same GHC session as the others, and from the
-- same source text as retrie parses.
data RenameInfo = RenameInfo
  { riNameMap :: Map RealSrcSpan Name
    -- ^ The 'Name' of each located name.
  , riImplicit :: Map RealSrcSpan [Name]
    -- ^ The binders each record pattern takes from puns and wildcards.
  }

instance Semigroup RenameInfo where
  RenameInfo n1 i1 <> RenameInfo n2 i2 = RenameInfo (n1 <> n2) (i1 <> i2)

instance Monoid RenameInfo where
  mempty = RenameInfo mempty mempty

mkRenameInfo :: RenamedSource -> RenameInfo
#if __GLASGOW_HASKELL__ < 912
mkRenameInfo (grp, _, _, _) =
#else
mkRenameInfo (grp, _, _, _, _) =
#endif
  RenameInfo
    { -- Later entries win. A pun's binder shares its label's span and comes
      -- after it, so that span resolves to the binder.
      riNameMap = Map.fromList $ everything (++) names grp
    , riImplicit = Map.fromList $ everything (++) (mkQ [] implicit) grp
    }
  where
    names :: GenericQ [(RealSrcSpan, Name)]
#if __GLASGOW_HASKELL__ < 912
    -- These keep the Name in an extension field, beside a located RdrName.
    names = mkQ [] located `extQ` fieldOcc `extQ` updFieldOcc

    fieldOcc :: FieldOcc GhcRn -> [(RealSrcSpan, Name)]
    fieldOcc fo = at (getLocA (foLabel fo)) (foExt fo)

    updFieldOcc :: AmbiguousFieldOcc GhcRn -> [(RealSrcSpan, Name)]
    updFieldOcc (Unambiguous n lbl) = at (getLocA lbl) n
    updFieldOcc _ = []
#elif __GLASGOW_HASKELL__ < 914
    names = mkQ [] located
#else
    names = mkQ [] located `extQ` occurrence

    occurrence :: LocatedN (WithUserRdr Name) -> [(RealSrcSpan, Name)]
    occurrence n = at (getLocA n) (unLocWithUserRdr n)
#endif

    located :: LocatedN Name -> [(RealSrcSpan, Name)]
    located n = at (getLocA n) (unLoc n)

    -- The renamer gives the variable of a pun or wildcard its label's span.
    implicit :: LPat GhcRn -> [(RealSrcSpan, [Name])]
    implicit p@(L _ (ConPat _ _ (RecCon flds))) = at (getLocA p)
      [ n
      | L _ (HsFieldBind _ lbl v@(L _ (VarPat _ (L _ n))) _) <- rec_flds flds
      , getLocA v == getLocA lbl
      ]
    implicit _ = []

    at :: SrcSpan -> a -> [(RealSrcSpan, a)]
    at l x = [ (sp, x) | Just sp <- [getRealSpan l] ]

lookupName :: RenameInfo -> SrcSpan -> Maybe Name
lookupName ri l = getRealSpan l >>= (`Map.lookup` riNameMap ri)

-- | Respell each occurrence of a top-level or imported variable, constructor
-- or type as an 'Exact' name, so that it is matched by 'Name' and not by
-- spelling. Local names keep their spelling: they are the quantifiers and
-- the binders that match up to renaming.
resolveNames :: Data a => RenameInfo -> a -> a
resolveNames ri = everywhere (mkT expr `extT` ty)
  where
    expr :: HsExpr GhcPs -> HsExpr GhcPs
    expr (HsVar x v) = HsVar x (exact v)
    expr (RecordCon x c flds) = RecordCon x (exact c) flds
    expr e = e

    ty :: HsType GhcPs -> HsType GhcPs
    ty (HsTyVar x p v) = HsTyVar x p (exact v)
    ty t = t

    exact :: LocatedN RdrName -> LocatedN RdrName
    exact v
      | Just n <- lookupName ri (getLocA v), isExternalName n = Exact n <$ v
      | otherwise = v

-- | The binders a record pattern takes from puns and wildcards.
recordBinders :: RenameInfo -> LPat GhcPs -> [RdrName]
recordBinders ri p =
  [ mkRdrUnqual (nameOccName n)
  | Just sp <- [getRealSpan (getLocA p)]
  , n <- Map.findWithDefault [] sp (riImplicit ri)
  ]

-- | The binders of every record pun and wildcard within. The parser cannot
-- see these.
implicitBinders :: Data a => RenameInfo -> a -> [RdrName]
implicitBinders ri = concatMap (recordBinders ri) . listify isPat
  where
    isPat :: LPat GhcPs -> Bool
    isPat _ = True
