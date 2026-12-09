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
  , globalOccs
  , implicitBinders
  , implicitUses
  , recordBinders
  ) where

import Control.Monad (guard)
import Data.Generics
import qualified Data.Map.Strict as Map
import Data.Map.Strict (Map)
import GHC (RenamedSource)

import Retrie.GHC

-- | Renamer output for any number of modules, combined with '<>'. Every
-- module must come from the same GHC session as the others, and from the
-- same source text as retrie parses.
--
-- An occurrence finds its 'Name' under its own span, and only if the name
-- there is spelled like it. Where a CPP macro, a @LINE@ pragma or a splice
-- moves GHC's spans away from the text, an occurrence finds no 'Name', and
-- no rewrite that matches by 'Name' applies to it. Should it land on another
-- name of its own spelling, it is taken for that name.
data RenameInfo = RenameInfo
  { riNameMap :: Map RealSrcSpan Written
    -- ^ The 'Name' of each located name, and how it was written.
  , riImplicit :: Map RealSrcSpan [Name]
    -- ^ The binders each record pattern takes from puns and wildcards.
  , riUses :: Map RealSrcSpan [Name]
    -- ^ The variables each record expression reads through them.
  }

-- | A 'Name', and the 'OccName' it was written as.
type Written = (OccName, Name)

instance Semigroup RenameInfo where
  RenameInfo n1 i1 u1 <> RenameInfo n2 i2 u2 =
    RenameInfo (n1 <> n2) (i1 <> i2) (u1 <> u2)

instance Monoid RenameInfo where
  mempty = RenameInfo mempty mempty mempty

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
    , riUses = Map.fromList $ everything (++) (mkQ [] uses) grp
    }
  where
    names :: GenericQ [(RealSrcSpan, Written)]
#if __GLASGOW_HASKELL__ < 912
    -- These keep the Name in an extension field, beside a located RdrName.
    -- GHC 9.6 mangles that of a duplicate record field ($sel:x:C).
    names = mkQ [] located `extQ` fieldOcc `extQ` updFieldOcc

    fieldOcc :: FieldOcc GhcRn -> [(RealSrcSpan, Written)]
    fieldOcc fo = written (foLabel fo) (foExt fo)

    updFieldOcc :: AmbiguousFieldOcc GhcRn -> [(RealSrcSpan, Written)]
    updFieldOcc (Unambiguous n lbl) = written lbl n
    updFieldOcc _ = []

    written :: LocatedN RdrName -> Name -> [(RealSrcSpan, Written)]
    written lbl n = at (getLocA lbl) (rdrNameOcc (unLoc lbl), n)
#elif __GLASGOW_HASKELL__ < 914
    names = mkQ [] located
#else
    names = mkQ [] located `extQ` occurrence

    occurrence :: LocatedN (WithUserRdr Name) -> [(RealSrcSpan, Written)]
    occurrence n@(L _ (WithUserRdr rdr name)) =
      at (getLocA n) (rdrNameOcc rdr, name)
#endif

    located :: LocatedN Name -> [(RealSrcSpan, Written)]
    located n = at (getLocA n) (nameOccName (unLoc n), unLoc n)

    -- The renamer gives the variable of a pun or wildcard its label's span.
    implicit :: LPat GhcRn -> [(RealSrcSpan, [Name])]
    implicit p@(L _ (ConPat _ _ (RecCon flds))) = at (getLocA p)
      [ n
      | L _ (HsFieldBind _ lbl v@(L _ (VarPat _ (L _ n))) _) <- rec_flds flds
      , getLocA v == getLocA lbl
      ]
    implicit _ = []

    -- Likewise where a record is built or updated.
    uses :: LHsExpr GhcRn -> [(RealSrcSpan, [Name])]
    uses e@(L _ (RecordCon _ _ flds)) =
      at (getLocA e) (concatMap (use getLocA) (rec_flds flds))
#if __GLASGOW_HASKELL__ < 908
    uses e@(L _ (RecordUpd _ _ (Left flds))) =
#else
    uses e@(L _ (RecordUpd _ _ (RegularRecUpdFields _ flds))) =
#endif
      at (getLocA e) (concatMap (use getLocA) flds)
    uses _ = []

    use :: (l -> SrcSpan) -> LocatedA (HsFieldBind l (LHsExpr GhcRn)) -> [Name]
    use loc (L _ (HsFieldBind _ lbl v _)) =
      [ n | loc lbl == getLocA v, n <- listify isName v ]

    isName :: Name -> Bool
    isName _ = True

    at :: SrcSpan -> a -> [(RealSrcSpan, a)]
    at l x = [ (sp, x) | Just sp <- [getRealSpan l] ]

-- | The 'Name' under an occurrence's span, if it is spelled like the
-- occurrence.
lookupName :: RenameInfo -> LocatedN RdrName -> Maybe Name
lookupName ri v = do
  sp <- getRealSpan (getLocA v)
  (occ, n) <- Map.lookup sp (riNameMap ri)
  n <$ guard (occNameFS occ == occNameFS (rdrNameOcc (unLoc v)))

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
      | Just n <- globalName ri v = Exact n <$ v
      | otherwise = v

-- | The 'Name' of an occurrence of a top-level or imported entity.
globalName :: RenameInfo -> LocatedN RdrName -> Maybe Name
globalName ri v = do
  n <- lookupName ri v
  n <$ guard (isExternalName n)

-- | The names of the top-level and imported entities that occur within,
-- without their qualifiers. Whatever matches by 'Name' spells every one of
-- them, qualified in its own way.
globalOccs :: Data a => RenameInfo -> a -> [OccName]
globalOccs ri = everything (++) (mkQ [] occ)
  where
    -- Built-in syntax is not spelled like its name: @[]@ is @List@.
    occ :: LocatedN RdrName -> [OccName]
    occ v =
      [ rdrNameOcc (unLoc v)
      | not (isExact (unLoc v))
      , Just _ <- [globalName ri v]
      ]

-- | The binders a record pattern takes from puns and wildcards.
recordBinders :: RenameInfo -> LPat GhcPs -> [RdrName]
recordBinders ri p = namesAt (riImplicit ri) (getLocA p)

namesAt :: Map RealSrcSpan [Name] -> SrcSpan -> [RdrName]
namesAt m l =
  [ mkRdrUnqual (nameOccName n)
  | Just sp <- [getRealSpan l]
  , n <- Map.findWithDefault [] sp m
  ]

-- | The binders of the record puns and wildcards within. The parser cannot
-- see these. Like 'collectPatBinders' and its kin, this looks inside no
-- expression, function clause or guarded right-hand side: what those bind is
-- not in scope outside them.
implicitBinders :: Data a => RenameInfo -> a -> [RdrName]
implicitBinders ri =
  everythingBut (++) (mkQ ([], False) pat `extQ` expr `extQ` match `extQ` grhss)
  where
    pat :: LPat GhcPs -> ([RdrName], Bool)
    pat p = (recordBinders ri p, False)

    expr :: HsExpr GhcPs -> ([RdrName], Bool)
    expr _ = ([], True)

    match :: Match GhcPs (LHsExpr GhcPs) -> ([RdrName], Bool)
    match _ = ([], True)

    grhss :: GRHSs GhcPs (LHsExpr GhcPs) -> ([RdrName], Bool)
    grhss _ = ([], True)

-- | The variables that record expressions within read through puns and
-- wildcards. Neither a substitution nor a renaming reaches these.
implicitUses :: Data a => RenameInfo -> a -> [RdrName]
implicitUses ri = concatMap (namesAt (riUses ri) . getLocA) . listify isExpr
  where
    isExpr :: LHsExpr GhcPs -> Bool
    isExpr _ = True
