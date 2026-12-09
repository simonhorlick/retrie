-- Copyright (c) 2025 Andrew Farmer
-- Copyright (c) 2020-2024 Facebook, Inc. and its affiliates.
--
-- This source code is licensed under the MIT license found in the
-- LICENSE file in the root directory of this source tree.
--
{-# LANGUAGE CPP #-}
{-# LANGUAGE ViewPatterns #-}
module Retrie.Subst (subst) where

import Control.Monad.Writer.Strict
import Data.Generics

import Retrie.Context
import Retrie.ExactPrint
import Retrie.Expr
import Retrie.GHC
import Retrie.RenameInfo
import Retrie.Substitution
import Retrie.SYB
import Retrie.Types

------------------------------------------------------------------------

-- | Perform the given 'Substitution' on an AST, avoiding variable capture
-- by alpha-renaming binders as needed.
subst
  :: (MonadIO m, Data ast)
  => Substitution
  -> Context
  -> ast
  -> TransformT m ast
subst sub ctxt =
  everywhereMWithContextBut bottomUp (const False) updateContext f ctxt'
  where
    ctxt' = ctxt { ctxtSubst = Just sub }
    f c =
      mkM (substExpr c)
        `extM` substPat c
        `extM` substType c
        `extM` substHsMatchContext c
        `extM` substBind c

lookupHoleVar :: RdrName -> Context -> Maybe HoleVal
lookupHoleVar rdr ctxt = do
  sub <- ctxtSubst ctxt
  lookupSubst (rdrFS rdr) sub

substExpr
  :: MonadIO m
  => Context
  -> LHsExpr GhcPs
  -> TransformT m (LHsExpr GhcPs)
substExpr ctxt e@(L l1 (HsVar x (L l2 v))) =
  case lookupHoleVar v ctxt of
    Just (HoleExpr eA) -> do
      -- lift $ liftIO $ debugPrint Loud "substExpr:HoleExpr:e" [showAst e]
      -- lift $ liftIO $ debugPrint Loud "substExpr:HoleExpr:eA" [showAst eA]
      e0 <- graftA (unparen <$> eA)
      -- copy over the template hole's entry delta and transfer any
      -- annotations such as trailing commas. we should only ever take the
      -- trailing annotations from the template, rather than whatever was
      -- attached to the expression in its previous location.
      e1 <- transferEntryAnnsT e e0
      parenify ctxt e1
    Just (HoleRdr rdr) ->
      return $ L l1 $ HsVar x $ L l2 rdr
    _ -> return e
substExpr _ e = return e

substPat
  :: MonadIO m
  => Context
  -> LPat GhcPs
  -> TransformT m (LPat GhcPs)
substPat ctxt (dLPat -> Just p@(L l1 (VarPat x _vl@(L l2 v)))) = fmap cLPat $
  case lookupHoleVar v ctxt of
    Just (HolePat pA) -> do
      -- lift $ liftIO $ debugPrint Loud "substPat:HolePat:p" [showAst p]
      -- lift $ liftIO $ debugPrint Loud "substPat:HolePat:pA" [showAst pA]
      p' <- graftA (unparenP <$> pA)
      p0 <- transferEntryAnnsT p p'
      -- the relevant entry delta is sometimes attached to
      -- the OccName and not to the VarPat.
      -- This seems to be the case only when the pattern comes from a lhs,
      -- whereas it has no annotations in patterns found in rhs's.
      -- tryTransferEntryDPT vl p'
      parenifyP ctxt p0
    Just (HoleRdr rdr) ->
      return $ L l1 $ VarPat x $ L l2 rdr
    _ -> return p
-- The binder of a record pun or wildcard has no node of its own to rename,
-- so write the field out: @C{x, ..}@ becomes @C{x = x1, y = y1, ..}@.
substPat ctxt p@(L l (ConPat x con (RecCon flds))) = do
  explicit <- mapM unpun (rec_flds flds)
  wild <- sequence
    [ commaAfter <$> mkFieldPat dp b b' | (dp, (b, b')) <- zip dps new ]
  let
    (wild', dots) = case (rec_dotdot flds, reverse wild, reverse new) of
      (Just dd, w : ws, (_, b') : _) | (w', dd') <- spaceDots b' w dd ->
        (reverse (w' : ws), Just dd')
      _ -> (wild, rec_dotdot flds)
  return $ L l $ ConPat x con $ RecCon flds
    { rec_flds = explicit ++ wild'
    , rec_dotdot = dots
    }
  where
    renamed b = do
      HoleRdr b' <- lookupHoleVar b ctxt
      return b'

    unpun f@(L _ (HsFieldBind _ lbl _ True))
      | rdrFS (punBinder lbl) `elem` map rdrFS implicit
      , Just b' <- renamed (punBinder lbl) =
          transferEntryAnnsT f =<< mkFieldPat (SameLine 0) (label lbl) b'
    unpun f = return f

    label = unLoc . foLabel . unLoc
    punBinder = mkRdrUnqual . rdrNameOcc . label
    puns = [ rdrFS (punBinder lbl) | L _ (HsFieldBind _ lbl _ True) <- rec_flds flds ]
    -- Without the renamer there are none, and a pun is left as it was.
    implicit = recordBinders (ctxtRenameInfo ctxt) p
    wildcards = [ b | b <- implicit, rdrFS b `notElem` puns ]
    new = [ (b, b') | b <- wildcards, Just b' <- [renamed b] ]

    -- the first field sits against the brace
    dps = [ SameLine 0 | null (rec_flds flds) ] ++ repeat (SameLine 1)
    commaAfter (L a f) = L (addComma a) f
    -- One space between the last new field and the dots.
#if __GLASGOW_HASKELL__ < 912
    -- exactprint puts the dots at their old span, measured from the last
    -- real anchor and what it has printed since. So anchor the field where
    -- its "var," ends one column short of them.
    spaceDots b' (L (SrcSpanAnn (EpAnn (Anchor _ op) an cs) sp) f)
        dd@(L (RealSrcSpan r _) _) =
      (L (SrcSpanAnn (EpAnn (Anchor start op) an cs) sp) f, dd)
      where
        start = realSrcLocSpan $
          mkRealSrcLoc (srcSpanFile r) (srcSpanStartLine r) $
            srcSpanStartCol r - length (occNameString (rdrNameOcc b')) - 2
    spaceDots _ w dd = (w, dd)
#else
    spaceDots _ w (L _ dd) = (w, L (EpaDelta noSrcSpan (SameLine 1) []) dd)
#endif
substPat _ p = return p

substType
  :: MonadIO m
  => Context
  -> LHsType GhcPs
  -> TransformT m (LHsType GhcPs)
substType ctxt ty
  | Just (L _ v) <- tyvarRdrName (unLoc ty)
  , Just (HoleType tyA) <- lookupHoleVar v ctxt = do
    -- lift $ liftIO $ debugPrint Loud "substType:HoleType:ty" [showAst ty]
    -- lift $ liftIO $ debugPrint Loud "substType:HoleType:tyA" [showAst tyA]
    ty' <- graftA (unparenT <$> tyA)
    ty0 <- transferEntryAnnsT ty ty'
    parenifyT ctxt ty0
substType _ ty = return ty

-- You might reasonably think that we would replace the RdrName in FunBind...
-- but no, exactprint only cares about the RdrName in the MatchGroup matches,
-- which are here. In case that changes in the future, we define substBind too.
substHsMatchContext
  :: Monad m
  => Context
#if __GLASGOW_HASKELL__ < 912
  -> HsMatchContext GhcPs
  -> TransformT m (HsMatchContext GhcPs)
substHsMatchContext ctxt (FunRhs (L l v) f s)
  | Just (HoleRdr rdr) <- lookupHoleVar v ctxt
  = return $ FunRhs (L l rdr) f s
#else
  -> HsMatchContext (LIdP GhcPs)
  -> TransformT m (HsMatchContext (LIdP GhcPs))
substHsMatchContext ctxt (FunRhs (L l v) f s _)
  | Just (HoleRdr rdr) <- lookupHoleVar v ctxt
  = return $ FunRhs (L l rdr) f s (AnnFunRhs NoEpTok [] [])
#endif
substHsMatchContext _ other = return other

substBind
  :: Monad m
  => Context
  -> HsBind GhcPs
  -> TransformT m (HsBind GhcPs)
substBind ctxt fb@FunBind{}
  | L l v <- fun_id fb
  , Just (HoleRdr rdr) <- lookupHoleVar v ctxt =
    return fb { fun_id = L l rdr }
substBind _ other = return other
