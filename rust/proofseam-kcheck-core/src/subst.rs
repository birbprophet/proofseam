use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec;
use alloc::vec::Vec;
use core::fmt;

use crate::expr::{BinderInfo, Expr, ExprArena, ExprId, FVarId};
use crate::level::{LevelArena, LevelId, NameId};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SubstError {
    InvalidExpr,
    InvalidLevel,
    LevelParamCountMismatch,
    ArenaExhausted,
    BVarOverflow,
}

impl fmt::Display for SubstError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidExpr => f.write_str("invalid expression id"),
            Self::InvalidLevel => f.write_str("invalid universe level id"),
            Self::LevelParamCountMismatch => f.write_str("universe level parameter count mismatch"),
            Self::ArenaExhausted => f.write_str("arena capacity exhausted"),
            Self::BVarOverflow => f.write_str("bound variable index overflow"),
        }
    }
}

impl core::error::Error for SubstError {}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LocalDecl {
    CDecl {
        fvar: FVarId,
        name: NameId,
        ty: ExprId,
        binder_info: BinderInfo,
    },
    LDecl {
        fvar: FVarId,
        name: NameId,
        ty: ExprId,
        val: ExprId,
        non_dep: bool,
    },
}

impl LocalDecl {
    #[must_use]
    pub const fn fvar(self) -> FVarId {
        match self {
            Self::CDecl { fvar, .. } | Self::LDecl { fvar, .. } => fvar,
        }
    }

    #[must_use]
    pub const fn name(self) -> NameId {
        match self {
            Self::CDecl { name, .. } | Self::LDecl { name, .. } => name,
        }
    }

    #[must_use]
    pub const fn ty(self) -> ExprId {
        match self {
            Self::CDecl { ty, .. } | Self::LDecl { ty, .. } => ty,
        }
    }

    #[must_use]
    pub const fn value(self) -> Option<ExprId> {
        match self {
            Self::CDecl { .. } => None,
            Self::LDecl { val, .. } => Some(val),
        }
    }

    #[must_use]
    pub const fn is_let(self) -> bool {
        matches!(self, Self::LDecl { .. })
    }
}

#[derive(Clone, Debug, Default)]
pub struct LocalContext {
    decls: Vec<LocalDecl>,
    index: BTreeMap<FVarId, usize>,
    next_id: u32,
}

impl LocalContext {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            decls: Vec::new(),
            index: BTreeMap::new(),
            next_id: 0,
        }
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        self.decls.len()
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.decls.is_empty()
    }

    #[must_use]
    pub const fn decls(&self) -> &[LocalDecl] {
        self.decls.as_slice()
    }

    #[must_use]
    pub fn get(&self, fvar: FVarId) -> Option<LocalDecl> {
        let &pos = self.index.get(&fvar)?;
        self.decls.get(pos).copied()
    }

    pub fn push_cdecl(
        &mut self,
        name: NameId,
        ty: ExprId,
        binder_info: BinderInfo,
    ) -> Option<FVarId> {
        let fvar = self.alloc_fvar()?;
        let pos = self.decls.len();
        self.decls.push(LocalDecl::CDecl {
            fvar,
            name,
            ty,
            binder_info,
        });
        self.index.insert(fvar, pos);
        Some(fvar)
    }

    pub fn push_ldecl(
        &mut self,
        name: NameId,
        ty: ExprId,
        val: ExprId,
        non_dep: bool,
    ) -> Option<FVarId> {
        let fvar = self.alloc_fvar()?;
        let pos = self.decls.len();
        self.decls.push(LocalDecl::LDecl {
            fvar,
            name,
            ty,
            val,
            non_dep,
        });
        self.index.insert(fvar, pos);
        Some(fvar)
    }

    pub fn pop(&mut self) -> Option<LocalDecl> {
        let decl = self.decls.pop()?;
        self.index.remove(&decl.fvar());
        Some(decl)
    }

    pub fn truncate(&mut self, len: usize) {
        while self.decls.len() > len {
            let _ = self.pop();
        }
    }

    fn alloc_fvar(&mut self) -> Option<FVarId> {
        let id = self.next_id;
        self.next_id = self.next_id.checked_add(1)?;
        Some(FVarId(id))
    }
}

pub fn lift_loose_bvars(
    exprs: &mut ExprArena,
    expr: ExprId,
    cutoff: u32,
    amount: u32,
) -> Result<ExprId, SubstError> {
    if exprs.get(expr).is_none() {
        return Err(SubstError::InvalidExpr);
    }
    if amount == 0 || !exprs.has_loose_bvar_ge(expr, cutoff) {
        return Ok(expr);
    }
    let mut memo: BTreeMap<(ExprId, u32), ExprId> = BTreeMap::new();
    let mut stack: Vec<(ExprId, u32, bool)> = vec![(expr, cutoff, false)];
    while let Some((cur, offset, expanded)) = stack.pop() {
        if memo.contains_key(&(cur, offset)) {
            continue;
        }
        if !exprs.has_loose_bvar_ge(cur, offset) {
            memo.insert((cur, offset), cur);
            continue;
        }
        let node = exprs.get(cur).ok_or(SubstError::InvalidExpr)?;
        match node {
            Expr::BVar(idx) => {
                let res = if idx >= offset {
                    let shifted = idx.checked_add(amount).ok_or(SubstError::BVarOverflow)?;
                    exprs.bvar(shifted).ok_or(SubstError::ArenaExhausted)?
                } else {
                    cur
                };
                memo.insert((cur, offset), res);
            }
            Expr::FVar(_) | Expr::Sort(_) | Expr::Const { .. } | Expr::Lit(_) => {
                memo.insert((cur, offset), cur);
            }
            _ => step_compound_offset(exprs, &mut stack, &mut memo, cur, node, offset, expanded)?,
        }
    }
    memo.get(&(expr, cutoff))
        .copied()
        .ok_or(SubstError::InvalidExpr)
}

pub fn instantiate(
    exprs: &mut ExprArena,
    expr: ExprId,
    subst: &[ExprId],
) -> Result<ExprId, SubstError> {
    instantiate_with_order(exprs, expr, subst, false)
}

pub fn instantiate1(
    exprs: &mut ExprArena,
    expr: ExprId,
    val: ExprId,
) -> Result<ExprId, SubstError> {
    instantiate_with_order(exprs, expr, &[val], false)
}

pub fn instantiate_rev(
    exprs: &mut ExprArena,
    expr: ExprId,
    subst: &[ExprId],
) -> Result<ExprId, SubstError> {
    instantiate_with_order(exprs, expr, subst, true)
}

fn instantiate_with_order(
    exprs: &mut ExprArena,
    expr: ExprId,
    subst: &[ExprId],
    reverse: bool,
) -> Result<ExprId, SubstError> {
    if exprs.get(expr).is_none() {
        return Err(SubstError::InvalidExpr);
    }
    for &item in subst {
        if exprs.get(item).is_none() {
            return Err(SubstError::InvalidExpr);
        }
    }
    if subst.is_empty() || !exprs.has_loose_bvar_ge(expr, 0) {
        return Ok(expr);
    }
    let n = u32::try_from(subst.len()).map_err(|_| SubstError::BVarOverflow)?;
    let mut memo: BTreeMap<(ExprId, u32), ExprId> = BTreeMap::new();
    let mut stack: Vec<(ExprId, u32, bool)> = vec![(expr, 0, false)];
    while let Some((cur, offset, expanded)) = stack.pop() {
        if memo.contains_key(&(cur, offset)) {
            continue;
        }
        if !exprs.has_loose_bvar_ge(cur, offset) {
            memo.insert((cur, offset), cur);
            continue;
        }
        let node = exprs.get(cur).ok_or(SubstError::InvalidExpr)?;
        match node {
            Expr::BVar(idx) => {
                let res = replace_bvar(exprs, cur, idx, offset, n, subst, reverse)?;
                memo.insert((cur, offset), res);
            }
            Expr::FVar(_) | Expr::Sort(_) | Expr::Const { .. } | Expr::Lit(_) => {
                memo.insert((cur, offset), cur);
            }
            _ => step_compound_offset(exprs, &mut stack, &mut memo, cur, node, offset, expanded)?,
        }
    }
    memo.get(&(expr, 0)).copied().ok_or(SubstError::InvalidExpr)
}

fn replace_bvar(
    exprs: &mut ExprArena,
    cur: ExprId,
    idx: u32,
    offset: u32,
    n: u32,
    subst: &[ExprId],
    reverse: bool,
) -> Result<ExprId, SubstError> {
    if idx < offset {
        return Ok(cur);
    }
    let rel = idx.saturating_sub(offset);
    if rel < n {
        let rel_usize = usize::try_from(rel).map_err(|_| SubstError::BVarOverflow)?;
        let pos = if reverse {
            subst.len().saturating_sub(1).saturating_sub(rel_usize)
        } else {
            rel_usize
        };
        let val = *subst.get(pos).ok_or(SubstError::InvalidExpr)?;
        if offset > 0 && !exprs.is_closed(val) {
            lift_loose_bvars(exprs, val, 0, offset)
        } else {
            Ok(val)
        }
    } else {
        let shifted = idx.saturating_sub(n);
        exprs.bvar(shifted).ok_or(SubstError::ArenaExhausted)
    }
}

pub fn abstract1(exprs: &mut ExprArena, expr: ExprId, fvar: FVarId) -> Result<ExprId, SubstError> {
    abstract_fvars(exprs, expr, &[fvar])
}

pub fn abstract_fvars(
    exprs: &mut ExprArena,
    expr: ExprId,
    fvars: &[FVarId],
) -> Result<ExprId, SubstError> {
    if exprs.get(expr).is_none() {
        return Err(SubstError::InvalidExpr);
    }
    if fvars.is_empty() || (!exprs.has_fvar(expr) && !exprs.has_loose_bvar_ge(expr, 0)) {
        return Ok(expr);
    }
    let n = u32::try_from(fvars.len()).map_err(|_| SubstError::BVarOverflow)?;
    let mut memo: BTreeMap<(ExprId, u32), ExprId> = BTreeMap::new();
    let mut stack: Vec<(ExprId, u32, bool)> = vec![(expr, 0, false)];
    while let Some((cur, offset, expanded)) = stack.pop() {
        if memo.contains_key(&(cur, offset)) {
            continue;
        }
        if !exprs.has_fvar(cur) && !exprs.has_loose_bvar_ge(cur, offset) {
            memo.insert((cur, offset), cur);
            continue;
        }
        let node = exprs.get(cur).ok_or(SubstError::InvalidExpr)?;
        match node {
            Expr::FVar(fv) => {
                let res = replace_fvar(exprs, cur, fv, offset, fvars)?;
                memo.insert((cur, offset), res);
            }
            Expr::BVar(idx) => {
                let res = if idx >= offset {
                    let shifted = idx.checked_add(n).ok_or(SubstError::BVarOverflow)?;
                    exprs.bvar(shifted).ok_or(SubstError::ArenaExhausted)?
                } else {
                    cur
                };
                memo.insert((cur, offset), res);
            }
            Expr::Sort(_) | Expr::Const { .. } | Expr::Lit(_) => {
                memo.insert((cur, offset), cur);
            }
            _ => step_compound_offset(exprs, &mut stack, &mut memo, cur, node, offset, expanded)?,
        }
    }
    memo.get(&(expr, 0)).copied().ok_or(SubstError::InvalidExpr)
}

fn replace_fvar(
    exprs: &mut ExprArena,
    cur: ExprId,
    fv: FVarId,
    offset: u32,
    fvars: &[FVarId],
) -> Result<ExprId, SubstError> {
    for (rev_idx, &candidate) in fvars.iter().rev().enumerate() {
        if candidate == fv {
            let rev_u32 = u32::try_from(rev_idx).map_err(|_| SubstError::BVarOverflow)?;
            let bidx = offset
                .checked_add(rev_u32)
                .ok_or(SubstError::BVarOverflow)?;
            return exprs.bvar(bidx).ok_or(SubstError::ArenaExhausted);
        }
    }
    Ok(cur)
}

pub fn instantiate_level_params(
    levels: &mut LevelArena,
    exprs: &mut ExprArena,
    expr: ExprId,
    params: &[NameId],
    args: &[LevelId],
) -> Result<ExprId, SubstError> {
    if params.len() != args.len() {
        return Err(SubstError::LevelParamCountMismatch);
    }
    if exprs.get(expr).is_none() {
        return Err(SubstError::InvalidExpr);
    }
    if params.is_empty() {
        return Ok(expr);
    }
    let mut memo: BTreeMap<ExprId, ExprId> = BTreeMap::new();
    let mut stack: Vec<(ExprId, bool)> = vec![(expr, false)];
    while let Some((cur, expanded)) = stack.pop() {
        if memo.contains_key(&cur) {
            continue;
        }
        let node = exprs.get(cur).ok_or(SubstError::InvalidExpr)?;
        match node {
            Expr::BVar(_) | Expr::FVar(_) | Expr::Lit(_) => {
                memo.insert(cur, cur);
            }
            Expr::Sort(lvl) => {
                let nl = levels
                    .subst_params(lvl, params, args)
                    .ok_or(SubstError::InvalidLevel)?;
                let res = if nl == lvl {
                    cur
                } else {
                    exprs.sort(nl).ok_or(SubstError::ArenaExhausted)?
                };
                memo.insert(cur, res);
            }
            Expr::Const {
                name,
                levels: args_id,
            } => {
                let res = subst_const_levels(levels, exprs, cur, name, args_id, params, args)?;
                memo.insert(cur, res);
            }
            _ => step_compound_flat(exprs, &mut stack, &mut memo, cur, node, expanded)?,
        }
    }
    memo.get(&expr).copied().ok_or(SubstError::InvalidExpr)
}

fn subst_const_levels(
    levels: &mut LevelArena,
    exprs: &mut ExprArena,
    cur: ExprId,
    name: NameId,
    args_id: crate::expr::ConstArgsId,
    params: &[NameId],
    args: &[LevelId],
) -> Result<ExprId, SubstError> {
    let existing = exprs
        .get_levels(args_id)
        .ok_or(SubstError::InvalidExpr)?
        .to_vec();
    let mut changed = false;
    let mut next_levels = Vec::with_capacity(existing.len());
    for lvl in existing {
        let nl = levels
            .subst_params(lvl, params, args)
            .ok_or(SubstError::InvalidLevel)?;
        if nl != lvl {
            changed = true;
        }
        next_levels.push(nl);
    }
    if changed {
        exprs
            .const_expr(name, &next_levels)
            .ok_or(SubstError::ArenaExhausted)
    } else {
        Ok(cur)
    }
}

pub fn check_expr_level_params(
    levels: &LevelArena,
    exprs: &ExprArena,
    expr: ExprId,
    declared: &[NameId],
) -> Result<bool, SubstError> {
    let mut stack = vec![expr];
    let mut visited = BTreeSet::new();
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) {
            continue;
        }
        let node = exprs.get(cur).ok_or(SubstError::InvalidExpr)?;
        match node {
            Expr::BVar(_) | Expr::FVar(_) | Expr::Lit(_) => {}
            Expr::Sort(lvl) => {
                if !levels.all_params_declared(lvl, declared) {
                    return Ok(false);
                }
            }
            Expr::Const {
                levels: args_id, ..
            } => {
                let args = exprs.get_levels(args_id).ok_or(SubstError::InvalidExpr)?;
                for &lvl in args {
                    if !levels.all_params_declared(lvl, declared) {
                        return Ok(false);
                    }
                }
            }
            Expr::App { fn_expr, arg_expr } => {
                stack.push(fn_expr);
                stack.push(arg_expr);
            }
            Expr::Lam { ty, body, .. } | Expr::Forall { ty, body, .. } => {
                stack.push(ty);
                stack.push(body);
            }
            Expr::Let { ty, val, body, .. } => {
                stack.push(ty);
                stack.push(val);
                stack.push(body);
            }
            Expr::Proj { struct_expr, .. } => stack.push(struct_expr),
            Expr::MData { expr: inner } => stack.push(inner),
        }
    }
    Ok(true)
}

fn step_compound_offset(
    exprs: &mut ExprArena,
    stack: &mut Vec<(ExprId, u32, bool)>,
    memo: &mut BTreeMap<(ExprId, u32), ExprId>,
    cur: ExprId,
    node: Expr,
    offset: u32,
    expanded: bool,
) -> Result<(), SubstError> {
    if !expanded {
        return push_children_offset(stack, memo, cur, node, offset);
    }
    let res = rebuild_node(exprs, cur, node, |child, shift| {
        let child_off = if shift {
            offset.checked_add(1).ok_or(SubstError::BVarOverflow)?
        } else {
            offset
        };
        memo.get(&(child, child_off))
            .copied()
            .ok_or(SubstError::InvalidExpr)
    })?;
    memo.insert((cur, offset), res);
    Ok(())
}

fn push_children_offset(
    stack: &mut Vec<(ExprId, u32, bool)>,
    memo: &BTreeMap<(ExprId, u32), ExprId>,
    cur: ExprId,
    node: Expr,
    offset: u32,
) -> Result<(), SubstError> {
    stack.push((cur, offset, true));
    match node {
        Expr::App { fn_expr, arg_expr } => {
            push_pending(stack, memo, arg_expr, offset);
            push_pending(stack, memo, fn_expr, offset);
        }
        Expr::Lam { ty, body, .. } | Expr::Forall { ty, body, .. } => {
            let next_off = offset.checked_add(1).ok_or(SubstError::BVarOverflow)?;
            push_pending(stack, memo, body, next_off);
            push_pending(stack, memo, ty, offset);
        }
        Expr::Let { ty, val, body, .. } => {
            let next_off = offset.checked_add(1).ok_or(SubstError::BVarOverflow)?;
            push_pending(stack, memo, body, next_off);
            push_pending(stack, memo, val, offset);
            push_pending(stack, memo, ty, offset);
        }
        Expr::Proj { struct_expr, .. } => push_pending(stack, memo, struct_expr, offset),
        Expr::MData { expr: inner } => push_pending(stack, memo, inner, offset),
        Expr::BVar(_) | Expr::FVar(_) | Expr::Sort(_) | Expr::Const { .. } | Expr::Lit(_) => {}
    }
    Ok(())
}

fn step_compound_flat(
    exprs: &mut ExprArena,
    stack: &mut Vec<(ExprId, bool)>,
    memo: &mut BTreeMap<ExprId, ExprId>,
    cur: ExprId,
    node: Expr,
    expanded: bool,
) -> Result<(), SubstError> {
    if !expanded {
        stack.push((cur, true));
        match node {
            Expr::App { fn_expr, arg_expr } => {
                push_pending_flat(stack, memo, arg_expr);
                push_pending_flat(stack, memo, fn_expr);
            }
            Expr::Lam { ty, body, .. } | Expr::Forall { ty, body, .. } => {
                push_pending_flat(stack, memo, body);
                push_pending_flat(stack, memo, ty);
            }
            Expr::Let { ty, val, body, .. } => {
                push_pending_flat(stack, memo, body);
                push_pending_flat(stack, memo, val);
                push_pending_flat(stack, memo, ty);
            }
            Expr::Proj { struct_expr, .. } => push_pending_flat(stack, memo, struct_expr),
            Expr::MData { expr: inner } => push_pending_flat(stack, memo, inner),
            Expr::BVar(_) | Expr::FVar(_) | Expr::Sort(_) | Expr::Const { .. } | Expr::Lit(_) => {}
        }
        return Ok(());
    }
    let res = rebuild_node(exprs, cur, node, |child, _| {
        memo.get(&child).copied().ok_or(SubstError::InvalidExpr)
    })?;
    memo.insert(cur, res);
    Ok(())
}

fn rebuild_node<F>(
    exprs: &mut ExprArena,
    cur: ExprId,
    node: Expr,
    mut lookup: F,
) -> Result<ExprId, SubstError>
where
    F: FnMut(ExprId, bool) -> Result<ExprId, SubstError>,
{
    match node {
        Expr::App { fn_expr, arg_expr } => {
            let nf = lookup(fn_expr, false)?;
            let na = lookup(arg_expr, false)?;
            if nf == fn_expr && na == arg_expr {
                Ok(cur)
            } else {
                exprs.app(nf, na).ok_or(SubstError::ArenaExhausted)
            }
        }
        Expr::Lam {
            name,
            ty,
            body,
            binder_info,
        } => {
            let nt = lookup(ty, false)?;
            let nb = lookup(body, true)?;
            if nt == ty && nb == body {
                Ok(cur)
            } else {
                exprs
                    .lam(name, nt, nb, binder_info)
                    .ok_or(SubstError::ArenaExhausted)
            }
        }
        Expr::Forall {
            name,
            ty,
            body,
            binder_info,
        } => {
            let nt = lookup(ty, false)?;
            let nb = lookup(body, true)?;
            if nt == ty && nb == body {
                Ok(cur)
            } else {
                exprs
                    .forall(name, nt, nb, binder_info)
                    .ok_or(SubstError::ArenaExhausted)
            }
        }
        Expr::Let {
            name,
            ty,
            val,
            body,
            non_dep,
        } => {
            let nt = lookup(ty, false)?;
            let nv = lookup(val, false)?;
            let nb = lookup(body, true)?;
            if nt == ty && nv == val && nb == body {
                Ok(cur)
            } else {
                exprs
                    .let_expr(name, nt, nv, nb, non_dep)
                    .ok_or(SubstError::ArenaExhausted)
            }
        }
        Expr::Proj {
            type_name,
            idx,
            struct_expr,
        } => {
            let ns = lookup(struct_expr, false)?;
            if ns == struct_expr {
                Ok(cur)
            } else {
                exprs
                    .proj(type_name, idx, ns)
                    .ok_or(SubstError::ArenaExhausted)
            }
        }
        Expr::MData { expr: inner } => {
            let ni = lookup(inner, false)?;
            if ni == inner {
                Ok(cur)
            } else {
                exprs.mdata(ni).ok_or(SubstError::ArenaExhausted)
            }
        }
        Expr::BVar(_) | Expr::FVar(_) | Expr::Sort(_) | Expr::Const { .. } | Expr::Lit(_) => {
            Ok(cur)
        }
    }
}

fn push_pending(
    stack: &mut Vec<(ExprId, u32, bool)>,
    memo: &BTreeMap<(ExprId, u32), ExprId>,
    expr: ExprId,
    offset: u32,
) {
    if !memo.contains_key(&(expr, offset)) {
        stack.push((expr, offset, false));
    }
}

fn push_pending_flat(
    stack: &mut Vec<(ExprId, bool)>,
    memo: &BTreeMap<ExprId, ExprId>,
    expr: ExprId,
) {
    if !memo.contains_key(&expr) {
        stack.push((expr, false));
    }
}

#[cfg(test)]
mod tests {
    use super::{
        LocalContext, LocalDecl, SubstError, abstract_fvars, abstract1, check_expr_level_params,
        instantiate, instantiate_level_params, instantiate_rev, instantiate1,
    };
    use crate::expr::{BinderInfo, ExprArena};
    use crate::level::{LevelArena, NameTable};

    #[test]
    fn instantiate_and_abstract_roundtrip_including_high_bvars() -> Result<(), SubstError> {
        let mut names = NameTable::new();
        let mut levels = LevelArena::new();
        let mut exprs = ExprArena::new();
        let x = names.intern("x").ok_or(SubstError::ArenaExhausted)?;
        let y = names.intern("y").ok_or(SubstError::ArenaExhausted)?;
        let sort0 = exprs
            .sort(levels.zero())
            .ok_or(SubstError::ArenaExhausted)?;
        let one = levels
            .succ(levels.zero())
            .ok_or(SubstError::ArenaExhausted)?;
        let sort1 = exprs.sort(one).ok_or(SubstError::ArenaExhausted)?;

        let mut lctx = LocalContext::new();
        let f0 = lctx
            .push_cdecl(x, sort0, BinderInfo::Default)
            .ok_or(SubstError::ArenaExhausted)?;
        let f1 = lctx
            .push_ldecl(y, sort1, sort0, false)
            .ok_or(SubstError::ArenaExhausted)?;
        assert_eq!(lctx.len(), 2);
        assert!(matches!(lctx.get(f0), Some(LocalDecl::CDecl { .. })));
        assert_eq!(lctx.get(f1).and_then(LocalDecl::value), Some(sort0));

        let ef0 = exprs.fvar(f0).ok_or(SubstError::ArenaExhausted)?;
        let ef1 = exprs.fvar(f1).ok_or(SubstError::ArenaExhausted)?;
        let b0 = exprs.bvar(0).ok_or(SubstError::ArenaExhausted)?;
        let inner = exprs.app(b0, ef1).ok_or(SubstError::ArenaExhausted)?;
        let term = exprs
            .lam(x, ef0, inner, BinderInfo::Default)
            .ok_or(SubstError::ArenaExhausted)?;

        let abs = abstract_fvars(&mut exprs, term, &[f0, f1])?;
        assert!(!exprs.has_fvar(abs));
        let restored = instantiate_rev(&mut exprs, abs, &[ef0, ef1])?;
        assert_eq!(restored, term);

        let closed_term = exprs
            .lam(x, sort0, b0, BinderInfo::Default)
            .ok_or(SubstError::ArenaExhausted)?;
        assert_eq!(instantiate1(&mut exprs, closed_term, sort1)?, closed_term);
        assert_eq!(abstract1(&mut exprs, closed_term, f0)?, closed_term);

        let b35 = exprs.bvar(35).ok_or(SubstError::ArenaExhausted)?;
        let shifted = instantiate(&mut exprs, b35, &[sort0, sort1])?;
        let b33 = exprs.bvar(33).ok_or(SubstError::ArenaExhausted)?;
        assert_eq!(shifted, b33);

        lctx.truncate(1);
        assert_eq!(lctx.len(), 1);
        assert!(lctx.get(f1).is_none());
        let f2 = lctx
            .push_cdecl(y, sort1, BinderInfo::Implicit)
            .ok_or(SubstError::ArenaExhausted)?;
        assert_ne!(f1, f2);
        Ok(())
    }

    #[test]
    fn instantiate_level_params_and_param_validation() -> Result<(), SubstError> {
        let mut names = NameTable::new();
        let mut levels = LevelArena::new();
        let mut exprs = ExprArena::new();
        let u = names.intern("u").ok_or(SubstError::ArenaExhausted)?;
        let v = names.intern("v").ok_or(SubstError::ArenaExhausted)?;
        let c = names.intern("C").ok_or(SubstError::ArenaExhausted)?;
        let lu = levels.param(u).ok_or(SubstError::ArenaExhausted)?;
        let lv = levels.param(v).ok_or(SubstError::ArenaExhausted)?;
        let max_uv = levels.max(lu, lv).ok_or(SubstError::ArenaExhausted)?;
        let sort_max = exprs.sort(max_uv).ok_or(SubstError::ArenaExhausted)?;
        let const_c = exprs
            .const_expr(c, &[lu])
            .ok_or(SubstError::ArenaExhausted)?;
        let app = exprs
            .app(sort_max, const_c)
            .ok_or(SubstError::ArenaExhausted)?;

        assert!(check_expr_level_params(&levels, &exprs, app, &[u, v])?);
        assert!(!check_expr_level_params(&levels, &exprs, app, &[u])?);

        let zero = levels.zero();
        let one = levels.succ(zero).ok_or(SubstError::ArenaExhausted)?;
        let inst = instantiate_level_params(&mut levels, &mut exprs, app, &[u, v], &[zero, one])?;
        let expected_sort = exprs.sort(one).ok_or(SubstError::ArenaExhausted)?;
        let expected_const = exprs
            .const_expr(c, &[zero])
            .ok_or(SubstError::ArenaExhausted)?;
        let expected = exprs
            .app(expected_sort, expected_const)
            .ok_or(SubstError::ArenaExhausted)?;
        assert_eq!(inst, expected);
        assert_eq!(
            instantiate_level_params(&mut levels, &mut exprs, app, &[u], &[zero, one]),
            Err(SubstError::LevelParamCountMismatch)
        );
        Ok(())
    }
}
