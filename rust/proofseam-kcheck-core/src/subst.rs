use alloc::vec;
use alloc::vec::Vec;
use core::fmt;

use crate::expr::{BinderInfo, Expr, ExprArena, ExprId, FVarId};
use crate::level::{LevelArena, LevelId, NameId};
use crate::table::{Cache, pair_key};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SubstError {
    InvalidExpr,
    InvalidLevel,
    LevelParamCountMismatch,
    ArenaExhausted,
    BVarOverflow,
    WorkLimitExceeded,
}

impl fmt::Display for SubstError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidExpr => f.write_str("invalid expression id"),
            Self::InvalidLevel => f.write_str("invalid universe level id"),
            Self::LevelParamCountMismatch => f.write_str("universe level parameter count mismatch"),
            Self::ArenaExhausted => f.write_str("arena capacity exhausted"),
            Self::BVarOverflow => f.write_str("bound variable index overflow"),
            Self::WorkLimitExceeded => f.write_str("substitution work limit exceeded"),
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
    next_id: u32,
}

impl LocalContext {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            decls: Vec::new(),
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
        let pos = self
            .decls
            .binary_search_by_key(&fvar, |decl| decl.fvar())
            .ok()?;
        self.decls.get(pos).copied()
    }

    pub fn push_cdecl(
        &mut self,
        name: NameId,
        ty: ExprId,
        binder_info: BinderInfo,
    ) -> Option<FVarId> {
        let fvar = self.alloc_fvar()?;
        self.decls.push(LocalDecl::CDecl {
            fvar,
            name,
            ty,
            binder_info,
        });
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
        self.decls.push(LocalDecl::LDecl {
            fvar,
            name,
            ty,
            val,
            non_dep,
        });
        Some(fvar)
    }

    pub fn pop(&mut self) -> Option<LocalDecl> {
        self.decls.pop()
    }

    pub fn truncate(&mut self, len: usize) {
        self.decls.truncate(len);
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
    transform(
        exprs,
        expr,
        cutoff,
        true,
        |exprs, cur, offset| !exprs.has_loose_bvar_ge(cur, offset),
        |exprs, cur, offset, node| match node {
            Expr::BVar(idx) if idx >= offset => {
                let shifted = idx.checked_add(amount).ok_or(SubstError::BVarOverflow)?;
                exprs.bvar(shifted).ok_or(SubstError::ArenaExhausted)
            }
            _ => Ok(cur),
        },
    )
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
    if subst.iter().any(|&id| exprs.get(id).is_none()) {
        return Err(SubstError::InvalidExpr);
    }
    if subst.is_empty() || !exprs.has_loose_bvar_ge(expr, 0) {
        return Ok(expr);
    }
    let n = u32::try_from(subst.len()).map_err(|_| SubstError::BVarOverflow)?;
    if let Some(Expr::BVar(idx)) = exprs.get(expr) {
        return replace_bvar(exprs, expr, idx, 0, n, subst, reverse);
    }
    transform(
        exprs,
        expr,
        0,
        true,
        |exprs, cur, offset| !exprs.has_loose_bvar_ge(cur, offset),
        |exprs, cur, offset, node| match node {
            Expr::BVar(idx) => replace_bvar(exprs, cur, idx, offset, n, subst, reverse),
            _ => Ok(cur),
        },
    )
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
    if let Some(Expr::FVar(fv)) = exprs.get(expr) {
        return replace_fvar(exprs, expr, fv, 0, fvars);
    }
    transform(
        exprs,
        expr,
        0,
        true,
        |exprs, cur, offset| !exprs.has_fvar(cur) && !exprs.has_loose_bvar_ge(cur, offset),
        |exprs, cur, offset, node| match node {
            Expr::FVar(fv) => replace_fvar(exprs, cur, fv, offset, fvars),
            Expr::BVar(idx) if idx >= offset => {
                let shifted = idx.checked_add(n).ok_or(SubstError::BVarOverflow)?;
                exprs.bvar(shifted).ok_or(SubstError::ArenaExhausted)
            }
            _ => Ok(cur),
        },
    )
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
    if params.is_empty() || !exprs.may_have_level_param(expr) {
        return Ok(expr);
    }
    transform(
        exprs,
        expr,
        0,
        false,
        |exprs, cur, _| !exprs.may_have_level_param(cur),
        |exprs, cur, _, node| match node {
            Expr::Sort(lvl) => {
                let next = levels
                    .subst_params(lvl, params, args)
                    .ok_or(SubstError::InvalidLevel)?;
                exprs.sort(next).ok_or(SubstError::ArenaExhausted)
            }
            Expr::Const {
                name,
                levels: args_id,
            } => subst_const_levels(levels, exprs, cur, name, args_id, params, args),
            _ => Ok(cur),
        },
    )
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
    let existing = exprs.get_levels(args_id).ok_or(SubstError::InvalidExpr)?;
    let mut changed = None;
    for (i, &lvl) in existing.iter().enumerate() {
        let nl = levels
            .subst_params(lvl, params, args)
            .ok_or(SubstError::InvalidLevel)?;
        if nl != lvl {
            let next = changed.get_or_insert_with(|| existing.to_vec());
            *next.get_mut(i).ok_or(SubstError::InvalidExpr)? = nl;
        }
    }
    changed.map_or(Ok(cur), |next| {
        exprs
            .const_expr(name, &next)
            .ok_or(SubstError::ArenaExhausted)
    })
}

pub fn check_expr_level_params(
    levels: &LevelArena,
    exprs: &ExprArena,
    expr: ExprId,
    declared: &[NameId],
) -> Result<bool, SubstError> {
    let mut stack = vec![expr];
    let mut visited = Cache::new();
    while let Some(cur) = stack.pop() {
        let key = u64::from(cur.0);
        if !exprs.may_have_level_param(cur) || visited.get(key).is_some() {
            continue;
        }
        visited.insert(key, 0);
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

#[derive(Clone, Copy, Debug)]
enum Task {
    Visit(ExprId, u32),
    Build(ExprId, u32),
}

#[derive(Clone, Debug, Default)]
pub(crate) struct Scratch {
    tasks: Vec<Task>,
    values: Vec<ExprId>,
    memo: Cache,
}

fn transform(
    exprs: &mut ExprArena,
    expr: ExprId,
    cutoff: u32,
    under_binders: bool,
    keep: impl Fn(&ExprArena, ExprId, u32) -> bool,
    mut leaf: impl FnMut(&mut ExprArena, ExprId, u32, Expr) -> Result<ExprId, SubstError>,
) -> Result<ExprId, SubstError> {
    let mut scratch = core::mem::take(&mut exprs.subst);
    scratch.tasks.push(Task::Visit(expr, cutoff));
    let result = run_tasks(exprs, &mut scratch, under_binders, keep, &mut leaf);
    scratch.tasks.clear();
    scratch.values.clear();
    scratch.memo.clear();
    exprs.subst = scratch;
    result
}

fn run_tasks(
    exprs: &mut ExprArena,
    scratch: &mut Scratch,
    under_binders: bool,
    keep: impl Fn(&ExprArena, ExprId, u32) -> bool,
    leaf: &mut impl FnMut(&mut ExprArena, ExprId, u32, Expr) -> Result<ExprId, SubstError>,
) -> Result<ExprId, SubstError> {
    let mut unshared = 16_u32;
    while let Some(task) = scratch.tasks.pop() {
        let value = match task {
            Task::Visit(cur, offset) => {
                if keep(exprs, cur, offset) {
                    scratch.values.push(cur);
                    continue;
                }
                let node = exprs.get(cur).ok_or(SubstError::InvalidExpr)?;
                let (first, second, body) = match node {
                    Expr::App { fn_expr, arg_expr } => (fn_expr, Some(arg_expr), None),
                    Expr::Lam { ty, body, .. } | Expr::Forall { ty, body, .. } => {
                        (ty, None, Some(body))
                    }
                    Expr::Let { ty, val, body, .. } => (ty, Some(val), Some(body)),
                    Expr::Proj { struct_expr, .. } | Expr::MData { expr: struct_expr } => {
                        (struct_expr, None, None)
                    }
                    _ => {
                        let value = leaf(exprs, cur, offset, node)?;
                        scratch.values.push(value);
                        continue;
                    }
                };
                if unshared == 0
                    && let Some(known) = scratch.memo.get(pair_key(cur.0, offset))
                {
                    scratch.values.push(ExprId(known));
                    continue;
                }
                if !exprs.burn() {
                    return Err(SubstError::WorkLimitExceeded);
                }
                scratch.tasks.push(Task::Build(cur, offset));
                if let Some(body) = body {
                    let next = offset
                        .checked_add(u32::from(under_binders))
                        .ok_or(SubstError::BVarOverflow)?;
                    scratch.tasks.push(Task::Visit(body, next));
                }
                if let Some(second) = second {
                    scratch.tasks.push(Task::Visit(second, offset));
                }
                scratch.tasks.push(Task::Visit(first, offset));
                continue;
            }
            Task::Build(cur, offset) => {
                let node = exprs.get(cur).ok_or(SubstError::InvalidExpr)?;
                let value = rebuild_node(exprs, cur, node, &mut scratch.values)?;
                if unshared > 0 {
                    unshared = unshared.saturating_sub(1);
                } else if !scratch.tasks.is_empty() {
                    scratch.memo.insert(pair_key(cur.0, offset), value.0);
                }
                value
            }
        };
        scratch.values.push(value);
    }
    scratch.values.pop().ok_or(SubstError::InvalidExpr)
}

fn rebuild_node(
    exprs: &mut ExprArena,
    cur: ExprId,
    node: Expr,
    values: &mut Vec<ExprId>,
) -> Result<ExprId, SubstError> {
    let mut pop = || values.pop().ok_or(SubstError::InvalidExpr);
    let rebuilt = match node {
        Expr::App { fn_expr, arg_expr } => {
            let (arg, function) = (pop()?, pop()?);
            if (function, arg) == (fn_expr, arg_expr) {
                return Ok(cur);
            }
            exprs.app(function, arg)
        }
        Expr::Lam {
            name,
            ty: old_ty,
            body: old_body,
            binder_info,
        } => {
            let (body, ty) = (pop()?, pop()?);
            if (ty, body) == (old_ty, old_body) {
                return Ok(cur);
            }
            exprs.lam(name, ty, body, binder_info)
        }
        Expr::Forall {
            name,
            ty: old_ty,
            body: old_body,
            binder_info,
        } => {
            let (body, ty) = (pop()?, pop()?);
            if (ty, body) == (old_ty, old_body) {
                return Ok(cur);
            }
            exprs.forall(name, ty, body, binder_info)
        }
        Expr::Let {
            name,
            ty: old_ty,
            val: old_val,
            body: old_body,
            non_dep,
        } => {
            let (body, val, ty) = (pop()?, pop()?, pop()?);
            if (ty, val, body) == (old_ty, old_val, old_body) {
                return Ok(cur);
            }
            exprs.let_expr(name, ty, val, body, non_dep)
        }
        Expr::Proj {
            type_name,
            idx,
            struct_expr,
        } => {
            let value = pop()?;
            if value == struct_expr {
                return Ok(cur);
            }
            exprs.proj(type_name, idx, value)
        }
        Expr::MData { expr } => {
            let value = pop()?;
            if value == expr {
                return Ok(cur);
            }
            exprs.mdata(value)
        }
        Expr::BVar(_) | Expr::FVar(_) | Expr::Sort(_) | Expr::Const { .. } | Expr::Lit(_) => {
            return Err(SubstError::InvalidExpr);
        }
    };
    rebuilt.ok_or(SubstError::ArenaExhausted)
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
        assert_eq!(
            instantiate(
                &mut exprs,
                sort0,
                &[ef0, crate::expr::ExprId(u32::MAX), ef1]
            ),
            Err(SubstError::InvalidExpr)
        );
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

    #[test]
    fn nested_lift_failure_does_not_leak_substitutions() -> Result<(), SubstError> {
        let mut exprs = ExprArena::new();
        let b0 = exprs.bvar(0).ok_or(SubstError::ArenaExhausted)?;
        let b1 = exprs.bvar(1).ok_or(SubstError::ArenaExhausted)?;
        let max = exprs.bvar(u32::MAX).ok_or(SubstError::ArenaExhausted)?;
        let term = exprs
            .lam(crate::level::NameId(0), b0, b1, BinderInfo::Default)
            .ok_or(SubstError::ArenaExhausted)?;
        assert_eq!(
            instantiate1(&mut exprs, term, max),
            Err(SubstError::BVarOverflow)
        );
        assert_eq!(instantiate1(&mut exprs, term, b0)?, term);
        let sort = exprs
            .sort(crate::level::LevelId(0))
            .ok_or(SubstError::ArenaExhausted)?;
        let closed = exprs
            .lam(crate::level::NameId(0), sort, sort, BinderInfo::Default)
            .ok_or(SubstError::ArenaExhausted)?;
        assert_eq!(instantiate1(&mut exprs, term, sort)?, closed);
        Ok(())
    }
}
