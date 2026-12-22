use alloc::vec;
use alloc::vec::Vec;
use core::fmt;

use crate::expr::{BinderInfo, Expr, ExprArena, ExprId, FVarId};
use crate::level::{Level, LevelArena, LevelId, NameId};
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
    by_id: Vec<Option<LocalDecl>>,
    next_id: u32,
}

impl LocalContext {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            decls: Vec::new(),
            by_id: Vec::new(),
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

    #[inline(always)]
    pub fn get(&self, fvar: FVarId) -> Option<LocalDecl> {
        let idx = usize::try_from(fvar.0).ok()?;
        self.by_id.get(idx).copied().flatten()
    }

    fn record(&mut self, decl: LocalDecl) -> Option<()> {
        let idx = usize::try_from(decl.fvar().0).ok()?;
        if self.by_id.len() <= idx {
            self.by_id.resize(idx.checked_add(1)?, None);
        }
        *self.by_id.get_mut(idx)? = Some(decl);
        self.decls.push(decl);
        Some(())
    }

    pub fn push_cdecl(
        &mut self,
        name: NameId,
        ty: ExprId,
        binder_info: BinderInfo,
    ) -> Option<FVarId> {
        let fvar = self.alloc_fvar()?;
        self.record(LocalDecl::CDecl {
            fvar,
            name,
            ty,
            binder_info,
        })?;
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
        self.record(LocalDecl::LDecl {
            fvar,
            name,
            ty,
            val,
            non_dep,
        })?;
        Some(fvar)
    }

    pub fn pop(&mut self) -> Option<LocalDecl> {
        let decl = self.decls.pop()?;
        if let Ok(idx) = usize::try_from(decl.fvar().0)
            && let Some(slot) = self.by_id.get_mut(idx)
        {
            *slot = None;
        }
        Some(decl)
    }

    pub fn truncate(&mut self, len: usize) {
        while self.decls.len() > len {
            if let Some(decl) = self.decls.pop()
                && let Ok(idx) = usize::try_from(decl.fvar().0)
                && let Some(slot) = self.by_id.get_mut(idx)
            {
                *slot = None;
            }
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
    let limit = u32::try_from(exprs.len()).unwrap_or(u32::MAX);
    if expr.0 >= limit || subst.iter().any(|&id| id.0 >= limit) {
        return Err(SubstError::InvalidExpr);
    }
    if subst.is_empty() || !exprs.has_loose_bvar_ge(expr, 0) {
        return Ok(expr);
    }
    let n = u32::try_from(subst.len()).map_err(|_| SubstError::BVarOverflow)?;
    if let Some(Expr::BVar(idx)) = exprs.get(expr) {
        return replace_bvar(exprs, expr, idx, 0, n, subst, reverse);
    }
    let mut scratch = core::mem::take(&mut exprs.subst);
    let result = run_instantiate(exprs, &mut scratch, expr, subst, n, reverse);
    scratch.frames.clear();
    scratch.memo.clear();
    exprs.subst = scratch;
    result
}

const FRAME_APP: u32 = 0;
const FRAME_LAM: u32 = 1;
const FRAME_FORALL: u32 = 2;
const FRAME_LET: u32 = 3;
const FRAME_PROJ: u32 = 4;
const FRAME_MDATA: u32 = 5;

#[derive(Clone, Copy, Debug)]
struct Frame {
    cur: ExprId,
    offset: u32,
    a: ExprId,
    b: u32,
    c: ExprId,
    d: u32,
    flags: u32,
}

const fn frame_flags(kind: u32, state: u32, extra: u32) -> u32 {
    kind | state.wrapping_shl(4) | extra.wrapping_shl(8)
}

fn frame_state(flags: u32, state: u32) -> u32 {
    (flags & !0xf0) | state.wrapping_shl(4)
}

fn binder_info(flags: u32) -> BinderInfo {
    match flags.wrapping_shr(8) & 0xf {
        1 => BinderInfo::Implicit,
        2 => BinderInfo::StrictImplicit,
        3 => BinderInfo::InstImplicit,
        _ => BinderInfo::Default,
    }
}

const fn binder_code(info: BinderInfo) -> u32 {
    match info {
        BinderInfo::Default => 0,
        BinderInfo::Implicit => 1,
        BinderInfo::StrictImplicit => 2,
        BinderInfo::InstImplicit => 3,
    }
}

fn finish(
    unshared: &mut u32,
    scratch: &mut Scratch,
    cur: ExprId,
    offset: u32,
    value: ExprId,
) {
    if *unshared > 0 {
        *unshared = unshared.saturating_sub(1);
    } else if !scratch.frames.is_empty() {
        scratch.memo.insert(pair_key(cur.0, offset), value.0);
    }
}

fn run_instantiate(
    exprs: &mut ExprArena,
    scratch: &mut Scratch,
    root: ExprId,
    subst: &[ExprId],
    n: u32,
    reverse: bool,
) -> Result<ExprId, SubstError> {
    let mut unshared = 64_u32;
    let mut cur = root;
    let mut offset = 0_u32;
    let mut deliver: Option<ExprId> = None;
    let mut known_open = false;
    loop {
        if let Some(mut value) = deliver.take() {
            loop {
                let Some(frame) = scratch.frames.last().copied() else {
                    return Ok(value);
                };
                let kind = frame.flags & 0xf;
                let state = frame.flags.wrapping_shr(4) & 0xf;
                match kind {
                    FRAME_APP => {
                        if state == 0 {
                            let Some(top) = scratch.frames.last_mut() else {
                                return Err(SubstError::InvalidExpr);
                            };
                            top.a = value;
                            top.flags = frame_flags(FRAME_APP, 1, 0);
                            cur = top.c;
                            offset = top.offset;
                            known_open = true;
                            break;
                        }
                        let (function, arg) = if state == 2 {
                            (value, frame.c)
                        } else {
                            (frame.a, value)
                        };
                        let built = exprs
                            .app(function, arg)
                            .ok_or(SubstError::ArenaExhausted)?;
                        scratch.frames.pop();
                        finish(&mut unshared, scratch, frame.cur, frame.offset, built);
                        value = built;
                    }
                    FRAME_LAM | FRAME_FORALL => {
                        if state == 0 {
                            let next = frame
                                .offset
                                .checked_add(1)
                                .ok_or(SubstError::BVarOverflow)?;
                            let Some(top) = scratch.frames.last_mut() else {
                                return Err(SubstError::InvalidExpr);
                            };
                            top.a = value;
                            top.flags = frame_state(frame.flags, 1);
                            cur = top.c;
                            offset = next;
                            known_open = true;
                            break;
                        }
                        let (ty, body) = if state == 2 {
                            (value, frame.c)
                        } else {
                            (frame.a, value)
                        };
                        let built = if kind == FRAME_LAM {
                            exprs.lam(NameId(frame.b), ty, body, binder_info(frame.flags))
                        } else {
                            exprs.forall(NameId(frame.b), ty, body, binder_info(frame.flags))
                        }
                        .ok_or(SubstError::ArenaExhausted)?;
                        scratch.frames.pop();
                        finish(&mut unshared, scratch, frame.cur, frame.offset, built);
                        value = built;
                    }
                    FRAME_LET => {
                        if state == 0 {
                            let Some(top) = scratch.frames.last_mut() else {
                                return Err(SubstError::InvalidExpr);
                            };
                            top.d = value.0;
                            top.flags = frame_state(frame.flags, 1);
                            cur = top.a;
                            offset = frame.offset;
                            break;
                        }
                        if state == 1 {
                            let next = frame
                                .offset
                                .checked_add(1)
                                .ok_or(SubstError::BVarOverflow)?;
                            let Some(top) = scratch.frames.last_mut() else {
                                return Err(SubstError::InvalidExpr);
                            };
                            top.a = value;
                            top.flags = frame_state(frame.flags, 2);
                            cur = top.c;
                            offset = next;
                            break;
                        }
                        let built = exprs
                            .let_expr(
                                NameId(frame.b),
                                ExprId(frame.d),
                                frame.a,
                                value,
                                frame.flags & 0x100 != 0,
                            )
                            .ok_or(SubstError::ArenaExhausted)?;
                        scratch.frames.pop();
                        finish(&mut unshared, scratch, frame.cur, frame.offset, built);
                        value = built;
                    }
                    FRAME_PROJ => {
                        let built = exprs
                            .proj(NameId(frame.b), frame.d, value)
                            .ok_or(SubstError::ArenaExhausted)?;
                        scratch.frames.pop();
                        finish(&mut unshared, scratch, frame.cur, frame.offset, built);
                        value = built;
                    }
                    _ => {
                        let built = exprs.mdata(value).ok_or(SubstError::ArenaExhausted)?;
                        scratch.frames.pop();
                        finish(&mut unshared, scratch, frame.cur, frame.offset, built);
                        value = built;
                    }
                }
            }
            continue;
        }
        if !known_open && !exprs.has_loose_bvar_ge(cur, offset) {
            deliver = Some(cur);
            continue;
        }
        known_open = false;
        let Some(node) = exprs.get(cur) else {
            return Err(SubstError::InvalidExpr);
        };
        if let Expr::BVar(idx) = node {
            let value = replace_bvar(exprs, cur, idx, offset, n, subst, reverse)?;
            deliver = Some(value);
            continue;
        }
        if unshared == 0
            && let Some(known) = scratch.memo.get(pair_key(cur.0, offset))
        {
            deliver = Some(ExprId(known));
            continue;
        }
        if !exprs.burn() {
            return Err(SubstError::WorkLimitExceeded);
        }
        match node {
            Expr::App { fn_expr, arg_expr } => {
                let fn_open = exprs.has_loose_bvar_ge(fn_expr, offset);
                let arg_open = exprs.has_loose_bvar_ge(arg_expr, offset);
                if !fn_open {
                    if !arg_open {
                        deliver = Some(cur);
                        continue;
                    }
                    scratch.frames.push(Frame {
                        cur,
                        offset,
                        a: fn_expr,
                        b: 0,
                        c: arg_expr,
                        d: 0,
                        flags: frame_flags(FRAME_APP, 1, 0),
                    });
                    cur = arg_expr;
                } else if !arg_open {
                    scratch.frames.push(Frame {
                        cur,
                        offset,
                        a: ExprId(0),
                        b: 0,
                        c: arg_expr,
                        d: 0,
                        flags: frame_flags(FRAME_APP, 2, 0),
                    });
                    cur = fn_expr;
                } else {
                    scratch.frames.push(Frame {
                        cur,
                        offset,
                        a: ExprId(0),
                        b: 0,
                        c: arg_expr,
                        d: 0,
                        flags: frame_flags(FRAME_APP, 0, 0),
                    });
                    cur = fn_expr;
                }
                known_open = true;
            }
            Expr::Lam {
                name,
                ty,
                body,
                binder_info,
            } => {
                let next = offset.checked_add(1).ok_or(SubstError::BVarOverflow)?;
                let ty_open = exprs.has_loose_bvar_ge(ty, offset);
                let body_open = exprs.has_loose_bvar_ge(body, next);
                if !ty_open && !body_open {
                    deliver = Some(cur);
                    continue;
                }
                if !ty_open {
                    scratch.frames.push(Frame {
                        cur,
                        offset,
                        a: ty,
                        b: name.0,
                        c: body,
                        d: 0,
                        flags: frame_flags(FRAME_LAM, 1, binder_code(binder_info)),
                    });
                    cur = body;
                    offset = next;
                } else if !body_open {
                    scratch.frames.push(Frame {
                        cur,
                        offset,
                        a: ExprId(0),
                        b: name.0,
                        c: body,
                        d: 0,
                        flags: frame_flags(FRAME_LAM, 2, binder_code(binder_info)),
                    });
                    cur = ty;
                } else {
                    scratch.frames.push(Frame {
                        cur,
                        offset,
                        a: ExprId(0),
                        b: name.0,
                        c: body,
                        d: 0,
                        flags: frame_flags(FRAME_LAM, 0, binder_code(binder_info)),
                    });
                    cur = ty;
                }
                known_open = true;
            }
            Expr::Forall {
                name,
                ty,
                body,
                binder_info,
            } => {
                let next = offset.checked_add(1).ok_or(SubstError::BVarOverflow)?;
                let ty_open = exprs.has_loose_bvar_ge(ty, offset);
                let body_open = exprs.has_loose_bvar_ge(body, next);
                if !ty_open && !body_open {
                    deliver = Some(cur);
                    continue;
                }
                if !ty_open {
                    scratch.frames.push(Frame {
                        cur,
                        offset,
                        a: ty,
                        b: name.0,
                        c: body,
                        d: 0,
                        flags: frame_flags(FRAME_FORALL, 1, binder_code(binder_info)),
                    });
                    cur = body;
                    offset = next;
                } else if !body_open {
                    scratch.frames.push(Frame {
                        cur,
                        offset,
                        a: ExprId(0),
                        b: name.0,
                        c: body,
                        d: 0,
                        flags: frame_flags(FRAME_FORALL, 2, binder_code(binder_info)),
                    });
                    cur = ty;
                } else {
                    scratch.frames.push(Frame {
                        cur,
                        offset,
                        a: ExprId(0),
                        b: name.0,
                        c: body,
                        d: 0,
                        flags: frame_flags(FRAME_FORALL, 0, binder_code(binder_info)),
                    });
                    cur = ty;
                }
                known_open = true;
            }
            Expr::Let {
                name,
                ty,
                val,
                body,
                non_dep,
            } => {
                scratch.frames.push(Frame {
                    cur,
                    offset,
                    a: val,
                    b: name.0,
                    c: body,
                    d: 0,
                    flags: frame_flags(FRAME_LET, 0, u32::from(non_dep)),
                });
                cur = ty;
            }
            Expr::Proj {
                type_name,
                idx,
                struct_expr,
            } => {
                scratch.frames.push(Frame {
                    cur,
                    offset,
                    a: ExprId(0),
                    b: type_name.0,
                    c: cur,
                    d: idx,
                    flags: frame_flags(FRAME_PROJ, 0, 0),
                });
                cur = struct_expr;
            }
            Expr::MData { expr: inner } => {
                scratch.frames.push(Frame {
                    cur,
                    offset,
                    a: ExprId(0),
                    b: 0,
                    c: cur,
                    d: 0,
                    flags: frame_flags(FRAME_MDATA, 0, 0),
                });
                cur = inner;
            }
            _ => {
                deliver = Some(cur);
            }
        }
    }
}

#[inline(always)]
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
    let mut identity = true;
    for (&param, &arg) in params.iter().zip(args) {
        if levels.get(arg) != Some(Level::Param(param)) {
            identity = false;
            break;
        }
    }
    if identity {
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

#[derive(Clone, Debug, Default)]
pub(crate) struct VisitedBits {
    bits: Vec<u64>,
    words: Vec<u32>,
}

impl VisitedBits {
    fn clear(&mut self) -> Option<()> {
        for &word in &self.words {
            let idx = usize::try_from(word).ok()?;
            *self.bits.get_mut(idx)? = 0;
        }
        self.words.clear();
        Some(())
    }

    #[inline(always)]
    fn test_set(&mut self, idx: usize) -> Option<bool> {
        let word_idx = idx.wrapping_shr(6);
        if self.bits.len() <= word_idx {
            self.bits.resize(word_idx.checked_add(1)?, 0);
        }
        let bit = 1_u64.wrapping_shl(u32::try_from(idx & 63).ok()?);
        let word = self.bits.get_mut(word_idx)?;
        let seen = (*word & bit) != 0;
        if !seen {
            if *word == 0 {
                self.words.push(u32::try_from(word_idx).ok()?);
            }
            *word |= bit;
        }
        Some(seen)
    }
}

fn level_params_declared(
    levels: &LevelArena,
    start: LevelId,
    declared: &[NameId],
    visited: &mut VisitedBits,
    stack: &mut Vec<LevelId>,
) -> Result<bool, SubstError> {
    stack.push(start);
    while let Some(cur) = stack.pop() {
        let Ok(idx) = usize::try_from(cur.0) else {
            return Err(SubstError::InvalidLevel);
        };
        if idx >= levels.len() {
            return Err(SubstError::InvalidLevel);
        }
        if visited.test_set(idx).ok_or(SubstError::InvalidLevel)? {
            continue;
        }
        match levels.get(cur).ok_or(SubstError::InvalidLevel)? {
            Level::Zero => {}
            Level::Param(name) => {
                if !declared.contains(&name) {
                    return Ok(false);
                }
            }
            Level::Succ(inner) => stack.push(inner),
            Level::Max(lhs, rhs) | Level::IMax(lhs, rhs) => {
                stack.push(lhs);
                stack.push(rhs);
            }
        }
    }
    Ok(true)
}

pub fn check_expr_level_params(
    levels: &LevelArena,
    exprs: &ExprArena,
    expr: ExprId,
    declared: &[NameId],
) -> Result<bool, SubstError> {
    let mut stack = vec![expr];
    let mut levels_stack = Vec::new();
    let mut visited = VisitedBits::default();
    let mut level_visited = VisitedBits::default();
    check_expr_level_params_impl(
        levels,
        exprs,
        declared,
        &mut stack,
        &mut levels_stack,
        &mut visited,
        &mut level_visited,
    )
}

pub(crate) fn check_expr_level_params_cached(
    levels: &LevelArena,
    exprs: &mut ExprArena,
    expr: ExprId,
    declared: &[NameId],
) -> Result<bool, SubstError> {
    let mut stack = core::mem::take(&mut exprs.level_check_stack);
    let mut levels_stack = core::mem::take(&mut exprs.level_check_levels);
    let mut visited = core::mem::take(&mut exprs.level_check_visited);
    let mut level_visited = core::mem::take(&mut exprs.level_check_levels_visited);
    stack.clear();
    levels_stack.clear();
    let _ = visited.clear();
    let _ = level_visited.clear();
    stack.push(expr);
    let result = check_expr_level_params_impl(
        levels,
        exprs,
        declared,
        &mut stack,
        &mut levels_stack,
        &mut visited,
        &mut level_visited,
    );
    let _ = visited.clear();
    let _ = level_visited.clear();
    exprs.level_check_stack = stack;
    exprs.level_check_levels = levels_stack;
    exprs.level_check_visited = visited;
    exprs.level_check_levels_visited = level_visited;
    result
}

fn check_expr_level_params_impl(
    levels: &LevelArena,
    exprs: &ExprArena,
    declared: &[NameId],
    stack: &mut Vec<ExprId>,
    levels_stack: &mut Vec<LevelId>,
    visited: &mut VisitedBits,
    level_visited: &mut VisitedBits,
) -> Result<bool, SubstError> {
    while let Some(cur) = stack.pop() {
        let Ok(idx) = usize::try_from(cur.0) else {
            return Err(SubstError::InvalidExpr);
        };
        if idx >= exprs.len() {
            return Err(SubstError::InvalidExpr);
        }
        if !exprs.may_have_level_param(cur)
            || visited.test_set(idx).ok_or(SubstError::InvalidExpr)?
        {
            continue;
        }
        let node = exprs.get(cur).ok_or(SubstError::InvalidExpr)?;
        match node {
            Expr::BVar(_) | Expr::FVar(_) | Expr::Lit(_) => {}
            Expr::Sort(lvl) => {
                if !level_params_declared(
                    levels,
                    lvl,
                    declared,
                    level_visited,
                    levels_stack,
                )? {
                    return Ok(false);
                }
            }
            Expr::Const {
                levels: args_id, ..
            } => {
                let args = exprs.get_levels(args_id).ok_or(SubstError::InvalidExpr)?;
                for &lvl in args {
                    if !level_params_declared(
                        levels,
                        lvl,
                        declared,
                        level_visited,
                        levels_stack,
                    )? {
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

#[derive(Clone, Debug, Default)]
pub(crate) struct Scratch {
    frames: Vec<Frame>,
    memo: Cache,
}

#[inline]
fn finish_build(
    unshared: &mut u32,
    scratch: &mut Scratch,
    cur: ExprId,
    offset: u32,
    value: ExprId,
) {
    if *unshared > 0 {
        *unshared = unshared.saturating_sub(1);
    } else if !scratch.frames.is_empty() {
        scratch.memo.insert(pair_key(cur.0, offset), value.0);
    }
}

fn transform(
    exprs: &mut ExprArena,
    expr: ExprId,
    cutoff: u32,
    under_binders: bool,
    keep: impl Fn(&ExprArena, ExprId, u32) -> bool,
    leaf: impl FnMut(&mut ExprArena, ExprId, u32, Expr) -> Result<ExprId, SubstError>,
) -> Result<ExprId, SubstError> {
    let mut scratch = core::mem::take(&mut exprs.subst);
    let result = run_transform(
        exprs,
        &mut scratch,
        expr,
        cutoff,
        under_binders,
        &keep,
        leaf,
    );
    scratch.frames.clear();
    scratch.memo.clear();
    exprs.subst = scratch;
    result
}

fn run_transform(
    exprs: &mut ExprArena,
    scratch: &mut Scratch,
    root: ExprId,
    root_offset: u32,
    under_binders: bool,
    keep: &impl Fn(&ExprArena, ExprId, u32) -> bool,
    mut leaf: impl FnMut(&mut ExprArena, ExprId, u32, Expr) -> Result<ExprId, SubstError>,
) -> Result<ExprId, SubstError> {
    let mut unshared = 64_u32;
    let mut cur = root;
    let mut offset = root_offset;
    let mut deliver: Option<ExprId> = None;
    let mut known_open = false;
    loop {
        if let Some(mut value) = deliver.take() {
            loop {
                let Some(frame) = scratch.frames.last().copied() else {
                    return Ok(value);
                };
                let kind = frame.flags & 0xf;
                let state = frame.flags.wrapping_shr(4) & 0xf;
                match kind {
                    FRAME_APP => {
                        if state == 0 {
                            let Some(top) = scratch.frames.last_mut() else {
                                return Err(SubstError::InvalidExpr);
                            };
                            top.a = value;
                            top.flags = frame_flags(FRAME_APP, 1, 0);
                            cur = top.c;
                            offset = top.offset;
                            known_open = true;
                            break;
                        }
                        let (function, arg) = if state == 2 {
                            (value, frame.c)
                        } else {
                            (frame.a, value)
                        };
                        let built = match exprs.get(frame.cur) {
                            Some(Expr::App { fn_expr, arg_expr })
                                if fn_expr == function && arg_expr == arg => frame.cur,
                            _ => exprs
                                .app(function, arg)
                                .ok_or(SubstError::ArenaExhausted)?,
                        };
                        scratch.frames.pop();
                        finish_build(&mut unshared, scratch, frame.cur, frame.offset, built);
                        value = built;
                    }
                    FRAME_LAM | FRAME_FORALL => {
                        if state == 0 {
                            let next = if under_binders {
                                frame
                                    .offset
                                    .checked_add(1)
                                    .ok_or(SubstError::BVarOverflow)?
                            } else {
                                frame.offset
                            };
                            let Some(top) = scratch.frames.last_mut() else {
                                return Err(SubstError::InvalidExpr);
                            };
                            top.a = value;
                            top.flags = frame_state(frame.flags, 1);
                            cur = top.c;
                            offset = next;
                            known_open = true;
                            break;
                        }
                        let (ty, body) = if state == 2 {
                            (value, frame.c)
                        } else {
                            (frame.a, value)
                        };
                        let built = match exprs.get(frame.cur) {
                            Some(Expr::Lam {
                                name,
                                ty: ty0,
                                body: body0,
                                binder_info: info0,
                            }) if kind == FRAME_LAM
                                && name.0 == frame.b
                                && ty0 == ty
                                && body0 == body
                                && info0 == binder_info(frame.flags) =>
                            {
                                frame.cur
                            }
                            Some(Expr::Forall {
                                name,
                                ty: ty0,
                                body: body0,
                                binder_info: info0,
                            }) if kind == FRAME_FORALL
                                && name.0 == frame.b
                                && ty0 == ty
                                && body0 == body
                                && info0 == binder_info(frame.flags) =>
                            {
                                frame.cur
                            }
                            _ => {
                                if kind == FRAME_LAM {
                                    exprs.lam(NameId(frame.b), ty, body, binder_info(frame.flags))
                                } else {
                                    exprs.forall(
                                        NameId(frame.b),
                                        ty,
                                        body,
                                        binder_info(frame.flags),
                                    )
                                }
                                .ok_or(SubstError::ArenaExhausted)?
                            }
                        };
                        scratch.frames.pop();
                        finish_build(&mut unshared, scratch, frame.cur, frame.offset, built);
                        value = built;
                    }
                    FRAME_LET => {
                        if state == 0 {
                            let Some(top) = scratch.frames.last_mut() else {
                                return Err(SubstError::InvalidExpr);
                            };
                            top.d = value.0;
                            top.flags = frame_state(frame.flags, 1);
                            cur = top.a;
                            offset = frame.offset;
                            break;
                        }
                        if state == 1 {
                            let next = if under_binders {
                                frame
                                    .offset
                                    .checked_add(1)
                                    .ok_or(SubstError::BVarOverflow)?
                            } else {
                                frame.offset
                            };
                            let Some(top) = scratch.frames.last_mut() else {
                                return Err(SubstError::InvalidExpr);
                            };
                            top.a = value;
                            top.flags = frame_state(frame.flags, 2);
                            cur = top.c;
                            offset = next;
                            break;
                        }
                        let built = match exprs.get(frame.cur) {
                            Some(Expr::Let {
                                name,
                                ty,
                                val,
                                body,
                                non_dep,
                            }) if name.0 == frame.b
                                && ty == ExprId(frame.d)
                                && val == frame.a
                                && body == value
                                && non_dep == (frame.flags & 0x100 != 0) =>
                            {
                                frame.cur
                            }
                            _ => exprs
                                .let_expr(
                                    NameId(frame.b),
                                    ExprId(frame.d),
                                    frame.a,
                                    value,
                                    frame.flags & 0x100 != 0,
                                )
                                .ok_or(SubstError::ArenaExhausted)?,
                        };
                        scratch.frames.pop();
                        finish_build(&mut unshared, scratch, frame.cur, frame.offset, built);
                        value = built;
                    }
                    FRAME_PROJ => {
                        let built = match exprs.get(frame.cur) {
                            Some(Expr::Proj {
                                type_name,
                                idx,
                                struct_expr,
                            }) if type_name.0 == frame.b
                                && idx == frame.d
                                && struct_expr == value =>
                            {
                                frame.cur
                            }
                            _ => exprs
                                .proj(NameId(frame.b), frame.d, value)
                                .ok_or(SubstError::ArenaExhausted)?,
                        };
                        scratch.frames.pop();
                        finish_build(&mut unshared, scratch, frame.cur, frame.offset, built);
                        value = built;
                    }
                    _ => {
                        let built = match exprs.get(frame.cur) {
                            Some(Expr::MData { expr }) if expr == value => frame.cur,
                            _ => exprs.mdata(value).ok_or(SubstError::ArenaExhausted)?,
                        };
                        scratch.frames.pop();
                        finish_build(&mut unshared, scratch, frame.cur, frame.offset, built);
                        value = built;
                    }
                }
            }
            continue;
        }
        if !known_open && keep(exprs, cur, offset) {
            deliver = Some(cur);
            continue;
        }
        known_open = false;
        let Some(node) = exprs.get(cur) else {
            return Err(SubstError::InvalidExpr);
        };
        let internal = matches!(
            node,
            Expr::App { .. }
                | Expr::Lam { .. }
                | Expr::Forall { .. }
                | Expr::Let { .. }
                | Expr::Proj { .. }
                | Expr::MData { .. }
        );
        if !internal {
            let value = leaf(exprs, cur, offset, node)?;
            deliver = Some(value);
            continue;
        }
        if unshared == 0
            && let Some(known) = scratch.memo.get(pair_key(cur.0, offset))
        {
            deliver = Some(ExprId(known));
            continue;
        }
        if !exprs.burn() {
            return Err(SubstError::WorkLimitExceeded);
        }
        match node {
            Expr::App { fn_expr, arg_expr } => {
                let fn_open = !keep(exprs, fn_expr, offset);
                let arg_open = !keep(exprs, arg_expr, offset);
                if !fn_open {
                    if !arg_open {
                        deliver = Some(cur);
                        continue;
                    }
                    scratch.frames.push(Frame {
                        cur,
                        offset,
                        a: fn_expr,
                        b: 0,
                        c: arg_expr,
                        d: 0,
                        flags: frame_flags(FRAME_APP, 1, 0),
                    });
                    cur = arg_expr;
                } else if !arg_open {
                    scratch.frames.push(Frame {
                        cur,
                        offset,
                        a: ExprId(0),
                        b: 0,
                        c: arg_expr,
                        d: 0,
                        flags: frame_flags(FRAME_APP, 2, 0),
                    });
                    cur = fn_expr;
                } else {
                    scratch.frames.push(Frame {
                        cur,
                        offset,
                        a: ExprId(0),
                        b: 0,
                        c: arg_expr,
                        d: 0,
                        flags: frame_flags(FRAME_APP, 0, 0),
                    });
                    cur = fn_expr;
                }
                known_open = true;
            }
            Expr::Lam {
                name,
                ty,
                body,
                binder_info,
            } => {
                let next = if under_binders {
                    offset.checked_add(1).ok_or(SubstError::BVarOverflow)?
                } else {
                    offset
                };
                let ty_open = !keep(exprs, ty, offset);
                let body_open = !keep(exprs, body, next);
                if !ty_open && !body_open {
                    deliver = Some(cur);
                    continue;
                }
                if !ty_open {
                    scratch.frames.push(Frame {
                        cur,
                        offset,
                        a: ty,
                        b: name.0,
                        c: body,
                        d: 0,
                        flags: frame_flags(FRAME_LAM, 1, binder_code(binder_info)),
                    });
                    cur = body;
                    offset = next;
                } else if !body_open {
                    scratch.frames.push(Frame {
                        cur,
                        offset,
                        a: ExprId(0),
                        b: name.0,
                        c: body,
                        d: 0,
                        flags: frame_flags(FRAME_LAM, 2, binder_code(binder_info)),
                    });
                    cur = ty;
                } else {
                    scratch.frames.push(Frame {
                        cur,
                        offset,
                        a: ExprId(0),
                        b: name.0,
                        c: body,
                        d: 0,
                        flags: frame_flags(FRAME_LAM, 0, binder_code(binder_info)),
                    });
                    cur = ty;
                }
                known_open = true;
            }
            Expr::Forall {
                name,
                ty,
                body,
                binder_info,
            } => {
                let next = if under_binders {
                    offset.checked_add(1).ok_or(SubstError::BVarOverflow)?
                } else {
                    offset
                };
                let ty_open = !keep(exprs, ty, offset);
                let body_open = !keep(exprs, body, next);
                if !ty_open && !body_open {
                    deliver = Some(cur);
                    continue;
                }
                if !ty_open {
                    scratch.frames.push(Frame {
                        cur,
                        offset,
                        a: ty,
                        b: name.0,
                        c: body,
                        d: 0,
                        flags: frame_flags(FRAME_FORALL, 1, binder_code(binder_info)),
                    });
                    cur = body;
                    offset = next;
                } else if !body_open {
                    scratch.frames.push(Frame {
                        cur,
                        offset,
                        a: ExprId(0),
                        b: name.0,
                        c: body,
                        d: 0,
                        flags: frame_flags(FRAME_FORALL, 2, binder_code(binder_info)),
                    });
                    cur = ty;
                } else {
                    scratch.frames.push(Frame {
                        cur,
                        offset,
                        a: ExprId(0),
                        b: name.0,
                        c: body,
                        d: 0,
                        flags: frame_flags(FRAME_FORALL, 0, binder_code(binder_info)),
                    });
                    cur = ty;
                }
                known_open = true;
            }
            Expr::Let {
                name,
                ty,
                val,
                body,
                non_dep,
            } => {
                scratch.frames.push(Frame {
                    cur,
                    offset,
                    a: val,
                    b: name.0,
                    c: body,
                    d: 0,
                    flags: frame_flags(FRAME_LET, 0, u32::from(non_dep)),
                });
                cur = ty;
            }
            Expr::Proj {
                type_name,
                idx,
                struct_expr,
            } => {
                scratch.frames.push(Frame {
                    cur,
                    offset,
                    a: ExprId(0),
                    b: type_name.0,
                    c: cur,
                    d: idx,
                    flags: frame_flags(FRAME_PROJ, 0, 0),
                });
                cur = struct_expr;
            }
            Expr::MData { expr: inner } => {
                scratch.frames.push(Frame {
                    cur,
                    offset,
                    a: ExprId(0),
                    b: 0,
                    c: cur,
                    d: 0,
                    flags: frame_flags(FRAME_MDATA, 0, 0),
                });
                cur = inner;
            }
            _ => {
                deliver = Some(cur);
            }
        }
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
