use alloc::vec::Vec;
use core::cmp::Ordering;

use crate::check::{KernelError, TypeChecker};
use crate::env::{Declaration, ReducibilityHint};
use crate::expr::{BinderInfo, ConstArgsId, Expr, ExprId, FVarId, Literal};
use crate::level::NameId;
use crate::subst::{LocalDecl, instantiate_rev, instantiate1};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum DeltaStatus {
    None,
    LocalLet(FVarId),
    Def {
        name: NameId,
        levels: ConstArgsId,
        hint: ReducibilityHint,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum UnfoldDecision {
    Stop,
    UnfoldLeft,
    UnfoldRight,
    UnfoldBoth,
    Matched,
}

impl TypeChecker<'_> {
    pub fn is_def_eq(&mut self, lhs: ExprId, rhs: ExprId) -> Result<bool, KernelError> {
        let t = self.strip_mdata(lhs)?;
        let s = self.strip_mdata(rhs)?;
        if t == s {
            return Ok(true);
        }
        let (t, s) = if !self.checking_decl && self.depth == 0 {
            (self.standalone_literal(t)?, self.standalone_literal(s)?)
        } else {
            (t, s)
        };
        let key = normalize_pair(t, s);
        let closed = !self.exprs.has_fvar(t) && !self.exprs.has_fvar(s);
        if closed && self.eq_cache.contains(&key) {
            return Ok(true);
        }
        self.enter_depth()?;
        let res = self.is_def_eq_core(t, s);
        self.leave_depth();
        let eq = res?;
        if closed && eq {
            self.eq_cache.insert(key);
        }
        Ok(eq)
    }

    fn standalone_literal(&mut self, term: ExprId) -> Result<ExprId, KernelError> {
        let Some(Expr::App {
            fn_expr,
            arg_expr: b,
        }) = self.exprs.get(term)
        else {
            return Ok(term);
        };
        let Some(Expr::App {
            fn_expr,
            arg_expr: a,
        }) = self.exprs.get(fn_expr)
        else {
            return Ok(term);
        };
        let Some(Expr::Const { name, levels }) = self.exprs.get(fn_expr) else {
            return Ok(term);
        };
        let key = self.names.get(name).ok_or(KernelError::InvalidExpr)?;
        if self.env.contains(key)
            || self.pending.contains_key(key)
            || self.exprs.get_levels(levels) != Some(&[])
            || ![a, b]
                .iter()
                .all(|&id| matches!(self.exprs.get(id), Some(Expr::Lit(Literal::Nat(_)))))
        {
            return Ok(term);
        }
        Ok(self.eval_nat_builtin(name, &[a, b])?.unwrap_or(term))
    }

    pub fn is_prop(&mut self, ty: ExprId) -> Result<bool, KernelError> {
        let sort_ty = self.infer_type(ty)?;
        let sort_whnf = self.whnf(sort_ty)?;
        match self.exprs.get(sort_whnf).ok_or(KernelError::InvalidExpr)? {
            Expr::Sort(lvl) => Ok(self.levels.is_zero_equiv(lvl)),
            _ => Ok(false),
        }
    }

    fn is_def_eq_core(&mut self, lhs: ExprId, rhs: ExprId) -> Result<bool, KernelError> {
        self.tick()?;
        let t_n = self.whnf_core(lhs, false)?;
        let s_n = self.whnf_core(rhs, false)?;
        if t_n == s_n {
            return Ok(true);
        }
        if let Some(res) = self.quick_def_eq(t_n, s_n)? {
            return Ok(res);
        }
        if let Some(res) = self.is_def_eq_subsingleton(t_n, s_n)? {
            return Ok(res);
        }
        if let Some(res) = self.is_def_eq_lam_binding(t_n, s_n)? {
            return Ok(res);
        }
        let (t_final, s_final, lazy_match) = self.lazy_delta_reduction(t_n, s_n)?;
        if lazy_match {
            return Ok(true);
        }
        if t_final == s_final {
            return Ok(true);
        }
        if let Some(res) = self.quick_def_eq(t_final, s_final)? {
            return Ok(res);
        }
        if let Some(res) = self.is_def_eq_lam_binding(t_final, s_final)? {
            return Ok(res);
        }
        if let Some(res) = self.is_def_eq_lit_ctor(t_final, s_final)? {
            return Ok(res);
        }
        if self.is_def_eq_neutral(t_final, s_final)? {
            return Ok(true);
        }
        if self.structure_eta(t_final, s_final)? || self.structure_eta(s_final, t_final)? {
            return Ok(true);
        }
        self.is_def_eq_eta(t_final, s_final)
    }

    fn quick_def_eq(&mut self, t: ExprId, s: ExprId) -> Result<Option<bool>, KernelError> {
        let tn = self.exprs.get(t).ok_or(KernelError::InvalidExpr)?;
        let sn = self.exprs.get(s).ok_or(KernelError::InvalidExpr)?;
        match (tn, sn) {
            (Expr::Sort(l1), Expr::Sort(l2)) => Ok(Some(self.levels.is_equiv(l1, l2))),
            (Expr::Lit(a), Expr::Lit(b)) => Ok(Some(a == b)),
            (Expr::Forall { .. }, Expr::Forall { .. }) => {
                Ok(Some(self.is_def_eq_binding(t, s, true)?))
            }
            _ => Ok(None),
        }
    }

    fn is_def_eq_lam_binding(&mut self, t: ExprId, s: ExprId) -> Result<Option<bool>, KernelError> {
        let tn = self.exprs.get(t).ok_or(KernelError::InvalidExpr)?;
        let sn = self.exprs.get(s).ok_or(KernelError::InvalidExpr)?;
        if matches!((tn, sn), (Expr::Lam { .. }, Expr::Lam { .. })) {
            return Ok(Some(self.is_def_eq_binding(t, s, false)?));
        }
        Ok(None)
    }

    fn is_def_eq_binding(
        &mut self,
        t: ExprId,
        s: ExprId,
        is_forall: bool,
    ) -> Result<bool, KernelError> {
        let saved_len = self.lctx.len();
        let result = self.with_buffer(|tc, vars| tc.compare_binders(t, s, is_forall, vars));
        self.lctx.truncate(saved_len);
        result
    }

    fn compare_binders(
        &mut self,
        mut t: ExprId,
        mut s: ExprId,
        is_forall: bool,
        fvar_exprs: &mut Vec<ExprId>,
    ) -> Result<bool, KernelError> {
        loop {
            self.tick()?;
            let tn = self.exprs.get(t).ok_or(KernelError::InvalidExpr)?;
            let sn = self.exprs.get(s).ok_or(KernelError::InvalidExpr)?;
            let pair = if is_forall {
                match (tn, sn) {
                    (
                        Expr::Forall {
                            name: n1,
                            ty: ty1,
                            body: b1,
                            binder_info: bi1,
                        },
                        Expr::Forall {
                            ty: ty2, body: b2, ..
                        },
                    ) => Some((n1, ty1, b1, bi1, ty2, b2)),
                    _ => None,
                }
            } else {
                match (tn, sn) {
                    (
                        Expr::Lam {
                            name: n1,
                            ty: ty1,
                            body: b1,
                            binder_info: bi1,
                        },
                        Expr::Lam {
                            ty: ty2, body: b2, ..
                        },
                    ) => Some((n1, ty1, b1, bi1, ty2, b2)),
                    _ => None,
                }
            };
            let Some((name, ty1, b1, bi1, ty2, b2)) = pair else {
                let t_body = instantiate_rev(self.exprs, t, fvar_exprs)?;
                let s_body = instantiate_rev(self.exprs, s, fvar_exprs)?;
                break self.is_def_eq(t_body, s_body);
            };
            let ty1_inst = instantiate_rev(self.exprs, ty1, fvar_exprs)?;
            let ty2_inst = instantiate_rev(self.exprs, ty2, fvar_exprs)?;
            if !self.is_def_eq(ty1_inst, ty2_inst)? {
                break Ok(false);
            }
            let fvar = self
                .lctx
                .push_cdecl(name, ty1_inst, bi1)
                .ok_or(KernelError::ArenaExhausted)?;
            let fvar_expr = self.exprs.fvar(fvar).ok_or(KernelError::ArenaExhausted)?;
            fvar_exprs.push(fvar_expr);
            t = self.strip_mdata(b1)?;
            s = self.strip_mdata(b2)?;
        }
    }

    fn is_def_eq_subsingleton(
        &mut self,
        t: ExprId,
        s: ExprId,
    ) -> Result<Option<bool>, KernelError> {
        let tn = self.exprs.get(t).ok_or(KernelError::InvalidExpr)?;
        let sn = self.exprs.get(s).ok_or(KernelError::InvalidExpr)?;
        if matches!(tn, Expr::Sort(_) | Expr::Forall { .. })
            || matches!(sn, Expr::Sort(_) | Expr::Forall { .. })
        {
            return Ok(None);
        }
        let t_ty = self.infer_type(t)?;
        if !self.is_prop(t_ty)? {
            let ty = self.whnf(t_ty)?;
            let head = self.app_head(ty)?;
            let Some(Expr::Const { name, .. }) = self.exprs.get(head) else {
                return Ok(None);
            };
            let key = self.names.get(name).ok_or(KernelError::InvalidExpr)?;
            let Some(Declaration::Inductive {
                is_rec: false,
                num_indices: 0,
                ctors,
                ..
            }) = self.env.get(key)
            else {
                return Ok(None);
            };
            if !matches!(ctors.as_slice(),[ctor] if matches!(self.env.get(ctor),Some(Declaration::Constructor {num_fields:0,..})))
            {
                return Ok(None);
            }
        }
        let s_ty = self.infer_type(s)?;
        Ok(Some(self.is_def_eq(t_ty, s_ty)?))
    }

    fn delta_status(&self, expr: ExprId) -> Result<DeltaStatus, KernelError> {
        let head = self.app_head(expr)?;
        match self.exprs.get(head).ok_or(KernelError::InvalidExpr)? {
            Expr::FVar(fvar) => {
                if matches!(self.lctx.get(fvar), Some(LocalDecl::LDecl { .. })) {
                    Ok(DeltaStatus::LocalLet(fvar))
                } else {
                    Ok(DeltaStatus::None)
                }
            }
            Expr::Const { name, levels } => {
                let Some(name_str) = self.names.get(name) else {
                    return Ok(DeltaStatus::None);
                };
                if let Some(Declaration::Definition { hints, .. }) = self.env.get(name_str) {
                    Ok(DeltaStatus::Def {
                        name,
                        levels,
                        hint: *hints,
                    })
                } else {
                    Ok(DeltaStatus::None)
                }
            }
            _ => Ok(DeltaStatus::None),
        }
    }

    fn lazy_delta_reduction(
        &mut self,
        mut t: ExprId,
        mut s: ExprId,
    ) -> Result<(ExprId, ExprId, bool), KernelError> {
        loop {
            self.tick()?;
            let dt = self.delta_status(t)?;
            let ds = self.delta_status(s)?;
            let decision = self.decide_delta(t, s, dt, ds)?;
            match decision {
                UnfoldDecision::Matched => return Ok((t, s, true)),
                UnfoldDecision::Stop => return Ok((t, s, false)),
                UnfoldDecision::UnfoldLeft => {
                    let Some(next_t) = self.unfold_definition(t)? else {
                        return Ok((t, s, false));
                    };
                    t = self.whnf_core(next_t, false)?;
                }
                UnfoldDecision::UnfoldRight => {
                    let Some(next_s) = self.unfold_definition(s)? else {
                        return Ok((t, s, false));
                    };
                    s = self.whnf_core(next_s, false)?;
                }
                UnfoldDecision::UnfoldBoth => {
                    let next_t = self.unfold_definition(t)?;
                    let next_s = self.unfold_definition(s)?;
                    if let Some(nt) = next_t {
                        t = self.whnf_core(nt, false)?;
                    }
                    if let Some(ns) = next_s {
                        s = self.whnf_core(ns, false)?;
                    }
                    if next_t.is_none() && next_s.is_none() {
                        return Ok((t, s, false));
                    }
                }
            }
            if t == s {
                return Ok((t, s, true));
            }
        }
    }

    fn decide_delta(
        &mut self,
        t: ExprId,
        s: ExprId,
        dt: DeltaStatus,
        ds: DeltaStatus,
    ) -> Result<UnfoldDecision, KernelError> {
        match (dt, ds) {
            (DeltaStatus::None, DeltaStatus::None) => Ok(UnfoldDecision::Stop),
            (DeltaStatus::LocalLet(_) | DeltaStatus::Def { .. }, DeltaStatus::None) => {
                Ok(UnfoldDecision::UnfoldLeft)
            }
            (DeltaStatus::None, DeltaStatus::LocalLet(_) | DeltaStatus::Def { .. }) => {
                Ok(UnfoldDecision::UnfoldRight)
            }
            (DeltaStatus::LocalLet(f1), DeltaStatus::LocalLet(f2)) => {
                if f1 == f2 && self.try_def_eq_same_head_args(t, s)? {
                    return Ok(UnfoldDecision::Matched);
                }
                Ok(UnfoldDecision::UnfoldBoth)
            }
            (DeltaStatus::LocalLet(_), DeltaStatus::Def { .. }) => Ok(UnfoldDecision::UnfoldLeft),
            (DeltaStatus::Def { .. }, DeltaStatus::LocalLet(_)) => Ok(UnfoldDecision::UnfoldRight),
            (
                DeltaStatus::Def {
                    name: n1,
                    levels: l1,
                    hint: h1,
                },
                DeltaStatus::Def {
                    name: n2,
                    levels: l2,
                    hint: h2,
                },
            ) => {
                if n1 == n2
                    && self.is_def_eq_levels(l1, l2)?
                    && self.try_def_eq_same_head_args(t, s)?
                {
                    return Ok(UnfoldDecision::Matched);
                }
                match compare_hints(h1, h2) {
                    Ordering::Greater => Ok(UnfoldDecision::UnfoldLeft),
                    Ordering::Less => Ok(UnfoldDecision::UnfoldRight),
                    Ordering::Equal => Ok(UnfoldDecision::UnfoldBoth),
                }
            }
        }
    }

    fn try_def_eq_same_head_args(&mut self, t: ExprId, s: ExprId) -> Result<bool, KernelError> {
        self.with_app(t, |tc, _, lhs| {
            tc.with_app(s, |tc, _, rhs| tc.is_def_eq_args(lhs, rhs))
        })
    }

    fn is_def_eq_args(&mut self, lhs: &[ExprId], rhs: &[ExprId]) -> Result<bool, KernelError> {
        if lhs.len() != rhs.len() {
            return Ok(false);
        }
        for (&a, &b) in lhs.iter().zip(rhs.iter()) {
            if !self.is_def_eq(a, b)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(crate) fn is_def_eq_levels(
        &mut self,
        lhs: ConstArgsId,
        rhs: ConstArgsId,
    ) -> Result<bool, KernelError> {
        if lhs == rhs {
            return Ok(true);
        }
        let l1 = self.exprs.get_levels(lhs).ok_or(KernelError::InvalidExpr)?;
        let l2 = self.exprs.get_levels(rhs).ok_or(KernelError::InvalidExpr)?;
        if l1.len() != l2.len() {
            return Ok(false);
        }
        for (&a, &b) in l1.iter().zip(l2) {
            if !self.levels.is_equiv(a, b) {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn is_def_eq_lit_ctor(&mut self, t: ExprId, s: ExprId) -> Result<Option<bool>, KernelError> {
        let tn = self.exprs.get(t).ok_or(KernelError::InvalidExpr)?;
        let sn = self.exprs.get(s).ok_or(KernelError::InvalidExpr)?;
        match (tn, sn) {
            (Expr::Lit(Literal::Nat(lit_id)), _) => self.def_eq_nat_lit_with_expr(lit_id, s),
            (_, Expr::Lit(Literal::Nat(lit_id))) => self.def_eq_nat_lit_with_expr(lit_id, t),
            (Expr::Lit(Literal::Str(lit_id)), _) => {
                let expanded = self.expand_str_lit(lit_id)?;
                Ok(Some(self.is_def_eq(expanded, s)?))
            }
            (_, Expr::Lit(Literal::Str(lit_id))) => {
                let expanded = self.expand_str_lit(lit_id)?;
                Ok(Some(self.is_def_eq(t, expanded)?))
            }
            _ => Ok(None),
        }
    }

    fn def_eq_nat_lit_with_expr(
        &mut self,
        lit_id: crate::expr::LitId,
        other: ExprId,
    ) -> Result<Option<bool>, KernelError> {
        if !self.env.primitives.contains("Nat") {
            return Ok(None);
        }
        let nat = self
            .exprs
            .get_nat_lit(lit_id)
            .ok_or(KernelError::InvalidExpr)?;
        match self.exprs.get(other).ok_or(KernelError::InvalidExpr)? {
            Expr::Const { name, .. } if self.names.get(name) == Some("Nat.zero") => {
                Ok(Some(nat.is_zero()))
            }
            Expr::App { fn_expr, arg_expr } => {
                let fn_clean = self.strip_mdata(fn_expr)?;
                if let Expr::Const { name, .. } =
                    self.exprs.get(fn_clean).ok_or(KernelError::InvalidExpr)?
                    && self.names.get(name) == Some("Nat.succ")
                {
                    let Some(pred) = nat.pred() else {
                        return Ok(Some(false));
                    };
                    let pred_lit = self
                        .exprs
                        .nat_lit(pred)
                        .ok_or(KernelError::ArenaExhausted)?;
                    return Ok(Some(self.is_def_eq(pred_lit, arg_expr)?));
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    fn is_def_eq_neutral(&mut self, t: ExprId, s: ExprId) -> Result<bool, KernelError> {
        let tn = self.exprs.get(t).ok_or(KernelError::InvalidExpr)?;
        let sn = self.exprs.get(s).ok_or(KernelError::InvalidExpr)?;
        match (tn, sn) {
            (
                Expr::Const {
                    name: n1,
                    levels: l1,
                },
                Expr::Const {
                    name: n2,
                    levels: l2,
                },
            ) => Ok(n1 == n2 && self.is_def_eq_levels(l1, l2)?),
            (Expr::FVar(a), Expr::FVar(b)) => Ok(a == b),
            (Expr::BVar(a), Expr::BVar(b)) => Ok(a == b),
            (
                Expr::Proj {
                    type_name: t1,
                    idx: i1,
                    struct_expr: s1,
                },
                Expr::Proj {
                    type_name: t2,
                    idx: i2,
                    struct_expr: s2,
                },
            ) => Ok(t1 == t2 && i1 == i2 && self.is_def_eq(s1, s2)?),
            (Expr::App { .. }, Expr::App { .. }) => self.with_app(t, |tc, h1, lhs| {
                tc.with_app(s, |tc, h2, rhs| {
                    if lhs.len() != rhs.len() || !tc.is_def_eq(h1, h2)? {
                        return Ok(false);
                    }
                    tc.is_def_eq_args(lhs, rhs)
                })
            }),
            _ => Ok(false),
        }
    }

    fn structure_eta(&mut self, value: ExprId, other: ExprId) -> Result<bool, KernelError> {
        self.with_app(value, |tc, head, args| {
            tc.compare_structure(value, other, head, args)
        })
    }

    fn compare_structure(
        &mut self,
        value: ExprId,
        other: ExprId,
        head: ExprId,
        args: &[ExprId],
    ) -> Result<bool, KernelError> {
        let Some(Expr::Const { name, .. }) = self.exprs.get(head) else {
            return Ok(false);
        };
        let key = self.names.get(name).ok_or(KernelError::InvalidExpr)?;
        let Some(Declaration::Constructor {
            induct,
            num_params,
            num_fields,
            ..
        }) = self.env.get(key)
        else {
            return Ok(false);
        };
        let Some(Declaration::Inductive {
            num_indices: 0,
            is_rec: false,
            ctors,
            ..
        }) = self.env.get(induct)
        else {
            return Ok(false);
        };
        if ctors.len() != 1
            || ctors.first().map(alloc::string::String::as_str) != Some(key)
            || u32::try_from(args.len()).ok() != num_params.checked_add(*num_fields)
        {
            return Ok(false);
        }
        let name = self.names.lookup(induct).ok_or(KernelError::InvalidExpr)?;
        let ty = self.infer_type(value)?;
        let other_ty = self.infer_type(other)?;
        if !self.is_def_eq(ty, other_ty)? || self.is_prop(ty)? {
            return Ok(false);
        }
        let offset = usize::try_from(*num_params).map_err(|_| KernelError::InvalidExpr)?;
        for (idx, &field) in (0..*num_fields).zip(args.iter().skip(offset)) {
            let proj = self
                .exprs
                .proj(name, idx, other)
                .ok_or(KernelError::ArenaExhausted)?;
            if !self.is_def_eq(field, proj)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn is_def_eq_eta(&mut self, t: ExprId, s: ExprId) -> Result<bool, KernelError> {
        let tn = self.exprs.get(t).ok_or(KernelError::InvalidExpr)?;
        let sn = self.exprs.get(s).ok_or(KernelError::InvalidExpr)?;
        match (tn, sn) {
            (
                Expr::Lam {
                    name,
                    ty,
                    body,
                    binder_info,
                },
                _,
            ) if !matches!(sn, Expr::Lam { .. }) => {
                self.check_eta_pair(name, ty, body, binder_info, s)
            }
            (
                _,
                Expr::Lam {
                    name,
                    ty,
                    body,
                    binder_info,
                },
            ) if !matches!(tn, Expr::Lam { .. }) => {
                self.check_eta_pair(name, ty, body, binder_info, t)
            }
            _ => Ok(false),
        }
    }

    fn check_eta_pair(
        &mut self,
        name: NameId,
        lam_ty: ExprId,
        lam_body: ExprId,
        binder_info: BinderInfo,
        other: ExprId,
    ) -> Result<bool, KernelError> {
        let other_ty = self.infer_type(other)?;
        let other_ty_whnf = self.whnf(other_ty)?;
        let Expr::Forall { ty: dom_ty, .. } = self
            .exprs
            .get(other_ty_whnf)
            .ok_or(KernelError::InvalidExpr)?
        else {
            return Ok(false);
        };
        if !self.is_def_eq(lam_ty, dom_ty)? {
            return Ok(false);
        }
        let saved_len = self.lctx.len();
        let fvar = self
            .lctx
            .push_cdecl(name, lam_ty, binder_info)
            .ok_or(KernelError::ArenaExhausted)?;
        let fvar_expr = self.exprs.fvar(fvar).ok_or(KernelError::ArenaExhausted)?;
        let body_inst = instantiate1(self.exprs, lam_body, fvar_expr)?;
        let applied = self
            .exprs
            .app(other, fvar_expr)
            .ok_or(KernelError::ArenaExhausted)?;
        let res = self.is_def_eq(body_inst, applied);
        self.lctx.truncate(saved_len);
        res
    }
}

const fn normalize_pair(a: ExprId, b: ExprId) -> (ExprId, ExprId) {
    if a.0 <= b.0 { (a, b) } else { (b, a) }
}

const fn hint_rank(hint: ReducibilityHint) -> (u8, u32) {
    match hint {
        ReducibilityHint::Abbrev => (2, 0),
        ReducibilityHint::Regular(height) => (1, height),
        ReducibilityHint::Opaque => (0, 0),
    }
}

fn compare_hints(lhs: ReducibilityHint, rhs: ReducibilityHint) -> Ordering {
    hint_rank(lhs).cmp(&hint_rank(rhs))
}
