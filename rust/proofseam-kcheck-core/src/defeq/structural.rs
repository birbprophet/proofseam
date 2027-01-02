use alloc::vec::Vec;

use super::delta::Lazy;
use crate::error::KernelError;
use crate::expr::{BinderInfo, Expr, ExprId};
use crate::infer::TypeChecker;
use crate::subst::{instantiate_rev, instantiate1};

impl TypeChecker<'_> {
    pub(super) fn is_def_eq_core(&mut self, t: ExprId, s: ExprId) -> Result<bool, KernelError> {
        self.tick()?;
        if let Some(result) = self.quick_def_eq(t, s)? {
            return Ok(result);
        }
        if self.is_true_const(s) && !self.exprs.has_fvar(t) && self.whnf(t)? == s
            || self.is_true_const(t) && !self.exprs.has_fvar(s) && self.whnf(s)? == t
        {
            return Ok(true);
        }
        let t_core = self.whnf_core(t, true)?;
        let s_core = self.whnf_core(s, true)?;
        if (t_core != t || s_core != s)
            && let Some(result) = self.quick_def_eq(t_core, s_core)?
        {
            return Ok(result);
        }
        if let Some(result) = self.proof_irrelevance(t_core, s_core)? {
            return Ok(result);
        }
        self.compare_lazily(t_core, s_core, true)
    }

    pub(super) fn compare_lazily(
        &mut self,
        t: ExprId,
        s: ExprId,
        evaluate: bool,
    ) -> Result<bool, KernelError> {
        let (t, s) = match self.lazy_delta_reduction(t, s, evaluate)? {
            Lazy::Decided(result) => return Ok(result),
            Lazy::Stuck(t, s) => (t, s),
        };
        if self.is_def_eq_const(t, s)? || self.is_def_eq_projection(t, s)? {
            return Ok(true);
        }
        let t_full = self.whnf_core(t, false)?;
        let s_full = self.whnf_core(s, false)?;
        if t_full != t || s_full != s {
            return self.is_def_eq(t_full, s_full);
        }
        Ok(self.is_def_eq_app(t, s)?
            || self.is_def_eq_eta(t, s)?
            || self.recursor_eta(t, s)?
            || self.recursor_eta(s, t)?
            || self.structure_eta(t, s)?
            || self.structure_eta(s, t)?
            || self.is_def_eq_unit(t, s)?)
    }

    pub(super) fn quick_def_eq(
        &mut self,
        t: ExprId,
        s: ExprId,
    ) -> Result<Option<bool>, KernelError> {
        if t == s {
            return Ok(Some(true));
        }
        let left = self.exprs.get(t).ok_or(KernelError::InvalidExpr)?;
        let right = self.exprs.get(s).ok_or(KernelError::InvalidExpr)?;
        match (left, right) {
            (Expr::Sort(a), Expr::Sort(b)) => Ok(Some(self.levels.is_equiv(a, b))),
            (Expr::Lit(a), Expr::Lit(b)) => Ok(Some(a == b)),
            (Expr::Forall { .. }, Expr::Forall { .. }) | (Expr::Lam { .. }, Expr::Lam { .. }) => {
                self.scoped(|tc| tc.with_buffer(|tc, vars| tc.compare_binders(t, s, vars)))
                    .map(Some)
            }
            _ => Ok(None),
        }
    }

    fn compare_binders(
        &mut self,
        mut t: ExprId,
        mut s: ExprId,
        vars: &mut Vec<ExprId>,
    ) -> Result<bool, KernelError> {
        loop {
            self.tick()?;
            let left = self.exprs.get(t).ok_or(KernelError::InvalidExpr)?;
            let right = self.exprs.get(s).ok_or(KernelError::InvalidExpr)?;
            let ((name, ty, body), (other_ty, other_body)) = match (left, right) {
                (
                    Expr::Forall { name, ty, body, .. },
                    Expr::Forall {
                        ty: other_ty,
                        body: other_body,
                        ..
                    },
                )
                | (
                    Expr::Lam { name, ty, body, .. },
                    Expr::Lam {
                        ty: other_ty,
                        body: other_body,
                        ..
                    },
                ) => ((name, ty, body), (other_ty, other_body)),
                _ => {
                    let t = instantiate_rev(self.exprs, t, vars)?;
                    let s = instantiate_rev(self.exprs, s, vars)?;
                    return self.is_def_eq(t, s);
                }
            };
            let domain = instantiate_rev(self.exprs, ty, vars)?;
            if ty != other_ty {
                let other = instantiate_rev(self.exprs, other_ty, vars)?;
                if !self.is_def_eq(domain, other)? {
                    return Ok(false);
                }
            }
            let fvar = self
                .lctx
                .push_cdecl(name, domain, BinderInfo::Default)
                .ok_or(KernelError::ArenaExhausted)?;
            vars.push(self.exprs.fvar(fvar).ok_or(KernelError::ArenaExhausted)?);
            t = self.strip_mdata(body)?;
            s = self.strip_mdata(other_body)?;
            if t == s {
                return Ok(true);
            }
        }
    }

    fn is_def_eq_unit(&mut self, t: ExprId, s: ExprId) -> Result<bool, KernelError> {
        let ty = self.infer_only(t)?;
        let ty = self.whnf(ty)?;
        if !self.is_unit_like(ty)? {
            return Ok(false);
        }
        let other = self.infer_only(s)?;
        self.is_def_eq(ty, other)
    }

    pub(super) fn is_unit_like(&mut self, ty: ExprId) -> Result<bool, KernelError> {
        let key = u64::from(ty.0);
        if let Some(known) = self.unit_like.get(key) {
            return Ok(known != 0);
        }
        self.enter_depth()?;
        let result = self.scoped(|tc| tc.has_one_value(ty));
        self.leave_depth();
        let unit = result?;
        self.unit_like.insert(key, u32::from(unit));
        Ok(unit)
    }

    fn has_one_value(&mut self, ty: ExprId) -> Result<bool, KernelError> {
        let mut ty = self.whnf(ty)?;
        while self.env.is_v320()
            && let Some(Expr::Forall {
                ty: domain, body, ..
            }) = self.exprs.get(ty)
        {
            self.tick()?;
            let var = self.local(domain)?;
            let body = instantiate1(self.exprs, body, var)?;
            ty = self.whnf(body)?;
        }
        self.with_app(ty, Self::has_unit_fields)
    }

    pub(super) fn is_def_eq_args(
        &mut self,
        lhs: &[ExprId],
        rhs: &[ExprId],
    ) -> Result<bool, KernelError> {
        if lhs.len() != rhs.len() {
            return Ok(false);
        }
        for (&a, &b) in lhs.iter().zip(rhs) {
            if !self.is_def_eq(a, b)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn structure_eta(
        &mut self,
        value: ExprId,
        other: ExprId,
    ) -> Result<bool, KernelError> {
        self.with_app(value, |tc, head, args| {
            tc.compare_structure(value, other, head, args)
        })
    }

    pub(super) fn apply_locals(
        &mut self,
        mut value: ExprId,
        mut other: ExprId,
        count: usize,
    ) -> Result<Option<(ExprId, ExprId)>, KernelError> {
        let mut ty = self.infer_only(value)?;
        for _ in 0..count {
            self.tick()?;
            let pi = self.whnf(ty)?;
            let Some(Expr::Forall {
                ty: domain, body, ..
            }) = self.exprs.get(pi)
            else {
                return Ok(None);
            };
            let var = self.local(domain)?;
            ty = instantiate1(self.exprs, body, var)?;
            value = self.rebuild_app(value, &[var])?;
            other = self.rebuild_app(other, &[var])?;
        }
        Ok(Some((value, other)))
    }

    fn is_def_eq_eta(&mut self, t: ExprId, s: ExprId) -> Result<bool, KernelError> {
        let left = self.exprs.get(t).ok_or(KernelError::InvalidExpr)?;
        let right = self.exprs.get(s).ok_or(KernelError::InvalidExpr)?;
        match (left, right) {
            (Expr::Lam { .. }, Expr::Lam { .. }) => Ok(false),
            (Expr::Lam { ty, body, .. }, _) => self.compare_eta(ty, body, s),
            (_, Expr::Lam { ty, body, .. }) => self.compare_eta(ty, body, t),
            _ => Ok(false),
        }
    }
}
