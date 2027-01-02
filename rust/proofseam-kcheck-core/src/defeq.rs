mod delta;
mod structural;

use core::cmp::Ordering;

use crate::env::{Declaration, ReducibilityHint};
use crate::error::KernelError;
use crate::expr::{Expr, ExprId};
use crate::infer::{Mode, TypeChecker};
use crate::subst::instantiate1;
use crate::table::pair_key;

const PEEK_PROBE: u64 = 1 << 8;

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
        let key = pair_key(t.0.min(s.0), t.0.max(s.0));
        if self.equal.get(key).is_some() {
            return Ok(true);
        }
        if self.unequal.get(key).is_some() {
            return Ok(false);
        }
        self.enter_depth()?;
        let result = self.is_def_eq_core(t, s);
        self.leave_depth();
        let equal = result?;
        if equal {
            self.equal.insert(key, 0);
        } else {
            self.unequal.insert(key, 0);
        }
        Ok(equal)
    }

    pub fn is_prop(&mut self, ty: ExprId) -> Result<bool, KernelError> {
        let level = self.sort_of(ty, Mode::Infer)?;
        Ok(self.levels.is_zero_equiv(level))
    }

    fn proof_irrelevance(&mut self, t: ExprId, s: ExprId) -> Result<Option<bool>, KernelError> {
        let ty = self.infer_only(t)?;
        if !self.is_prop(ty)? {
            return Ok(None);
        }
        let other = self.infer_only(s)?;
        self.is_def_eq(ty, other).map(Some)
    }

    fn has_unit_fields(&mut self, head: ExprId, args: &[ExprId]) -> Result<bool, KernelError> {
        let Some(Expr::Const { name, levels }) = self.exprs.get(head) else {
            return Ok(false);
        };
        let Some(Declaration::Inductive { header, ctors, .. }) = self.decl(name) else {
            return Ok(false);
        };
        if !self.is_structure_like(&header.name) {
            return Ok(false);
        }
        let [ctor] = ctors.as_slice() else {
            return Ok(false);
        };
        let Some(Declaration::Constructor {
            header,
            num_params,
            num_fields,
            ..
        }) = self.env.get(ctor)
        else {
            return Ok(false);
        };
        if *num_fields == 0 {
            return Ok(true);
        }
        if !self.env.is_v320() || u32::try_from(args.len()).ok() != Some(*num_params) {
            return Ok(false);
        }
        let levels = self
            .exprs
            .get_levels(levels)
            .ok_or(KernelError::InvalidExpr)?
            .to_vec();
        let constant = self.mk_const_expr(ctor, &levels)?;
        let mut ty = self.instantiate_params(header.ty, &header.level_params, constant)?;
        for &arg in args {
            let Some(Expr::Forall { body, .. }) = self.exprs.get(ty) else {
                return Ok(false);
            };
            ty = instantiate1(self.exprs, body, arg)?;
        }
        for _ in 0..*num_fields {
            self.tick()?;
            let whnf = self.whnf(ty)?;
            let Some(Expr::Forall {
                ty: field, body, ..
            }) = self.exprs.get(whnf)
            else {
                return Ok(false);
            };
            if !self.is_prop(field)? && !self.is_unit_like(field)? {
                return Ok(false);
            }
            let var = self.local(field)?;
            ty = instantiate1(self.exprs, body, var)?;
        }
        Ok(true)
    }

    fn probe(
        &mut self,
        budget: u64,
        f: impl FnOnce(&mut Self) -> Result<bool, KernelError>,
    ) -> Result<Option<bool>, KernelError> {
        let budget = budget.min(self.spare);
        if budget == 0 {
            return Ok(None);
        }
        let (start, outer) = (self.steps, self.max_steps);
        let limit = outer.min(start.saturating_add(budget));
        self.max_steps = limit;
        let result = f(self);
        self.max_steps = outer;
        let spent = self.steps > limit;
        self.steps = self.steps.min(limit);
        let answer = match result {
            Err(KernelError::DepthLimitExceeded) => None,
            Err(KernelError::StepLimitExceeded) if spent && !self.levels.exhausted() => None,
            other => Some(other?),
        };
        if answer != Some(true) {
            let used = self.steps.saturating_sub(start);
            self.spare = self.spare.saturating_sub(used);
        }
        Ok(answer)
    }

    fn is_certified_nat_head(&mut self, t: ExprId, s: ExprId) -> Result<bool, KernelError> {
        let (left, right) = (self.app_head(t)?, self.app_head(s)?);
        Ok(self.env.primitives.contains("Nat") && self.is_def_eq_const(left, right)?)
    }

    fn unfolds_to(&mut self, term: ExprId, constant: ExprId) -> Result<bool, KernelError> {
        if !matches!(self.exprs.get(constant), Some(Expr::Const { .. }))
            || !matches!(self.exprs.get(term), Some(Expr::App { .. }))
        {
            return Ok(false);
        }
        let answer = self.probe(PEEK_PROBE, |tc| {
            let mut term = term;
            while tc.delta(term)?.is_some() {
                term = tc.unfold_core(term)?;
                if term == constant {
                    return Ok(true);
                }
            }
            Ok(false)
        })?;
        Ok(answer == Some(true))
    }

    fn is_def_eq_same_head(
        &mut self,
        t: ExprId,
        s: ExprId,
        hint: ReducibilityHint,
    ) -> Result<bool, KernelError> {
        let constants = !matches!(self.exprs.get(t), Some(Expr::App { .. }))
            && !matches!(self.exprs.get(s), Some(Expr::App { .. }));
        if constants {
            return Ok(true);
        }
        if !matches!(hint, ReducibilityHint::Regular(_)) {
            return Ok(false);
        }
        let key = pair_key(t.0.max(s.0), t.0.min(s.0));
        if self.unequal.get(key).is_some() {
            return Ok(false);
        }
        let equal = self.with_app(t, |tc, _, lhs| {
            tc.with_app(s, |tc, _, rhs| tc.is_def_eq_args(lhs, rhs))
        })?;
        if !equal {
            self.unequal.insert(key, 0);
        }
        Ok(equal)
    }

    fn is_def_eq_projection(&mut self, t: ExprId, s: ExprId) -> Result<bool, KernelError> {
        let (left, right) = (self.app_head(t)?, self.app_head(s)?);
        let (
            Some(Expr::Proj {
                type_name,
                idx,
                struct_expr: a,
            }),
            Some(Expr::Proj {
                type_name: other_type,
                idx: other_idx,
                struct_expr: b,
            }),
        ) = (self.exprs.get(left), self.exprs.get(right))
        else {
            return Ok(false);
        };
        if type_name != other_type || idx != other_idx {
            return Ok(false);
        }
        self.with_app(t, |tc, _, lhs| {
            tc.with_app(s, |tc, _, rhs| {
                if lhs.len() != rhs.len() {
                    return Ok(false);
                }
                let (equal, a, b) = tc.align_structures(a, b)?;
                if equal {
                    return tc.is_def_eq_args(lhs, rhs);
                }
                let mut field = |value| {
                    tc.with_app(value, |tc, head, args| {
                        tc.project_field(type_name, idx, head, args)
                    })
                };
                if let (Some(a), Some(b)) = (field(a)?, field(b)?) {
                    let a = tc.rebuild_app(a, lhs)?;
                    let b = tc.rebuild_app(b, rhs)?;
                    return tc.is_def_eq(a, b);
                }
                if !tc.is_def_eq(a, b)? {
                    return Ok(false);
                }
                tc.is_def_eq_args(lhs, rhs)
            })
        })
    }

    fn is_def_eq_app(&mut self, t: ExprId, s: ExprId) -> Result<bool, KernelError> {
        if !matches!(
            (self.exprs.get(t), self.exprs.get(s)),
            (Some(Expr::App { .. }), Some(Expr::App { .. }))
        ) {
            return Ok(false);
        }
        self.with_app(t, |tc, left, lhs| {
            tc.with_app(s, |tc, right, rhs| {
                Ok(lhs.len() == rhs.len()
                    && tc.is_def_eq(left, right)?
                    && tc.is_def_eq_args(lhs, rhs)?)
            })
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
        let Some(Declaration::Constructor {
            induct,
            num_params,
            num_fields,
            ..
        }) = self.decl(name)
        else {
            return Ok(false);
        };
        let total = num_params
            .checked_add(*num_fields)
            .and_then(|n| usize::try_from(n).ok());
        let Some(missing) = total.and_then(|n| n.checked_sub(args.len())) else {
            return Ok(false);
        };
        if !self.is_structure_like(induct) || (missing > 0 && !self.env.is_v320()) {
            return Ok(false);
        }
        let ty = self.infer_only(value)?;
        let other_ty = self.infer_only(other)?;
        if !self.is_def_eq(ty, other_ty)? {
            return Ok(false);
        }
        if missing > 0 {
            return self.scoped(|tc| match tc.apply_locals(value, other, missing)? {
                Some((value, other)) => tc.structure_eta(value, other),
                None => Ok(false),
            });
        }
        if self.is_prop(ty)? {
            return Ok(false);
        }
        let name = self.names.lookup(induct).ok_or(KernelError::InvalidExpr)?;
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

    fn recursor_eta(&mut self, value: ExprId, other: ExprId) -> Result<bool, KernelError> {
        if !self.env.is_v320() {
            return Ok(false);
        }
        let mut supplied = 0_usize;
        let head = self.collect_app(value, |_| supplied = supplied.saturating_add(1))?;
        let Some(Expr::Const { name, .. }) = self.exprs.get(head) else {
            return Ok(false);
        };
        let Some(Declaration::Recursor {
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules,
            k,
            ..
        }) = self.decl(name)
        else {
            return Ok(false);
        };
        let [rule] = rules.as_slice() else {
            return Ok(false);
        };
        let expands = *k
            || matches!(self.env.get(&rule.ctor), Some(Declaration::Constructor { induct, .. })
                if self.is_structure_like(induct));
        let total = [*num_motives, *num_minors, *num_indices, 1]
            .iter()
            .try_fold(*num_params, |sum, &n| sum.checked_add(n))
            .and_then(|n| usize::try_from(n).ok());
        let missing = total.and_then(|n| n.checked_sub(supplied)).unwrap_or(0);
        if !expands || missing == 0 {
            return Ok(false);
        }
        let ty = self.infer_only(value)?;
        let other_ty = self.infer_only(other)?;
        if !self.is_def_eq(ty, other_ty)? {
            return Ok(false);
        }
        self.scoped(|tc| {
            let Some((value, other)) = tc.apply_locals(value, other, missing)? else {
                return Ok(false);
            };
            let reduced = tc.whnf_core(value, false)?;
            Ok(reduced != value && tc.is_def_eq(reduced, other)?)
        })
    }

    fn compare_eta(
        &mut self,
        domain: ExprId,
        body: ExprId,
        other: ExprId,
    ) -> Result<bool, KernelError> {
        let ty = self.infer_only(other)?;
        let ty = self.whnf(ty)?;
        let Some(Expr::Forall { ty: expected, .. }) = self.exprs.get(ty) else {
            return Ok(false);
        };
        if !self.is_def_eq(domain, expected)? {
            return Ok(false);
        }
        self.scoped(|tc| {
            let var = tc.local(domain)?;
            let body = instantiate1(tc.exprs, body, var)?;
            let applied = tc
                .exprs
                .app(other, var)
                .ok_or(KernelError::ArenaExhausted)?;
            tc.is_def_eq(body, applied)
        })
    }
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

#[cfg(test)]
mod is_prop_sort_test;
