use core::cmp::Ordering;

use super::compare_hints;
use crate::env::{Declaration, ReducibilityHint};
use crate::error::KernelError;
use crate::expr::{ConstArgsId, Expr, ExprId, Literal};
use crate::infer::TypeChecker;
use crate::level::NameId;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Delta {
    name: NameId,
    levels: ConstArgsId,
    hint: ReducibilityHint,
}

const ARGS_PROBE: u64 = 1 << 11;
const WALK_PROBE: u64 = 1 << 19;
const NAT_PROBE: u64 = 1 << 14;

enum Step {
    Decided(bool),
    Stuck,
    Next(ExprId, ExprId),
}

pub(super) enum Lazy {
    Decided(bool),
    Stuck(ExprId, ExprId),
}

impl TypeChecker<'_> {
    pub(super) fn standalone_literal(&mut self, term: ExprId) -> Result<ExprId, KernelError> {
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

    pub(super) fn delta(&mut self, expr: ExprId) -> Result<Option<Delta>, KernelError> {
        let head = self.app_head(expr)?;
        let Some(Expr::Const { name, levels }) = self.exprs.get(head) else {
            return Ok(None);
        };
        let hint = match self.decl(name) {
            Some(Declaration::Definition { hints, .. }) => *hints,
            Some(Declaration::Theorem { .. }) => ReducibilityHint::Opaque,
            _ => return Ok(None),
        };
        Ok(Some(Delta { name, levels, hint }))
    }

    pub(super) fn unfold_core(&mut self, expr: ExprId) -> Result<ExprId, KernelError> {
        let unfolded = self
            .unfold_definition(expr)?
            .ok_or(KernelError::InvalidExpr)?;
        self.whnf_core(unfolded, true)
    }

    fn unfold_projection(&mut self, expr: ExprId) -> Result<Option<ExprId>, KernelError> {
        let head = self.app_head(expr)?;
        if !matches!(self.exprs.get(head), Some(Expr::Proj { .. })) {
            return Ok(None);
        }
        let reduced = self.whnf_core(expr, false)?;
        Ok((reduced != expr).then_some(reduced))
    }

    pub(super) fn lazy_delta_reduction(
        &mut self,
        mut t: ExprId,
        mut s: ExprId,
        evaluate: bool,
    ) -> Result<Lazy, KernelError> {
        loop {
            self.tick()?;
            if let Some(result) = self.is_def_eq_offset(t, s)? {
                return Ok(Lazy::Decided(result));
            }
            if evaluate && !self.exprs.has_fvar(t) && !self.exprs.has_fvar(s) {
                if self.is_def_eq_unevaluated(t, s)? {
                    return Ok(Lazy::Decided(true));
                }
                if let Some(value) = self.reduce_nat(t)? {
                    return self.is_def_eq(value, s).map(Lazy::Decided);
                }
                if let Some(value) = self.reduce_nat(s)? {
                    return self.is_def_eq(t, value).map(Lazy::Decided);
                }
            }
            if self.string_literal_eq(t, s)? || self.string_literal_eq(s, t)? {
                return Ok(Lazy::Decided(true));
            }
            if !evaluate {
                let (left, right) = self.align_nat(t, s)?;
                if left == right {
                    return Ok(Lazy::Decided(true));
                }
                if (left, right) != (t, s) {
                    (t, s) = (left, right);
                    continue;
                }
            }
            match self.delta_step(t, s)? {
                Step::Decided(result) => return Ok(Lazy::Decided(result)),
                Step::Stuck => return Ok(Lazy::Stuck(t, s)),
                Step::Next(left, right) => (t, s) = (left, right),
            }
        }
    }

    fn align_nat(&mut self, t: ExprId, s: ExprId) -> Result<(ExprId, ExprId), KernelError> {
        match (self.nat_builtin(t)?, self.nat_builtin(s)?) {
            (Some(_), None) if self.delta(s)?.is_some() => Ok((t, self.unfold_core(s)?)),
            (None, Some(_)) if self.delta(t)?.is_some() => Ok((self.unfold_core(t)?, s)),
            (Some(left), Some(right)) if left == right && self.is_certified_nat_head(t, s)? => {
                let half = self.max_steps.saturating_sub(self.steps).wrapping_shr(1);
                let hint = ReducibilityHint::Regular(0);
                let equal = self.probe(half, |tc| tc.is_def_eq_same_head(t, s, hint))?;
                Ok((t, if equal == Some(true) { t } else { s }))
            }
            _ => Ok((t, s)),
        }
    }

    fn is_def_eq_unevaluated(&mut self, t: ExprId, s: ExprId) -> Result<bool, KernelError> {
        if matches!(self.exprs.get(t), Some(Expr::Lit(_)))
            || matches!(self.exprs.get(s), Some(Expr::Lit(_)))
            || (self.nat_builtin(t)?.is_none() && self.nat_builtin(s)?.is_none())
        {
            return Ok(false);
        }
        let answer = self.probe(NAT_PROBE, |tc| tc.compare_lazily(t, s, false))?;
        Ok(answer == Some(true))
    }

    fn delta_step(&mut self, mut t: ExprId, mut s: ExprId) -> Result<Step, KernelError> {
        match (self.delta(t)?, self.delta(s)?) {
            (None, None) => return Ok(Step::Stuck),
            (Some(_), None) => {
                if let Some(next) = self.unfold_projection(s)? {
                    s = next;
                } else {
                    t = self.unfold_core(t)?;
                }
            }
            (None, Some(_)) => {
                if let Some(next) = self.unfold_projection(t)? {
                    t = next;
                } else {
                    s = self.unfold_core(s)?;
                }
            }
            (Some(left), Some(right)) => match compare_hints(left.hint, right.hint) {
                Ordering::Greater => {
                    if self.unfolds_to(s, t)? {
                        return Ok(Step::Decided(true));
                    }
                    t = self.unfold_core(t)?;
                }
                Ordering::Less => {
                    if self.unfolds_to(t, s)? {
                        return Ok(Step::Decided(true));
                    }
                    s = self.unfold_core(s)?;
                }
                Ordering::Equal => {
                    if left.name == right.name
                        && self.is_def_eq_levels(left.levels, right.levels)?
                        && self.is_def_eq_shared_head(t, s, left.hint)?
                    {
                        return Ok(Step::Decided(true));
                    }
                    t = self.unfold_core(t)?;
                    s = self.unfold_core(s)?;
                }
            },
        }
        let decided = self.quick_def_eq(t, s)?;
        Ok(decided.map_or(Step::Next(t, s), Step::Decided))
    }

    fn is_def_eq_shared_head(
        &mut self,
        t: ExprId,
        s: ExprId,
        hint: ReducibilityHint,
    ) -> Result<bool, KernelError> {
        if let Some(answer) = self.probe(ARGS_PROBE, |tc| tc.is_def_eq_same_head(t, s, hint))? {
            return Ok(answer);
        }
        let unfolded = self.probe(WALK_PROBE, |tc| {
            let left = tc.unfold_core(t)?;
            let right = tc.unfold_core(s)?;
            tc.is_def_eq(left, right)
        })?;
        Ok(unfolded == Some(true) || self.is_def_eq_same_head(t, s, hint)?)
    }

    fn is_def_eq_offset(&mut self, t: ExprId, s: ExprId) -> Result<Option<bool>, KernelError> {
        if !self.env.primitives.contains("Nat") {
            return Ok(None);
        }
        if self.is_nat_zero(t) && self.is_nat_zero(s) {
            return Ok(Some(true));
        }
        let (mut t, mut s) = (t, s);
        let mut stripped = false;
        while !matches!(
            (self.exprs.get(t), self.exprs.get(s)),
            (Some(Expr::Lit(_)), Some(Expr::Lit(_)))
        ) && let Some(left) = self.nat_predecessor(t)?
            && let Some(right) = self.nat_predecessor(s)?
        {
            self.tick()?;
            t = self.strip_mdata(left)?;
            s = self.strip_mdata(right)?;
            stripped = true;
            if t == s {
                return Ok(Some(true));
            }
        }
        if stripped {
            return self.is_def_eq(t, s).map(Some);
        }
        Ok(None)
    }

    fn string_literal_eq(&mut self, literal: ExprId, other: ExprId) -> Result<bool, KernelError> {
        let Some(Expr::Lit(Literal::Str(lit))) = self.exprs.get(literal) else {
            return Ok(false);
        };
        let head = self.app_head(other)?;
        if !matches!(self.exprs.get(head), Some(Expr::Const { name, .. }) if self.is_name(name, "String.ofList"))
        {
            return Ok(false);
        }
        let expanded = self.expand_str_lit(lit)?;
        self.with_app(expanded, |tc, _, lhs| {
            tc.with_app(other, |tc, _, rhs| tc.is_def_eq_args(lhs, rhs))
        })
    }

    pub(super) fn align_structures(
        &mut self,
        a: ExprId,
        b: ExprId,
    ) -> Result<(bool, ExprId, ExprId), KernelError> {
        if a == b {
            return Ok((true, a, b));
        }
        let mut a = self.whnf_core(a, true)?;
        let mut b = self.whnf_core(b, true)?;
        while a != b {
            self.tick()?;
            match self.delta_step(a, b)? {
                Step::Next(left, right) => (a, b) = (left, right),
                Step::Decided(true) => return Ok((true, a, b)),
                Step::Decided(false) | Step::Stuck => return Ok((false, a, b)),
            }
        }
        Ok((true, a, b))
    }
}
