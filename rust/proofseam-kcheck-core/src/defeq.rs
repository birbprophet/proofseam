use alloc::vec::Vec;
use core::cmp::Ordering;

use crate::check::{KernelError, TypeChecker};
use crate::env::{Declaration, ReducibilityHint};
use crate::expr::{BinderInfo, ConstArgsId, Expr, ExprId, Literal};
use crate::level::NameId;
use crate::subst::{instantiate_rev, instantiate1};
use crate::table::pair_key;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Delta {
    name: NameId,
    levels: ConstArgsId,
    hint: ReducibilityHint,
}

const ARGS_PROBE: u64 = 1 << 11;
const WALK_PROBE: u64 = 1 << 19;
const PEEK_PROBE: u64 = 1 << 8;
const NAT_PROBE: u64 = 1 << 14;

enum Step {
    Decided(bool),
    Stuck,
    Next(ExprId, ExprId),
}

enum Lazy {
    Decided(bool),
    Stuck(ExprId, ExprId),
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
        let sort = self.infer_only(ty)?;
        let sort = self.whnf(sort)?;
        match self.exprs.get(sort).ok_or(KernelError::InvalidExpr)? {
            Expr::Sort(level) => Ok(self.levels.is_zero_equiv(level)),
            _ => Ok(false),
        }
    }

    fn is_def_eq_core(&mut self, t: ExprId, s: ExprId) -> Result<bool, KernelError> {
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

    fn compare_lazily(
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

    fn is_true_const(&self, expr: ExprId) -> bool {
        matches!(self.exprs.get(expr), Some(Expr::Const { name, .. }) if self.is_name(name, "Bool.true"))
    }

    fn quick_def_eq(&mut self, t: ExprId, s: ExprId) -> Result<Option<bool>, KernelError> {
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

    fn proof_irrelevance(&mut self, t: ExprId, s: ExprId) -> Result<Option<bool>, KernelError> {
        let ty = self.infer_only(t)?;
        if !self.is_prop(ty)? {
            return Ok(None);
        }
        let other = self.infer_only(s)?;
        self.is_def_eq(ty, other).map(Some)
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

    fn is_unit_like(&mut self, ty: ExprId) -> Result<bool, KernelError> {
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

    fn delta(&mut self, expr: ExprId) -> Result<Option<Delta>, KernelError> {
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

    fn unfold_core(&mut self, expr: ExprId) -> Result<ExprId, KernelError> {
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

    fn lazy_delta_reduction(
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

    fn is_certified_nat_head(&mut self, t: ExprId, s: ExprId) -> Result<bool, KernelError> {
        let (left, right) = (self.app_head(t)?, self.app_head(s)?);
        Ok(self.env.primitives.contains("Nat") && self.is_def_eq_const(left, right)?)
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

    fn is_def_eq_args(&mut self, lhs: &[ExprId], rhs: &[ExprId]) -> Result<bool, KernelError> {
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

    fn nat_predecessor(&mut self, expr: ExprId) -> Result<Option<ExprId>, KernelError> {
        if let Some(Expr::Lit(Literal::Nat(lit))) = self.exprs.get(expr) {
            return self
                .literal(lit)?
                .pred()
                .map(|pred| self.exprs.nat_lit(pred).ok_or(KernelError::ArenaExhausted))
                .transpose();
        }
        self.succ_argument(expr)
    }

    fn is_nat_zero(&self, expr: ExprId) -> bool {
        match self.exprs.get(expr) {
            Some(Expr::Lit(Literal::Nat(lit))) => self
                .exprs
                .get_nat_lit(lit)
                .is_some_and(crate::nat::Nat::is_zero),
            Some(Expr::Const { name, .. }) => self.is_name(name, "Nat.zero"),
            _ => false,
        }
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

    fn is_def_eq_const(&mut self, t: ExprId, s: ExprId) -> Result<bool, KernelError> {
        match (self.exprs.get(t), self.exprs.get(s)) {
            (
                Some(Expr::Const { name, levels }),
                Some(Expr::Const {
                    name: other,
                    levels: other_levels,
                }),
            ) => Ok(name == other && self.is_def_eq_levels(levels, other_levels)?),
            _ => Ok(false),
        }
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

    fn align_structures(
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

    fn apply_locals(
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
