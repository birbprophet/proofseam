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

enum Lazy {
    Decided(bool),
    Stuck(ExprId, ExprId),
}

impl TypeChecker<'_> {
    pub fn is_def_eq(&mut self, lhs: ExprId, rhs: ExprId) -> Result<bool, KernelError> {
        if lhs == rhs {
            return Ok(true);
        }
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
        if self.exprs.equal.get(key).is_some() {
            return Ok(true);
        }
        if self.exprs.unequal.get(key).is_some() {
            return Ok(false);
        }
        let global = self.is_global(t) && self.is_global(s);
        if global
            && let Some(known) = self.exprs.global_defeq.get(key)
        {
            if known == 0 {
                self.exprs.unequal.insert(key, 0);
                return Ok(false);
            }
            self.exprs.equal.insert(key, 0);
            return Ok(true);
        }
        self.enter_depth()?;
        let result = self.is_def_eq_core(t, s);
        self.leave_depth();
        let equal = result?;
        if equal {
            self.exprs.equal.insert(key, 0);
        } else {
            self.exprs.unequal.insert(key, 0);
        }
        if global {
            self.exprs.global_defeq.insert(key, u32::from(equal));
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
        let key = self.names.get(name).ok_or_else(|| KernelError::InvalidExpr)?;
        if self.env.contains(key)
            || self.pending.contains_key(key)
            || self.exprs.get_levels(levels) != Some(&[])
            || ![a, b]
                .iter()
                .all(|&id| matches!(self.exprs.get(id), Some(Expr::Lit(Literal::Nat(_)))))
        {
            return Ok(term);
        }
        let code = self.names.kind(name) & 0x0f;
        if code == 0 {
            return Ok(term);
        }
        Ok(self.eval_nat_builtin(code, &[a, b])?.unwrap_or(term))
    }

    pub fn is_prop(&mut self, ty: ExprId) -> Result<bool, KernelError> {
        let sort = self.infer_only(ty)?;
        let sort = self.whnf(sort)?;
        match self.exprs.get(sort).ok_or_else(|| KernelError::InvalidExpr)? {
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
        let (t, s) = match self.lazy_delta_reduction(t_core, s_core)? {
            Lazy::Decided(result) => return Ok(result),
            Lazy::Stuck(t, s) => (t, s),
        };
        if self.is_def_eq_atom(t, s)? {
            return Ok(true);
        }
        let t_full = self.whnf_core(t, false)?;
        let s_full = self.whnf_core(s, false)?;
        if t_full != t || s_full != s {
            return self.is_def_eq(t_full, s_full);
        }
        Ok(self.is_def_eq_app(t, s)?
            || self.is_def_eq_eta(t, s)?
            || self.structure_eta(t, s)?
            || self.structure_eta(s, t)?
            || self.is_def_eq_unit(t, s)?)
    }

    fn is_true_const(&self, expr: ExprId) -> bool {
        matches!(self.exprs.get(expr), Some(Expr::Const { name, .. }) if self.names.is_bool_true(name))
    }

    fn quick_def_eq(&mut self, t: ExprId, s: ExprId) -> Result<Option<bool>, KernelError> {
        if t == s {
            return Ok(Some(true));
        }
        let left = self.exprs.get(t).ok_or_else(|| KernelError::InvalidExpr)?;
        let right = self.exprs.get(s).ok_or_else(|| KernelError::InvalidExpr)?;
        match (left, right) {
            (Expr::Sort(a), Expr::Sort(b)) => Ok(Some(self.levels.is_equiv(a, b))),
            (Expr::Lit(a), Expr::Lit(b)) => Ok(Some(a == b)),
            (
                Expr::Const {
                    name: an,
                    levels: al,
                },
                Expr::Const {
                    name: bn,
                    levels: bl,
                },
            ) => {
                if an == bn && self.is_def_eq_levels(al, bl)? {
                    return Ok(Some(true));
                }
                let a_unfolds = matches!(
                    self.decl(an),
                    Some(Declaration::Definition { .. } | Declaration::Theorem { .. })
                );
                let b_unfolds = matches!(
                    self.decl(bn),
                    Some(Declaration::Definition { .. } | Declaration::Theorem { .. })
                );
                if !a_unfolds && !b_unfolds {
                    return Ok(Some(false));
                }
                Ok(None)
            }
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
            let left = self.exprs.get(t).ok_or_else(|| KernelError::InvalidExpr)?;
            let right = self.exprs.get(s).ok_or_else(|| KernelError::InvalidExpr)?;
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
                .ok_or_else(|| KernelError::ArenaExhausted)?;
            vars.push(self.exprs.fvar(fvar).ok_or_else(|| KernelError::ArenaExhausted)?);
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
        let head = self.app_head(ty)?;
        let Some(Expr::Const { name, .. }) = self.exprs.get(head) else {
            return Ok(false);
        };
        let Some(Declaration::Inductive {
            is_rec: false,
            num_indices: 0,
            ctors,
            ..
        }) = self.decl(name)
        else {
            return Ok(false);
        };
        let [ctor] = ctors.as_slice() else {
            return Ok(false);
        };
        if !matches!(
            self.env.get(ctor),
            Some(Declaration::Constructor { num_fields: 0, .. })
        ) {
            return Ok(false);
        }
        let other = self.infer_only(s)?;
        self.is_def_eq(ty, other)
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
            .ok_or_else(|| KernelError::InvalidExpr)?;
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

    fn lazy_delta_reduction(&mut self, mut t: ExprId, mut s: ExprId) -> Result<Lazy, KernelError> {
        loop {
            self.tick()?;
            if let Some(result) = self.is_def_eq_offset(t, s)? {
                return Ok(Lazy::Decided(result));
            }
            if !self.exprs.has_fvar(t) && !self.exprs.has_fvar(s) {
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
            match (self.delta(t)?, self.delta(s)?) {
                (None, None) => return Ok(Lazy::Stuck(t, s)),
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
                    Ordering::Greater => t = self.unfold_core(t)?,
                    Ordering::Less => s = self.unfold_core(s)?,
                    Ordering::Equal => {
                        if left.name == right.name
                            && self.is_def_eq_levels(left.levels, right.levels)?
                            && self.is_def_eq_same_head(t, s, left.hint)?
                        {
                            return Ok(Lazy::Decided(true));
                        }
                        t = self.unfold_core(t)?;
                        s = self.unfold_core(s)?;
                    }
                },
            }
            if let Some(result) = self.quick_def_eq(t, s)? {
                return Ok(Lazy::Decided(result));
            }
        }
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
        if self.exprs.unequal.get(key).is_some() {
            return Ok(false);
        }
        let equal = self.with_app(t, |tc, _, lhs| {
            tc.with_app(s, |tc, _, rhs| tc.is_def_eq_args(lhs, rhs))
        })?;
        if !equal {
            self.exprs.unequal.insert(key, 0);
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
        let l1 = self.exprs.get_levels(lhs).ok_or_else(|| KernelError::InvalidExpr)?;
        let l2 = self.exprs.get_levels(rhs).ok_or_else(|| KernelError::InvalidExpr)?;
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
            let pred = self
                .exprs
                .get_nat_lit(lit)
                .ok_or_else(|| KernelError::InvalidExpr)?
                .pred();
            return pred
                .map(|pred| self.exprs.nat_lit(pred).ok_or_else(|| KernelError::ArenaExhausted))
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
            Some(Expr::Const { name, .. }) => self.names.is_nat_zero(name),
            _ => false,
        }
    }

    fn is_def_eq_offset(&mut self, t: ExprId, s: ExprId) -> Result<Option<bool>, KernelError> {
        if !self.env.has_primitive("Nat") {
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
        if !matches!(self.exprs.get(head), Some(Expr::Const { name, .. }) if self.names.is_string_of_list(name))
        {
            return Ok(false);
        }
        let expanded = self.expand_str_lit(lit)?;
        self.with_app(expanded, |tc, _, lhs| {
            tc.with_app(other, |tc, _, rhs| tc.is_def_eq_args(lhs, rhs))
        })
    }

    fn is_def_eq_atom(&mut self, t: ExprId, s: ExprId) -> Result<bool, KernelError> {
        let left = self.exprs.get(t).ok_or_else(|| KernelError::InvalidExpr)?;
        let right = self.exprs.get(s).ok_or_else(|| KernelError::InvalidExpr)?;
        match (left, right) {
            (
                Expr::Const { name, levels },
                Expr::Const {
                    name: other,
                    levels: other_levels,
                },
            ) => Ok(name == other && self.is_def_eq_levels(levels, other_levels)?),
            (
                Expr::Proj {
                    type_name,
                    idx,
                    struct_expr,
                },
                Expr::Proj {
                    type_name: other_type,
                    idx: other_idx,
                    struct_expr: other,
                },
            ) => Ok(type_name == other_type
                && idx == other_idx
                && self.is_def_eq(struct_expr, other)?),
            _ => Ok(false),
        }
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
        if !self.is_structure_like(induct)
            || u32::try_from(args.len()).ok() != num_params.checked_add(*num_fields)
        {
            return Ok(false);
        }
        let ty = self.infer_only(value)?;
        let other_ty = self.infer_only(other)?;
        if !self.is_def_eq(ty, other_ty)? || self.is_prop(ty)? {
            return Ok(false);
        }
        let name = self.names.lookup(induct).ok_or_else(|| KernelError::InvalidExpr)?;
        let offset = usize::try_from(*num_params).map_err(|_| KernelError::InvalidExpr)?;
        for (idx, &field) in (0..*num_fields).zip(args.iter().skip(offset)) {
            let proj = self
                .exprs
                .proj(name, idx, other)
                .ok_or_else(|| KernelError::ArenaExhausted)?;
            if !self.is_def_eq(field, proj)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn is_def_eq_eta(&mut self, t: ExprId, s: ExprId) -> Result<bool, KernelError> {
        let left = self.exprs.get(t).ok_or_else(|| KernelError::InvalidExpr)?;
        let right = self.exprs.get(s).ok_or_else(|| KernelError::InvalidExpr)?;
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
                .ok_or_else(|| KernelError::ArenaExhausted)?;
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
