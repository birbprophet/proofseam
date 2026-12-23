use alloc::vec::Vec;

use crate::check::{KernelError, TypeChecker};
use crate::env::{Declaration, InductiveFlags, QuotKind, RecursorRule};
use crate::expr::{ConstArgsId, Expr, ExprId, LitId, Literal, Proof};
use crate::level::NameId;
use crate::limits::MAX_NAT_BITS;
use crate::nat::{Nat, NatOp};
use crate::subst::{LocalDecl, instantiate_rev};

impl TypeChecker<'_> {
    pub fn whnf(&mut self, expr: ExprId) -> Result<ExprId, KernelError> {
        if self.is_weak_normal(expr)? {
            return Ok(expr);
        }
        let key = u64::from(expr.0);
        if let Some(known) = self.whnf_cache.get(key) {
            return Ok(ExprId(known));
        }
        self.enter_depth()?;
        let result = self.whnf_loop(expr);
        self.leave_depth();
        let reduced = result?;
        self.whnf_cache.insert(key, reduced.0);
        Ok(reduced)
    }

    fn whnf_loop(&mut self, mut cur: ExprId) -> Result<ExprId, KernelError> {
        loop {
            self.tick()?;
            cur = self.whnf_core(cur, false)?;
            if let Some(value) = self.reduce_nat(cur)? {
                cur = value;
            } else if let Some(unfolded) = self.unfold_definition(cur)? {
                cur = unfolded;
            } else {
                return Ok(cur);
            }
        }
    }

    fn is_weak_normal(&self, expr: ExprId) -> Result<bool, KernelError> {
        Ok(
            match self.exprs.get(expr).ok_or(KernelError::InvalidExpr)? {
                Expr::Sort(_)
                | Expr::Forall { .. }
                | Expr::Lam { .. }
                | Expr::Lit(_)
                | Expr::BVar(_) => true,
                Expr::FVar(fvar) => !matches!(self.lctx.get(fvar), Some(LocalDecl::LDecl { .. })),
                _ => false,
            },
        )
    }

    pub fn whnf_core(&mut self, expr: ExprId, cheap_proj: bool) -> Result<ExprId, KernelError> {
        if self.is_weak_normal(expr)? || matches!(self.exprs.get(expr), Some(Expr::Const { .. })) {
            return Ok(expr);
        }
        let key = u64::from(expr.0);
        if let Some(known) = self.core_cache.get(key) {
            return Ok(ExprId(known));
        }
        if cheap_proj && let Some(known) = self.cheap_cache.get(key) {
            return Ok(ExprId(known));
        }
        self.enter_depth()?;
        let result = self.whnf_core_loop(expr, cheap_proj);
        self.leave_depth();
        let reduced = result?;
        if cheap_proj {
            self.cheap_cache.insert(key, reduced.0);
        } else {
            self.core_cache.insert(key, reduced.0);
        }
        Ok(reduced)
    }

    fn whnf_core_loop(&mut self, mut cur: ExprId, cheap_proj: bool) -> Result<ExprId, KernelError> {
        loop {
            self.tick()?;
            let next = match self.exprs.get(cur).ok_or(KernelError::InvalidExpr)? {
                Expr::MData { expr: inner } => Some(inner),
                Expr::FVar(fvar) => self.lctx.get(fvar).and_then(LocalDecl::value),
                Expr::Let { .. } => Some(self.reduce_let(cur)?),
                Expr::Proj {
                    type_name,
                    idx,
                    struct_expr,
                } => self.reduce_proj(type_name, idx, struct_expr, cheap_proj)?,
                Expr::App { .. } => {
                    self.with_app(cur, |tc, head, args| tc.reduce_app(head, args, cheap_proj))?
                }
                _ => None,
            };
            let Some(next) = next else {
                return Ok(cur);
            };
            cur = next;
        }
    }

    fn reduce_let(&mut self, expr: ExprId) -> Result<ExprId, KernelError> {
        self.with_buffer(|tc, values| {
            let mut cur = expr;
            loop {
                match tc.exprs.get(cur).ok_or(KernelError::InvalidExpr)? {
                    Expr::Let { val, body, .. } => {
                        let val = instantiate_rev(tc.exprs, val, values)?;
                        values.push(val);
                        cur = body;
                    }
                    Expr::MData { expr: inner } => cur = inner,
                    _ => return Ok(instantiate_rev(tc.exprs, cur, values)?),
                }
            }
        })
    }

    fn reduce_app(
        &mut self,
        head: ExprId,
        args: &[ExprId],
        cheap_proj: bool,
    ) -> Result<Option<ExprId>, KernelError> {
        let reduced = self.whnf_core(head, cheap_proj)?;
        match self.exprs.get(reduced).ok_or(KernelError::InvalidExpr)? {
            Expr::Lam { .. } => {
                let mut body = reduced;
                let mut consumed = 0_usize;
                while consumed < args.len() {
                    match self.exprs.get(body).ok_or(KernelError::InvalidExpr)? {
                        Expr::Lam { body: next, .. } => {
                            body = next;
                            consumed = consumed.saturating_add(1);
                        }
                        Expr::MData { expr: inner } => body = inner,
                        _ => break,
                    }
                }
                if self.is_head_redex(body)? {
                    return self.reduce_redexes(body, args, consumed).map(Some);
                }
                let (applied, rest) = args
                    .split_at_checked(consumed)
                    .ok_or(KernelError::InvalidExpr)?;
                let value = instantiate_rev(self.exprs, body, applied)?;
                self.rebuild_app(value, rest).map(Some)
            }
            Expr::Const { name, levels } if reduced == head => match self.decl(name) {
                Some(Declaration::Quot { kind, .. }) => self.reduce_quot(*kind, args),
                Some(Declaration::Recursor { .. }) => {
                    self.reduce_recursor(head, name, levels, args)
                }
                _ => Ok(None),
            },
            _ if reduced == head => Ok(None),
            _ => self.rebuild_app(reduced, args).map(Some),
        }
    }

    fn is_head_redex(&self, expr: ExprId) -> Result<bool, KernelError> {
        Ok(matches!(self.exprs.get(expr), Some(Expr::App { .. }))
            && matches!(self.exprs.get(self.app_head(expr)?), Some(Expr::Lam { .. })))
    }

    fn reduce_redexes(
        &mut self,
        body: ExprId,
        args: &[ExprId],
        consumed: usize,
    ) -> Result<ExprId, KernelError> {
        let (applied, rest) = args
            .split_at_checked(consumed)
            .ok_or(KernelError::InvalidExpr)?;
        let mut values = applied.to_vec();
        let mut pending: Vec<ExprId> = rest.iter().rev().copied().collect();
        let mut cur = body;
        loop {
            self.tick()?;
            match self.exprs.get(cur).ok_or(KernelError::InvalidExpr)? {
                Expr::MData { expr: inner } => cur = inner,
                Expr::Lam { body, .. } if let Some(value) = pending.pop() => {
                    values.push(value);
                    cur = body;
                }
                Expr::App { .. } if self.is_head_redex(cur)? => {
                    let outer = pending.len();
                    cur = self.collect_app(cur, |arg| pending.push(arg))?;
                    for arg in pending.iter_mut().skip(outer) {
                        *arg = instantiate_rev(self.exprs, *arg, &values)?;
                    }
                }
                _ => break,
            }
        }
        pending.reverse();
        let value = instantiate_rev(self.exprs, cur, &values)?;
        self.rebuild_app(value, &pending)
    }

    pub(crate) fn with_app<T>(
        &mut self,
        expr: ExprId,
        f: impl FnOnce(&mut Self, ExprId, &[ExprId]) -> Result<T, KernelError>,
    ) -> Result<T, KernelError> {
        self.with_buffer(|tc, args| {
            let head = tc.collect_app(expr, |arg| args.push(arg))?;
            args.reverse();
            tc.spend(u64::try_from(args.len().wrapping_shr(3)).unwrap_or(u64::MAX))?;
            f(tc, head, args)
        })
    }

    pub(crate) fn app_head(&self, expr: ExprId) -> Result<ExprId, KernelError> {
        self.collect_app(expr, |_| {})
    }

    pub(crate) fn unwind_app(&self, expr: ExprId) -> Result<(ExprId, Vec<ExprId>), KernelError> {
        let mut args = Vec::new();
        let head = self.collect_app(expr, |arg| args.push(arg))?;
        args.reverse();
        Ok((head, args))
    }

    pub(crate) fn collect_app(
        &self,
        mut expr: ExprId,
        mut push: impl FnMut(ExprId),
    ) -> Result<ExprId, KernelError> {
        loop {
            match self.exprs.get(expr).ok_or(KernelError::InvalidExpr)? {
                Expr::App { fn_expr, arg_expr } => {
                    push(arg_expr);
                    expr = fn_expr;
                }
                Expr::MData { expr: inner } => {
                    expr = inner;
                }
                _ => break,
            }
        }
        Ok(expr)
    }

    pub(crate) fn rebuild_app(
        &mut self,
        mut head: ExprId,
        args: &[ExprId],
    ) -> Result<ExprId, KernelError> {
        for &arg in args {
            head = self
                .exprs
                .app(head, arg)
                .ok_or(KernelError::ArenaExhausted)?;
        }
        Ok(head)
    }

    pub(crate) fn strip_mdata(&self, mut expr: ExprId) -> Result<ExprId, KernelError> {
        loop {
            match self.exprs.get(expr).ok_or(KernelError::InvalidExpr)? {
                Expr::MData { expr: inner } => expr = inner,
                _ => return Ok(expr),
            }
        }
    }

    pub(crate) fn unfold_definition(
        &mut self,
        expr: ExprId,
    ) -> Result<Option<ExprId>, KernelError> {
        self.with_app(expr, Self::unfold_head)
    }

    fn unfold_head(
        &mut self,
        head: ExprId,
        args: &[ExprId],
    ) -> Result<Option<ExprId>, KernelError> {
        let Some(Expr::Const { name, levels }) = self.exprs.get(head) else {
            return Ok(None);
        };
        let (header, value) = match self.decl(name) {
            Some(Declaration::Definition { header, value, .. }) => (header, Proof::Term(*value)),
            Some(Declaration::Theorem { header, value, .. }) => (header, *value),
            _ => return Ok(None),
        };
        let got = self
            .exprs
            .get_levels(levels)
            .ok_or(KernelError::InvalidExpr)?
            .len();
        if got != header.level_params.len() {
            return Err(KernelError::LevelParamCountMismatch {
                name: header.name.clone(),
                expected: header.level_params.len(),
                got,
            });
        }
        let value = self
            .exprs
            .proof_term(value)
            .ok_or(KernelError::ArenaExhausted)?;
        let body = self.instantiate_params(value, &header.level_params, head)?;
        self.rebuild_app(body, args).map(Some)
    }

    fn reduce_proj(
        &mut self,
        type_name: NameId,
        idx: u32,
        struct_expr: ExprId,
        cheap_proj: bool,
    ) -> Result<Option<ExprId>, KernelError> {
        self.guard_projection(type_name, idx, struct_expr)?;
        let mut value = if cheap_proj {
            self.whnf_core(struct_expr, true)?
        } else {
            self.whnf(struct_expr)?
        };
        if let Some(Expr::Lit(Literal::Str(lit_id))) = self.exprs.get(value) {
            let expanded = self.expand_str_lit(lit_id)?;
            value = self.whnf(expanded)?;
        } else if let Some(Expr::Lit(Literal::Bytes(lit_id))) = self.exprs.get(value) {
            let expanded = self.expand_bytes_lit(lit_id)?;
            value = self.whnf(expanded)?;
        }
        self.with_app(value, |tc, head, args| {
            tc.project_field(type_name, idx, head, args)
        })
    }

    pub(crate) fn project_field(
        &mut self,
        type_name: NameId,
        idx: u32,
        head: ExprId,
        args: &[ExprId],
    ) -> Result<Option<ExprId>, KernelError> {
        if let Some(Expr::Const { name, .. }) = self.exprs.get(head)
            && let Some(Declaration::Constructor {
                induct,
                num_params,
                num_fields,
                ..
            }) = self.decl(name)
            && self.is_name(type_name, induct)
            && idx < *num_fields
        {
            let total = usize::try_from(num_params.saturating_add(*num_fields))
                .map_err(|_| KernelError::InvalidExpr)?;
            let field = usize::try_from(num_params.saturating_add(idx))
                .map_err(|_| KernelError::InvalidExpr)?;
            if args.len() == total {
                return Ok(args.get(field).copied());
            }
        }
        Ok(None)
    }

    fn reduce_quot(
        &mut self,
        kind: QuotKind,
        args: &[ExprId],
    ) -> Result<Option<ExprId>, KernelError> {
        let major_idx = match kind {
            QuotKind::Lift => 5_usize,
            QuotKind::Ind => 4_usize,
            QuotKind::Type | QuotKind::Ctor => return Ok(None),
        };
        let (Some(&major), Some(&function)) = (args.get(major_idx), args.get(3)) else {
            return Ok(None);
        };
        let major = self.whnf(major)?;
        let element = self.with_app(major, |tc, head, args| {
            Ok(match (tc.exprs.get(head), args) {
                (Some(Expr::Const { name, .. }), [_, _, element])
                    if matches!(
                        tc.decl(name),
                        Some(Declaration::Quot {
                            kind: QuotKind::Ctor,
                            ..
                        })
                    ) =>
                {
                    Some(*element)
                }
                _ => None,
            })
        })?;
        let Some(element) = element else {
            return Ok(None);
        };
        let base = self
            .exprs
            .app(function, element)
            .ok_or(KernelError::ArenaExhausted)?;
        let extra = args.get(major_idx.saturating_add(1)..).unwrap_or(&[]);
        self.rebuild_app(base, extra).map(Some)
    }

    fn reduce_recursor(
        &mut self,
        constant: ExprId,
        name: NameId,
        levels: ConstArgsId,
        args: &[ExprId],
    ) -> Result<Option<ExprId>, KernelError> {
        let Some(Declaration::Recursor {
            header,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules,
            k,
            ..
        }) = self.decl(name)
        else {
            return Ok(None);
        };
        let prefix_len = num_params
            .checked_add(*num_motives)
            .and_then(|n| n.checked_add(*num_minors))
            .ok_or(KernelError::InvalidExpr)?;
        let major_idx = prefix_len
            .checked_add(*num_indices)
            .and_then(|n| usize::try_from(n).ok())
            .ok_or(KernelError::InvalidExpr)?;
        let Some(&major) = args.get(major_idx) else {
            return Ok(None);
        };
        let prefix = usize::try_from(prefix_len)
            .ok()
            .and_then(|n| args.get(..n))
            .ok_or(KernelError::InvalidExpr)?;
        let extra = args
            .get(major_idx.saturating_add(1)..)
            .ok_or(KernelError::InvalidExpr)?;
        if self.exprs.get_levels(levels).map(<[_]>::len) != Some(header.level_params.len()) {
            return Ok(None);
        }
        self.with_buffer(|tc, fields| {
            let Some(rule) = tc.major_rule(major, rules, *k, fields)? else {
                return Ok(None);
            };
            let rhs = tc.instantiate_params(rule.rhs, &header.level_params, constant)?;
            let rhs = tc.rebuild_app(rhs, prefix)?;
            let rhs = tc.rebuild_app(rhs, fields)?;
            tc.rebuild_app(rhs, extra).map(Some)
        })
    }

    fn major_rule<'r>(
        &mut self,
        major: ExprId,
        rules: &'r [RecursorRule],
        k: bool,
        fields: &mut Vec<ExprId>,
    ) -> Result<Option<&'r RecursorRule>, KernelError> {
        if k && let [rule] = rules
            && rule.nfields == 0
            && self.nullary_major(major, rule)?
        {
            return Ok(Some(rule));
        }
        if self.env.is_v320()
            && let [rule] = rules
            && self.expand_structure(major, rule, fields, true)?
        {
            return Ok(Some(rule));
        }
        let mut value = self.whnf(major)?;
        match self.exprs.get(value) {
            Some(Expr::Lit(Literal::Nat(lit))) => {
                value = self.expand_nat_lit(lit)?.ok_or(KernelError::InvalidExpr)?;
            }
            Some(Expr::Lit(Literal::Str(lit))) => {
                let expanded = self.expand_str_lit(lit)?;
                value = self.whnf(expanded)?;
            }
            Some(Expr::Lit(Literal::Bytes(lit))) => {
                let expanded = self.expand_bytes_lit(lit)?;
                value = self.whnf(expanded)?;
            }
            _ => {}
        }
        let head = self.collect_app(value, |arg| fields.push(arg))?;
        if let Some(Expr::Const { name, .. }) = self.exprs.get(head)
            && let Some(Declaration::Constructor {
                cidx,
                num_params,
                num_fields,
                ..
            }) = self.decl(name)
        {
            let position = usize::try_from(*cidx).map_err(|_| KernelError::InvalidExpr)?;
            let total = num_params
                .checked_add(*num_fields)
                .and_then(|n| usize::try_from(n).ok());
            let nfields = usize::try_from(*num_fields).map_err(|_| KernelError::InvalidExpr)?;
            let Some(rule) = rules.get(position).filter(|rule| {
                self.is_name(name, &rule.ctor)
                    && rule.nfields == *num_fields
                    && Some(fields.len()) == total
            }) else {
                return Ok(None);
            };
            fields.truncate(nfields);
            fields.reverse();
            return Ok(Some(rule));
        }
        fields.clear();
        let [rule] = rules else {
            return Ok(None);
        };
        Ok(self
            .expand_structure(value, rule, fields, false)?
            .then_some(rule))
    }

    fn nullary_major(&mut self, major: ExprId, rule: &RecursorRule) -> Result<bool, KernelError> {
        let ty = self.infer_only(major)?;
        let ty = self.whnf(ty)?;
        self.with_app(ty, |tc, head, args| {
            let Some(Expr::Const { name, levels }) = tc.exprs.get(head) else {
                return Ok(false);
            };
            let Some(Declaration::Constructor {
                induct, num_params, ..
            }) = tc.env.get(&rule.ctor)
            else {
                return Ok(false);
            };
            if !tc.is_name(name, induct) {
                return Ok(false);
            }
            let params = usize::try_from(*num_params)
                .ok()
                .and_then(|n| args.get(..n))
                .ok_or(KernelError::InvalidExpr)?;
            let levels = tc
                .exprs
                .get_levels(levels)
                .ok_or(KernelError::InvalidExpr)?
                .to_vec();
            let ctor = tc.mk_const_expr(&rule.ctor, &levels)?;
            let candidate = tc.rebuild_app(ctor, params)?;
            let candidate_ty = tc.infer_only(candidate)?;
            tc.is_def_eq(ty, candidate_ty)
        })
    }

    fn expand_structure(
        &mut self,
        value: ExprId,
        rule: &RecursorRule,
        fields: &mut Vec<ExprId>,
        proof: bool,
    ) -> Result<bool, KernelError> {
        let Some(Declaration::Constructor { induct, .. }) = self.env.get(&rule.ctor) else {
            return Ok(false);
        };
        if !self.is_structure_like(induct) || (proof && self.never_prop(induct)) {
            return Ok(false);
        }
        let ty = self.infer_only(value)?;
        let ty = self.whnf(ty)?;
        let head = self.app_head(ty)?;
        let Some(Expr::Const { name, .. }) = self.exprs.get(head) else {
            return Ok(false);
        };
        if !self.is_name(name, induct) || self.is_prop(ty)? != proof {
            return Ok(false);
        }
        for idx in 0..rule.nfields {
            fields.push(
                self.exprs
                    .proj(name, idx, value)
                    .ok_or(KernelError::ArenaExhausted)?,
            );
        }
        Ok(true)
    }

    fn never_prop(&self, induct: &str) -> bool {
        self.env
            .get(induct)
            .is_some_and(|decl| self.result_is_nonzero(decl.header().ty))
    }

    pub(crate) fn is_structure_like(&self, induct: &str) -> bool {
        let Some(Declaration::Inductive {
            num_indices,
            is_rec,
            flags,
            ctors,
            ..
        }) = self.env.get(induct)
        else {
            return false;
        };
        if ctors.len() != 1 {
            return false;
        }
        match flags {
            InductiveFlags::V320 { has_eta, .. } => *has_eta,
            InductiveFlags::V310 => *num_indices == 0 && !*is_rec,
        }
    }

    pub(crate) fn nat_builtin(&self, expr: ExprId) -> Result<Option<NameId>, KernelError> {
        let Some(Expr::App { fn_expr, .. }) = self.exprs.get(expr) else {
            return Ok(None);
        };
        let fn_expr = self.strip_mdata(fn_expr)?;
        let head = match self.exprs.get(fn_expr) {
            Some(Expr::App { fn_expr: head, .. }) => self.strip_mdata(head)?,
            _ => fn_expr,
        };
        let Some(Expr::Const { name, .. }) = self.exprs.get(head) else {
            return Ok(None);
        };
        let key = self.names.get(name).ok_or(KernelError::InvalidExpr)?;
        let known =
            key.starts_with("Nat.") && (key == "Nat.succ" || self.env.primitives.contains(key));
        Ok(known.then_some(name))
    }

    pub(crate) fn reduce_nat(&mut self, expr: ExprId) -> Result<Option<ExprId>, KernelError> {
        let Some(name) = self.nat_builtin(expr)? else {
            return Ok(None);
        };
        self.with_app(expr, |tc, _, args| tc.eval_nat_builtin(name, args))
    }

    pub(crate) fn eval_nat_builtin(
        &mut self,
        name: NameId,
        args: &[ExprId],
    ) -> Result<Option<ExprId>, KernelError> {
        if !self.env.primitives.contains("Nat") {
            return Ok(None);
        }
        if let [pred] = args {
            if !self.is_name(name, "Nat.succ") {
                return Ok(None);
            }
            let Some(pred) = self.eval_nat(*pred)? else {
                return Ok(None);
            };
            return self.mk_nat_lit(pred.succ()).map(Some);
        }
        let [lhs, rhs] = args else {
            return Ok(None);
        };
        let key = self.names.get(name).ok_or(KernelError::InvalidExpr)?;
        let Some(op) = NatOp::named(key) else {
            return Ok(None);
        };
        if matches!(op, NatOp::Beq | NatOp::Ble) && !self.env.primitives.contains("Bool") {
            return Ok(None);
        }
        let Some(a) = self.eval_nat(*lhs)? else {
            return Ok(None);
        };
        let Some(b) = self.eval_nat(*rhs)? else {
            return Ok(None);
        };
        self.spend_op(op, &a, &b)?;
        match op {
            NatOp::Add => self.mk_nat_lit(a.add(&b)),
            NatOp::Sub => self.mk_nat_lit(a.sub(&b)),
            NatOp::Mul => {
                if a.bit_len().saturating_add(b.bit_len()) > MAX_NAT_BITS {
                    return Err(KernelError::NatLimitExceeded);
                }
                self.mk_nat_lit(a.mul(&b))
            }
            NatOp::Div => self.mk_nat_lit(a.div_rem(&b).0),
            NatOp::Mod => self.mk_nat_lit(a.div_rem(&b).1),
            NatOp::Beq => self.mk_bool_const(a == b),
            NatOp::Ble => self.mk_bool_const(a <= b),
            NatOp::ShiftLeft | NatOp::ShiftRight | NatOp::Pow => {
                let Some(value) = self.scale_nat(op, &a, &b)? else {
                    return Ok(None);
                };
                self.mk_nat_lit(value)
            }
        }
        .map(Some)
    }

    fn scale_nat(&mut self, op: NatOp, a: &Nat, b: &Nat) -> Result<Option<Nat>, KernelError> {
        let count = b.to_u64().and_then(|count| usize::try_from(count).ok());
        if matches!(op, NatOp::Pow)
            && let Some(log) = a.exact_log2().filter(|&log| log > 0)
        {
            let shift = count
                .and_then(|count| count.checked_mul(log))
                .and_then(|shift| u64::try_from(shift).ok());
            return shift.map_or(Ok(None), |shift| {
                self.scale_nat(NatOp::ShiftLeft, &Nat::ONE, &Nat::from_u64(shift))
            });
        }
        let growth = match op {
            NatOp::ShiftRight => {
                return Ok(Some(count.map_or(Nat::ZERO, |count| a.shr(count))));
            }
            NatOp::Pow if b.is_zero() => return Ok(Some(Nat::ONE)),
            NatOp::Pow if a.bit_len() <= 1 => return Ok(Some(a.clone())),
            _ if a.is_zero() => return Ok(Some(Nat::ZERO)),
            NatOp::Pow => count.and_then(|count| count.checked_mul(a.bit_len())),
            _ => count.and_then(|count| count.checked_add(a.bit_len())),
        };
        let (Some(count), Some(_)) = (count, growth.filter(|&bits| bits <= MAX_NAT_BITS)) else {
            return Ok(None);
        };
        if !matches!(op, NatOp::Pow) {
            self.spend_limbs(count.wrapping_shr(6))?;
            return Ok(Some(a.shl(count)));
        }
        let mut value = Nat::ONE;
        for bit in (0..usize::BITS.saturating_sub(count.leading_zeros())).rev() {
            self.spend_op(NatOp::Mul, &value, &value)?;
            value = value.mul(&value);
            if count.wrapping_shr(bit) & 1 == 1 {
                self.spend_op(NatOp::Mul, &value, a)?;
                value = value.mul(a);
            }
        }
        Ok(Some(value))
    }

    fn spend_op(&mut self, op: NatOp, lhs: &Nat, rhs: &Nat) -> Result<(), KernelError> {
        let limbs = |nat: &Nat| u64::try_from(nat.as_limbs().len()).ok();
        let cost = limbs(lhs)
            .zip(limbs(rhs))
            .and_then(|(lhs, rhs)| op.cost(lhs, rhs));
        self.spend(cost.ok_or(KernelError::StepLimitExceeded)?)
    }

    fn spend_limbs(&mut self, limbs: usize) -> Result<(), KernelError> {
        self.spend(u64::try_from(limbs).unwrap_or(u64::MAX))
    }

    pub(crate) fn literal(&mut self, lit: LitId) -> Result<Nat, KernelError> {
        let limbs = self.exprs.get_nat_lit(lit).map(|nat| nat.as_limbs().len());
        self.spend_limbs(limbs.ok_or(KernelError::InvalidExpr)?.wrapping_shr(3))?;
        self.exprs
            .get_nat_lit(lit)
            .cloned()
            .ok_or(KernelError::InvalidExpr)
    }

    fn mk_nat_lit(&mut self, value: Nat) -> Result<ExprId, KernelError> {
        if value.bit_len() > MAX_NAT_BITS {
            return Err(KernelError::NatLimitExceeded);
        }
        self.exprs.nat_lit(value).ok_or(KernelError::ArenaExhausted)
    }

    fn eval_nat(&mut self, expr: ExprId) -> Result<Option<Nat>, KernelError> {
        let mut cur = expr;
        let mut extra = 0_u64;
        let mut reduced = false;
        loop {
            self.tick()?;
            match self.exprs.get(cur).ok_or(KernelError::InvalidExpr)? {
                Expr::MData { expr: inner } => {
                    cur = inner;
                    continue;
                }
                Expr::Lit(Literal::Nat(lit)) => {
                    let base = self.literal(lit)?;
                    return Ok(Some(if extra == 0 {
                        base
                    } else {
                        base.add(&Nat::from_u64(extra))
                    }));
                }
                Expr::Const { name, .. } if self.is_name(name, "Nat.zero") => {
                    return Ok(Some(Nat::from_u64(extra)));
                }
                _ => {}
            }
            if reduced {
                return Ok(None);
            }
            if let Some(pred) = self.succ_argument(cur)? {
                extra = extra.checked_add(1).ok_or(KernelError::NatLimitExceeded)?;
                cur = pred;
            } else {
                cur = self.whnf(cur)?;
                reduced = true;
            }
        }
    }

    pub(crate) fn succ_argument(&self, expr: ExprId) -> Result<Option<ExprId>, KernelError> {
        if let Some(Expr::App { fn_expr, arg_expr }) = self.exprs.get(expr) {
            let head = self.strip_mdata(fn_expr)?;
            if let Some(Expr::Const { name, .. }) = self.exprs.get(head)
                && self.is_name(name, "Nat.succ")
            {
                return Ok(Some(arg_expr));
            }
        }
        Ok(None)
    }

    fn mk_bool_const(&mut self, value: bool) -> Result<ExprId, KernelError> {
        self.mk_const_expr(if value { "Bool.true" } else { "Bool.false" }, &[])
    }

    pub(crate) fn expand_nat_lit(
        &mut self,
        lit_id: crate::expr::LitId,
    ) -> Result<Option<ExprId>, KernelError> {
        if !self.env.primitives.contains("Nat") {
            return Ok(None);
        }
        if let Some(pred) = self.literal(lit_id)?.pred() {
            let succ_name = self
                .names
                .intern("Nat.succ")
                .ok_or(KernelError::ArenaExhausted)?;
            let succ_const = self
                .exprs
                .const_expr(succ_name, &[])
                .ok_or(KernelError::ArenaExhausted)?;
            let pred_lit = self
                .exprs
                .nat_lit(pred)
                .ok_or(KernelError::ArenaExhausted)?;
            let app = self
                .exprs
                .app(succ_const, pred_lit)
                .ok_or(KernelError::ArenaExhausted)?;
            Ok(Some(app))
        } else {
            let zero_name = self
                .names
                .intern("Nat.zero")
                .ok_or(KernelError::ArenaExhausted)?;
            let zero_const = self
                .exprs
                .const_expr(zero_name, &[])
                .ok_or(KernelError::ArenaExhausted)?;
            Ok(Some(zero_const))
        }
    }

    pub(crate) fn expand_bytes_lit(
        &mut self,
        lit_id: crate::expr::LitId,
    ) -> Result<ExprId, KernelError> {
        let digits = self
            .exprs
            .get_str_lit(lit_id)
            .ok_or(KernelError::InvalidExpr)?
            .len();
        self.spend(u64::try_from(digits).unwrap_or(u64::MAX))?;
        let values: Option<Vec<u32>> = self
            .exprs
            .get_str_lit(lit_id)
            .ok_or(KernelError::InvalidExpr)?
            .as_bytes()
            .chunks(2)
            .map(|pair| {
                pair.iter().try_fold(0_u32, |value, &digit| {
                    let digit = char::from(digit).to_digit(16)?;
                    value.checked_mul(16)?.checked_add(digit)
                })
            })
            .collect();
        let zero = self.levels.zero();
        let bytes = self.mk_declared_const("ByteArray.mk", &[])?;
        let array = self.mk_declared_const("Array.mk", &[zero])?;
        let byte = self.mk_declared_const("UInt8", &[])?;
        let of_nat = self.mk_declared_const("UInt8.ofNat", &[])?;
        let nil = self.mk_declared_const("List.nil", &[zero])?;
        let cons = self.mk_declared_const("List.cons", &[zero])?;
        let mut list = self.rebuild_app(nil, &[byte])?;
        for value in values.ok_or(KernelError::InvalidExpr)?.into_iter().rev() {
            let code = self.mk_nat_lit(Nat::from_u64(u64::from(value)))?;
            let head = self.rebuild_app(of_nat, &[code])?;
            list = self.rebuild_app(cons, &[byte, head, list])?;
        }
        let array = self.rebuild_app(array, &[byte, list])?;
        self.rebuild_app(bytes, &[array])
    }

    pub(crate) fn expand_str_lit(
        &mut self,
        lit_id: crate::expr::LitId,
    ) -> Result<ExprId, KernelError> {
        let chars: Vec<u32> = self
            .exprs
            .get_str_lit(lit_id)
            .ok_or(KernelError::InvalidExpr)?
            .chars()
            .map(u32::from)
            .collect();
        let zero = self.levels.zero();
        let string = self.mk_declared_const("String.ofList", &[])?;
        let char_ty = self.mk_declared_const("Char", &[])?;
        let char_of_nat = self.mk_declared_const("Char.ofNat", &[])?;
        let nil_const = self.mk_declared_const("List.nil", &[zero])?;
        let cons_const = self.mk_declared_const("List.cons", &[zero])?;
        let cons_char = self
            .exprs
            .app(cons_const, char_ty)
            .ok_or(KernelError::ArenaExhausted)?;

        let mut list = self
            .exprs
            .app(nil_const, char_ty)
            .ok_or(KernelError::ArenaExhausted)?;
        for code in chars.into_iter().rev() {
            let nat_expr = self
                .exprs
                .nat_lit(Nat::from_u64(u64::from(code)))
                .ok_or(KernelError::ArenaExhausted)?;
            let ch_expr = self
                .exprs
                .app(char_of_nat, nat_expr)
                .ok_or(KernelError::ArenaExhausted)?;
            let cons_head = self
                .exprs
                .app(cons_char, ch_expr)
                .ok_or(KernelError::ArenaExhausted)?;
            list = self
                .exprs
                .app(cons_head, list)
                .ok_or(KernelError::ArenaExhausted)?;
        }
        self.exprs
            .app(string, list)
            .ok_or(KernelError::ArenaExhausted)
    }
}
