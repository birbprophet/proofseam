use alloc::string::String;
use alloc::vec::Vec;

use crate::check::{KernelError, TypeChecker};
use crate::env::{Declaration, QuotKind};
use crate::expr::{ConstArgsId, Expr, ExprId, Literal};
use crate::level::NameId;
use crate::nat::Nat;
use crate::subst::{LocalDecl, instantiate_level_params, instantiate_rev, instantiate1};

impl TypeChecker<'_> {
    pub fn whnf(&mut self, expr: ExprId) -> Result<ExprId, KernelError> {
        if !self.exprs.has_fvar(expr)
            && let Some(&cached) = self.whnf_cache.get(&expr)
        {
            return Ok(cached);
        }
        self.enter_depth()?;
        let result = self.whnf_loop(expr);
        self.leave_depth();
        let reduced = result?;
        if !self.exprs.has_fvar(expr) && !self.exprs.has_fvar(reduced) {
            self.whnf_cache.insert(expr, reduced);
        }
        Ok(reduced)
    }

    fn whnf_loop(&mut self, mut cur: ExprId) -> Result<ExprId, KernelError> {
        loop {
            cur = self.whnf_core(cur, true)?;
            if let Some(unfolded) = self.unfold_definition(cur)? {
                cur = unfolded;
                continue;
            }
            return Ok(cur);
        }
    }

    pub fn whnf_core(
        &mut self,
        mut cur: ExprId,
        unfold_let_fvar: bool,
    ) -> Result<ExprId, KernelError> {
        self.enter_depth()?;
        let result = self.whnf_core_loop(&mut cur, unfold_let_fvar);
        self.leave_depth();
        result?;
        Ok(cur)
    }

    fn whnf_core_loop(
        &mut self,
        cur: &mut ExprId,
        unfold_let_fvar: bool,
    ) -> Result<(), KernelError> {
        loop {
            self.tick()?;
            let node = self.exprs.get(*cur).ok_or(KernelError::InvalidExpr)?;
            match node {
                Expr::MData { expr: inner } => {
                    *cur = inner;
                }
                Expr::FVar(fvar) if unfold_let_fvar => {
                    if let Some(LocalDecl::LDecl { val, .. }) = self.lctx.get(fvar) {
                        *cur = val;
                    } else {
                        return Ok(());
                    }
                }
                Expr::Let { val, body, .. } => {
                    *cur = instantiate1(self.exprs, body, val)?;
                }
                Expr::Proj {
                    type_name,
                    idx,
                    struct_expr,
                } => {
                    if let Some(projected) = self.reduce_proj(type_name, idx, struct_expr)? {
                        *cur = projected;
                    } else {
                        return Ok(());
                    }
                }
                Expr::App { .. } => {
                    let Some(next) = self.with_app(*cur, |tc, head, args| {
                        tc.reduce_app(cur, head, args, unfold_let_fvar)
                    })?
                    else {
                        return Ok(());
                    };
                    *cur = next;
                }
                _ => return Ok(()),
            }
        }
    }

    fn reduce_app(
        &mut self,
        cur: &mut ExprId,
        head: ExprId,
        args: &[ExprId],
        unfold_let_fvar: bool,
    ) -> Result<Option<ExprId>, KernelError> {
        let head_whnf = self.whnf_core(head, unfold_let_fvar)?;
        let head_node = self.exprs.get(head_whnf).ok_or(KernelError::InvalidExpr)?;
        match head_node {
            Expr::Lam { .. } => {
                let mut body_cur = head_whnf;
                let mut consumed = 0_usize;
                while consumed < args.len() {
                    match self.exprs.get(body_cur).ok_or(KernelError::InvalidExpr)? {
                        Expr::Lam { body, .. } => {
                            body_cur = body;
                            consumed = consumed.saturating_add(1);
                        }
                        Expr::MData { expr: inner } => {
                            body_cur = inner;
                        }
                        _ => break,
                    }
                }
                let applied_args = args.get(..consumed).unwrap_or(&[]);
                let rest_args = args.get(consumed..).unwrap_or(&[]);
                let reduced = instantiate_rev(self.exprs, body_cur, applied_args)?;
                return Ok(Some(self.rebuild_app(reduced, rest_args)?));
            }
            Expr::Const { name, levels } => {
                if let Some(reduced) = self.reduce_nat(name, args)? {
                    return Ok(Some(reduced));
                }
                if let Some(reduced) = self.reduce_quot(name, args)? {
                    return Ok(Some(reduced));
                }
                if let Some(reduced) = self.reduce_recursor(name, levels, args)? {
                    return Ok(Some(reduced));
                }
            }
            _ => {}
        }
        if head_whnf != head {
            *cur = self.rebuild_app(head_whnf, args)?;
        }
        Ok(None)
    }

    pub(crate) fn with_app<T>(
        &mut self,
        expr: ExprId,
        f: impl FnOnce(&mut Self, ExprId, &[ExprId]) -> Result<T, KernelError>,
    ) -> Result<T, KernelError> {
        self.with_buffer(|tc, args| {
            let head = tc.collect_app(expr, |arg| args.push(arg))?;
            args.reverse();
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

    fn collect_app(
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
        let node = self.exprs.get(head).ok_or(KernelError::InvalidExpr)?;
        match node {
            Expr::FVar(fvar) => {
                if let Some(LocalDecl::LDecl { val, .. }) = self.lctx.get(fvar) {
                    return Ok(Some(self.rebuild_app(val, args)?));
                }
                Ok(None)
            }
            Expr::Const { name, levels } => {
                let Some(name_str) = self.names.get(name) else {
                    return Ok(None);
                };
                let Some(Declaration::Definition { header, value, .. }) = self.env.get(name_str)
                else {
                    return Ok(None);
                };
                let value = *value;
                let lvl_args = self
                    .exprs
                    .get_levels(levels)
                    .ok_or(KernelError::InvalidExpr)?
                    .to_vec();
                if lvl_args.len() != header.level_params.len() {
                    return Err(KernelError::LevelParamCountMismatch {
                        name: header.name.clone(),
                        expected: header.level_params.len(),
                        got: lvl_args.len(),
                    });
                }
                let mut param_ids = Vec::with_capacity(header.level_params.len());
                for param in &header.level_params {
                    let pid = self
                        .names
                        .intern(param)
                        .ok_or(KernelError::ArenaExhausted)?;
                    param_ids.push(pid);
                }
                let body = instantiate_level_params(
                    self.levels,
                    self.exprs,
                    value,
                    &param_ids,
                    &lvl_args,
                )?;
                Ok(Some(self.rebuild_app(body, args)?))
            }
            _ => Ok(None),
        }
    }

    fn reduce_proj(
        &mut self,
        type_name: NameId,
        idx: u32,
        struct_expr: ExprId,
    ) -> Result<Option<ExprId>, KernelError> {
        self.infer_proj(type_name, idx, struct_expr)?;
        let mut val = self.whnf(struct_expr)?;
        match self.exprs.get(val).ok_or(KernelError::InvalidExpr)? {
            Expr::Lit(Literal::Nat(lit_id)) => {
                if let Some(expanded) = self.expand_nat_lit(lit_id)? {
                    val = expanded;
                }
            }
            Expr::Lit(Literal::Str(lit_id)) => {
                val = self.expand_str_lit(lit_id)?;
                val = self.whnf(val)?;
            }
            _ => {}
        }
        self.with_app(val, |tc, head, args| {
            tc.project_field(type_name, idx, head, args)
        })
    }

    fn project_field(
        &self,
        type_name: NameId,
        idx: u32,
        head: ExprId,
        ctor_args: &[ExprId],
    ) -> Result<Option<ExprId>, KernelError> {
        let Expr::Const {
            name: ctor_name, ..
        } = self.exprs.get(head).ok_or(KernelError::InvalidExpr)?
        else {
            return Ok(None);
        };
        let Some(type_str) = self.names.get(type_name) else {
            return Ok(None);
        };
        let Some(Declaration::Inductive { ctors, .. }) = self.env.get(type_str) else {
            return Ok(None);
        };
        if ctors.len() != 1 {
            return Ok(None);
        }
        let Some(ctor_str) = self.names.get(ctor_name) else {
            return Ok(None);
        };
        let Some(Declaration::Constructor {
            induct,
            num_params,
            num_fields,
            ..
        }) = self.env.get(ctor_str)
        else {
            return Ok(None);
        };
        if induct != type_str || idx >= *num_fields {
            return Ok(None);
        }
        let total_expected = usize::try_from(num_params.saturating_add(*num_fields))
            .map_err(|_| KernelError::InvalidExpr)?;
        if ctor_args.len() != total_expected {
            return Ok(None);
        }
        let field_pos = usize::try_from(num_params.saturating_add(idx))
            .map_err(|_| KernelError::InvalidExpr)?;
        Ok(ctor_args.get(field_pos).copied())
    }

    fn reduce_quot(
        &mut self,
        head_name: NameId,
        args: &[ExprId],
    ) -> Result<Option<ExprId>, KernelError> {
        let Some(name_str) = self.names.get(head_name) else {
            return Ok(None);
        };
        let Some(Declaration::Quot { kind, .. }) = self.env.get(name_str) else {
            return Ok(None);
        };
        let (fn_idx, major_idx) = match kind {
            QuotKind::Lift => (3_usize, 5_usize),
            QuotKind::Ind => (3_usize, 4_usize),
            QuotKind::Type | QuotKind::Ctor => return Ok(None),
        };
        let Some(&major_expr) = args.get(major_idx) else {
            return Ok(None);
        };
        let Some(&fn_arg) = args.get(fn_idx) else {
            return Ok(None);
        };
        let major_whnf = self.whnf(major_expr)?;
        let Some(elem) = self.with_app(major_whnf, |tc, head, args| tc.quot_element(head, args))?
        else {
            return Ok(None);
        };
        let base = self
            .exprs
            .app(fn_arg, elem)
            .ok_or(KernelError::ArenaExhausted)?;
        let extra = args.get(major_idx.saturating_add(1)..).unwrap_or(&[]);
        Ok(Some(self.rebuild_app(base, extra)?))
    }

    fn quot_element(
        &self,
        major_head: ExprId,
        major_args: &[ExprId],
    ) -> Result<Option<ExprId>, KernelError> {
        let Expr::Const {
            name: ctor_name, ..
        } = self.exprs.get(major_head).ok_or(KernelError::InvalidExpr)?
        else {
            return Ok(None);
        };
        let Some(ctor_str) = self.names.get(ctor_name) else {
            return Ok(None);
        };
        let Some(Declaration::Quot {
            kind: QuotKind::Ctor,
            ..
        }) = self.env.get(ctor_str)
        else {
            return Ok(None);
        };
        Ok(match major_args {
            [_, _, elem] => Some(*elem),
            _ => None,
        })
    }

    fn reduce_recursor(
        &mut self,
        head_name: NameId,
        levels: ConstArgsId,
        args: &[ExprId],
    ) -> Result<Option<ExprId>, KernelError> {
        let Some(name_str) = self.names.get(head_name) else {
            return Ok(None);
        };
        let Some(Declaration::Recursor {
            header,
            num_params,
            num_indices,
            num_motives,
            num_minors,
            rules,
            k,
            ..
        }) = self.env.get(name_str)
        else {
            return Ok(None);
        };
        let params_n = usize::try_from(*num_params).map_err(|_| KernelError::InvalidExpr)?;
        let motives_n = usize::try_from(*num_motives).map_err(|_| KernelError::InvalidExpr)?;
        let minors_n = usize::try_from(*num_minors).map_err(|_| KernelError::InvalidExpr)?;
        let indices_n = usize::try_from(*num_indices).map_err(|_| KernelError::InvalidExpr)?;
        let major_idx = params_n
            .saturating_add(motives_n)
            .saturating_add(minors_n)
            .saturating_add(indices_n);
        let Some(&major_expr) = args.get(major_idx) else {
            return Ok(None);
        };
        let prefix_len = params_n.saturating_add(motives_n).saturating_add(minors_n);
        let prefix_args = args.get(..prefix_len).unwrap_or(&[]);
        let extra_args = args.get(major_idx.saturating_add(1)..).unwrap_or(&[]);
        if self
            .exprs
            .get_levels(levels)
            .ok_or(KernelError::InvalidExpr)?
            .len()
            != header.level_params.len()
        {
            return Ok(None);
        }
        let ty = self.instantiate_header_rhs(head_name, &header.level_params, header.ty, levels)?;
        let mut tail = self.strip_mdata(ty)?;
        for _ in 0..major_idx {
            let Some(Expr::Forall { body, .. }) = self.exprs.get(tail) else {
                return Err(KernelError::InvalidExpr);
            };
            tail = self.strip_mdata(body)?;
        }
        let Some(Expr::Forall { ty: major_ty, .. }) = self.exprs.get(tail) else {
            return Err(KernelError::InvalidExpr);
        };
        let expected = instantiate_rev(
            self.exprs,
            major_ty,
            args.get(..major_idx).ok_or(KernelError::InvalidExpr)?,
        )?;
        let actual = self.infer_type(major_expr)?;
        if !self.is_def_eq(expected, actual)? {
            return Ok(None);
        }
        self.with_buffer(|tc, fields| {
            let Some(rule) = tc.major_rule(major_expr, expected, rules, *k, fields)? else {
                return Ok(None);
            };
            let rule_nfields =
                usize::try_from(rule.nfields).map_err(|_| KernelError::InvalidExpr)?;
            if fields.len() != rule_nfields {
                return Ok(None);
            }
            let rhs =
                tc.instantiate_header_rhs(head_name, &header.level_params, rule.rhs, levels)?;
            let with_prefix = tc.rebuild_app(rhs, prefix_args)?;
            let with_fields = tc.rebuild_app(with_prefix, fields)?;
            Ok(Some(tc.rebuild_app(with_fields, extra_args)?))
        })
    }

    fn instantiate_header_rhs(
        &mut self,
        name: NameId,
        level_params: &[alloc::string::String],
        rhs: ExprId,
        levels: ConstArgsId,
    ) -> Result<ExprId, KernelError> {
        let key = (name, levels, rhs);
        let closed = !self.exprs.has_fvar(rhs);
        if closed && let Some(&value) = self.rec_instances.get(&key) {
            return Ok(value);
        }
        let lvl_args = self
            .exprs
            .get_levels(levels)
            .ok_or(KernelError::InvalidExpr)?
            .to_vec();
        let mut param_ids = Vec::with_capacity(level_params.len());
        for param in level_params {
            param_ids.push(
                self.names
                    .intern(param)
                    .ok_or(KernelError::ArenaExhausted)?,
            );
        }
        let value = instantiate_level_params(self.levels, self.exprs, rhs, &param_ids, &lvl_args)?;
        if closed && !self.exprs.has_fvar(value) {
            self.rec_instances.insert(key, value);
        }
        Ok(value)
    }

    fn major_rule<'r>(
        &mut self,
        major: ExprId,
        expected: ExprId,
        rules: &'r [crate::env::RecursorRule],
        k: bool,
        fields: &mut Vec<ExprId>,
    ) -> Result<Option<&'r crate::env::RecursorRule>, KernelError> {
        let base = self.app_head(expected)?;
        let Some(Expr::Const { name, levels }) = self.exprs.get(base) else {
            return Ok(None);
        };
        let key = self.names.get(name).ok_or(KernelError::InvalidExpr)?;
        let Some(Declaration::Inductive {
            num_params,
            num_indices,
            ctors,
            is_rec,
            ..
        }) = self.env.get(key)
        else {
            return Ok(None);
        };
        let params = usize::try_from(*num_params).map_err(|_| KernelError::InvalidExpr)?;
        if k && let [rule] = rules
            && rule.nfields == 0
            && self.is_prop(expected)?
        {
            let us = self
                .exprs
                .get_levels(levels)
                .ok_or(KernelError::InvalidExpr)?
                .to_vec();
            let ctor = self.mk_const_expr(&rule.ctor, &us)?;
            let candidate = self.with_app(expected, |tc, _, args| {
                tc.rebuild_app(ctor, args.get(..params).ok_or(KernelError::InvalidExpr)?)
            })?;
            let result = self.infer_type(candidate)?;
            if self.is_def_eq(result, expected)? {
                return Ok(Some(rule));
            }
            return Ok(None);
        }
        let val = self.whnf(major)?;
        let expanded = match self.exprs.get(val) {
            Some(Expr::Lit(Literal::Nat(lit))) => {
                self.expand_nat_lit(lit)?.ok_or(KernelError::InvalidExpr)?
            }
            Some(Expr::Lit(Literal::Str(lit))) => {
                let term = self.expand_str_lit(lit)?;
                self.whnf(term)?
            }
            _ => val,
        };
        let head = self.collect_app(expanded, |arg| fields.push(arg))?;
        if let Some(Expr::Const { name: ctor, .. }) = self.exprs.get(head)
            && let Some(cname) = self.names.get(ctor)
            && let Some(Declaration::Constructor {
                induct,
                cidx,
                num_fields,
                ..
            }) = self.env.get(cname)
            && self.names.get(name) == Some(induct.as_str())
            && let Some(rule) =
                rules.get(usize::try_from(*cidx).map_err(|_| KernelError::InvalidExpr)?)
            && rule.ctor == cname
            && rule.nfields == *num_fields
            && params <= fields.len()
        {
            fields.truncate(fields.len().saturating_sub(params));
            fields.reverse();
            return Ok(Some(rule));
        }
        if !is_rec
            && *num_indices == 0
            && ctors.len() == 1
            && let [rule] = rules
            && !self.is_prop(expected)?
        {
            fields.clear();
            for idx in 0..rule.nfields {
                fields.push(
                    self.exprs
                        .proj(name, idx, val)
                        .ok_or(KernelError::ArenaExhausted)?,
                );
            }
            return Ok(Some(rule));
        }
        Ok(None)
    }

    fn nat_operation_type(&mut self, name: NameId, comparison: bool) -> Result<bool, KernelError> {
        let key = self.names.get(name).ok_or(KernelError::InvalidExpr)?;
        if self.pending.contains_key(key)
            || (comparison && !matches!(self.env.get("Bool"), Some(Declaration::Inductive { .. })))
        {
            return Ok(false);
        }
        let Some(decl) = self.env.get(key) else {
            return Ok(true);
        };
        let Declaration::Definition { header, .. } = decl else {
            return Ok(false);
        };
        let nat = self.mk_const_expr("Nat", &[])?;
        let result = if comparison {
            self.mk_const_expr("Bool", &[])?
        } else {
            nat
        };
        let mut ty = header.ty;
        for _ in 0..2 {
            let Some(Expr::Forall { ty: dom, body, .. }) = self.exprs.get(ty) else {
                return Ok(false);
            };
            if dom != nat {
                return Ok(false);
            }
            ty = body;
        }
        Ok(header.level_params.is_empty() && ty == result)
    }

    fn reduce_nat(
        &mut self,
        head_name: NameId,
        args: &[ExprId],
    ) -> Result<Option<ExprId>, KernelError> {
        enum NatOp {
            Succ,
            Add,
            Sub,
            Mul,
            Div,
            Mod,
            Beq,
            Ble,
        }
        let op = match self.names.get(head_name) {
            Some("Nat.succ") => NatOp::Succ,
            Some("Nat.add") => NatOp::Add,
            Some("Nat.sub") => NatOp::Sub,
            Some("Nat.mul") => NatOp::Mul,
            Some("Nat.div") => NatOp::Div,
            Some("Nat.mod") => NatOp::Mod,
            Some("Nat.beq") => NatOp::Beq,
            Some("Nat.ble") => NatOp::Ble,
            _ => return Ok(None),
        };
        if !matches!(self.env.get("Nat"), Some(Declaration::Inductive { .. })) {
            return Ok(None);
        }
        if !matches!(op, NatOp::Succ)
            && !self.nat_operation_type(head_name, matches!(op, NatOp::Beq | NatOp::Ble))?
        {
            return Ok(None);
        }
        match op {
            NatOp::Succ => {
                let Some(&a_expr) = args.first() else {
                    return Ok(None);
                };
                let Some(a) = self.eval_nat(a_expr)? else {
                    return Ok(None);
                };
                let lit = self
                    .exprs
                    .nat_lit(a.succ())
                    .ok_or(KernelError::ArenaExhausted)?;
                let extra = args.get(1..).unwrap_or(&[]);
                Ok(Some(self.rebuild_app(lit, extra)?))
            }
            NatOp::Add
            | NatOp::Sub
            | NatOp::Mul
            | NatOp::Div
            | NatOp::Mod
            | NatOp::Beq
            | NatOp::Ble => {
                let (Some(&a_expr), Some(&b_expr)) = (args.first(), args.get(1)) else {
                    return Ok(None);
                };
                let Some(a) = self.eval_nat(a_expr)? else {
                    return Ok(None);
                };
                let Some(b) = self.eval_nat(b_expr)? else {
                    return Ok(None);
                };
                let base = match op {
                    NatOp::Add => self
                        .exprs
                        .nat_lit(a.add(&b))
                        .ok_or(KernelError::ArenaExhausted)?,
                    NatOp::Sub => self
                        .exprs
                        .nat_lit(a.sub(&b))
                        .ok_or(KernelError::ArenaExhausted)?,
                    NatOp::Mul => self
                        .exprs
                        .nat_lit(a.mul(&b))
                        .ok_or(KernelError::ArenaExhausted)?,
                    NatOp::Div => {
                        let (q, _) = a.div_rem(&b);
                        self.exprs.nat_lit(q).ok_or(KernelError::ArenaExhausted)?
                    }
                    NatOp::Mod => {
                        let (_, r) = a.div_rem(&b);
                        self.exprs.nat_lit(r).ok_or(KernelError::ArenaExhausted)?
                    }
                    NatOp::Beq => self.mk_bool_const(a == b)?,
                    NatOp::Ble => self.mk_bool_const(a <= b)?,
                    NatOp::Succ => return Ok(None),
                };
                let extra = args.get(2..).unwrap_or(&[]);
                Ok(Some(self.rebuild_app(base, extra)?))
            }
        }
    }

    fn eval_nat(&mut self, expr: ExprId) -> Result<Option<Nat>, KernelError> {
        let mut cur = expr;
        let mut extra_succ = 0_u64;
        loop {
            self.tick()?;
            let reduced = self.whnf(cur)?;
            match self.exprs.get(reduced).ok_or(KernelError::InvalidExpr)? {
                Expr::Lit(Literal::Nat(lit_id)) => {
                    let base = self
                        .exprs
                        .get_nat_lit(lit_id)
                        .ok_or(KernelError::InvalidExpr)?
                        .clone();
                    return Ok(Some(if extra_succ == 0 {
                        base
                    } else {
                        base.add(&Nat::from_u64(extra_succ))
                    }));
                }
                Expr::Const { name, .. } if self.names.get(name) == Some("Nat.zero") => {
                    return Ok(Some(Nat::from_u64(extra_succ)));
                }
                Expr::App { fn_expr, arg_expr } => {
                    let fn_clean = self.strip_mdata(fn_expr)?;
                    if let Expr::Const { name, .. } =
                        self.exprs.get(fn_clean).ok_or(KernelError::InvalidExpr)?
                        && self.names.get(name) == Some("Nat.succ")
                    {
                        extra_succ = extra_succ
                            .checked_add(1)
                            .ok_or(KernelError::StepLimitExceeded)?;
                        cur = arg_expr;
                        continue;
                    }
                    return Ok(None);
                }
                _ => return Ok(None),
            }
        }
    }

    fn mk_bool_const(&mut self, value: bool) -> Result<ExprId, KernelError> {
        let name = if value { "Bool.true" } else { "Bool.false" };
        let id = self.names.intern(name).ok_or(KernelError::ArenaExhausted)?;
        self.exprs
            .const_expr(id, &[])
            .ok_or(KernelError::ArenaExhausted)
    }

    pub(crate) fn expand_nat_lit(
        &mut self,
        lit_id: crate::expr::LitId,
    ) -> Result<Option<ExprId>, KernelError> {
        let nat = self
            .exprs
            .get_nat_lit(lit_id)
            .ok_or(KernelError::InvalidExpr)?;
        if let Some(pred) = nat.pred() {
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
        let char_name = self
            .names
            .intern("Char")
            .ok_or(KernelError::ArenaExhausted)?;
        let char_ty = self
            .exprs
            .const_expr(char_name, &[])
            .ok_or(KernelError::ArenaExhausted)?;
        let char_of_nat_name = self
            .names
            .intern("Char.ofNat")
            .ok_or(KernelError::ArenaExhausted)?;
        let char_of_nat = self
            .exprs
            .const_expr(char_of_nat_name, &[])
            .ok_or(KernelError::ArenaExhausted)?;
        let nil_name = self
            .names
            .intern("List.nil")
            .ok_or(KernelError::ArenaExhausted)?;
        let nil_const = self
            .exprs
            .const_expr(nil_name, &[zero])
            .ok_or(KernelError::ArenaExhausted)?;
        let cons_name = self
            .names
            .intern("List.cons")
            .ok_or(KernelError::ArenaExhausted)?;
        let cons_const = self
            .exprs
            .const_expr(cons_name, &[zero])
            .ok_or(KernelError::ArenaExhausted)?;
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
        if !self.env.contains("String.ofList") {
            return Err(KernelError::UnknownConst {
                name: String::from("String.ofList"),
            });
        }
        let str_ctor_name = self
            .names
            .intern("String.ofList")
            .ok_or(KernelError::ArenaExhausted)?;
        let str_ctor = self
            .exprs
            .const_expr(str_ctor_name, &[])
            .ok_or(KernelError::ArenaExhausted)?;
        self.exprs
            .app(str_ctor, list)
            .ok_or(KernelError::ArenaExhausted)
    }
}
