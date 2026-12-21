use alloc::vec::Vec;

use crate::check::{KernelError, TypeChecker};
use crate::env::{Declaration, QuotKind};
use crate::expr::{ConstArgsId, Expr, ExprId, Literal};
use crate::level::NameId;
use crate::nat::Nat;
use crate::subst::{LocalDecl, instantiate_level_params, instantiate_rev, instantiate1};

impl TypeChecker<'_> {
    pub fn whnf(&mut self, expr: ExprId) -> Result<ExprId, KernelError> {
        if let Some(&cached) = self.whnf_cache.get(&expr) {
            return Ok(cached);
        }
        self.enter_depth()?;
        let result = self.whnf_loop(expr);
        self.leave_depth();
        let reduced = result?;
        self.whnf_cache.insert(expr, reduced);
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
                    let (head, args) = self.unwind_app(*cur)?;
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
                            *cur = self.rebuild_app(reduced, rest_args)?;
                        }
                        Expr::Const { name, levels } => {
                            if let Some(reduced) = self.reduce_nat(name, &args)? {
                                *cur = reduced;
                                continue;
                            }
                            if let Some(reduced) = self.reduce_quot(name, &args)? {
                                *cur = reduced;
                                continue;
                            }
                            if let Some(reduced) = self.reduce_recursor(name, levels, &args)? {
                                *cur = reduced;
                                continue;
                            }
                            if head_whnf != head {
                                *cur = self.rebuild_app(head_whnf, &args)?;
                            }
                            return Ok(());
                        }
                        _ => {
                            if head_whnf != head {
                                *cur = self.rebuild_app(head_whnf, &args)?;
                            }
                            return Ok(());
                        }
                    }
                }
                _ => return Ok(()),
            }
        }
    }

    pub(crate) fn unwind_app(
        &self,
        mut expr: ExprId,
    ) -> Result<(ExprId, Vec<ExprId>), KernelError> {
        let mut args = Vec::new();
        loop {
            match self.exprs.get(expr).ok_or(KernelError::InvalidExpr)? {
                Expr::App { fn_expr, arg_expr } => {
                    args.push(arg_expr);
                    expr = fn_expr;
                }
                Expr::MData { expr: inner } => {
                    expr = inner;
                }
                _ => break,
            }
        }
        args.reverse();
        Ok((expr, args))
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
        let (head, args) = self.unwind_app(expr)?;
        let node = self.exprs.get(head).ok_or(KernelError::InvalidExpr)?;
        match node {
            Expr::FVar(fvar) => {
                if let Some(LocalDecl::LDecl { val, .. }) = self.lctx.get(fvar) {
                    return Ok(Some(self.rebuild_app(val, &args)?));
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
                Ok(Some(self.rebuild_app(body, &args)?))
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
        let (head, ctor_args) = self.unwind_app(val)?;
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
        let (major_head, major_args) = self.unwind_app(major_whnf)?;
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
        let Some(&elem) = major_args.get(2) else {
            return Ok(None);
        };
        if major_args.len() != 3 {
            return Ok(None);
        }
        let base = self
            .exprs
            .app(fn_arg, elem)
            .ok_or(KernelError::ArenaExhausted)?;
        let extra = args.get(major_idx.saturating_add(1)..).unwrap_or(&[]);
        Ok(Some(self.rebuild_app(base, extra)?))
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
        let lvl_args = self
            .exprs
            .get_levels(levels)
            .ok_or(KernelError::InvalidExpr)?
            .to_vec();
        if lvl_args.len() != header.level_params.len() {
            return Ok(None);
        }
        if *k
            && let [only_rule] = rules.as_slice()
            && only_rule.nfields == 0
        {
            let rhs =
                self.instantiate_header_rhs(&header.level_params, only_rule.rhs, &lvl_args)?;
            let with_prefix = self.rebuild_app(rhs, prefix_args)?;
            return Ok(Some(self.rebuild_app(with_prefix, extra_args)?));
        }
        let Some((ctor_name_str, fields)) = self.extract_major_ctor(major_expr, params_n)? else {
            return Ok(None);
        };
        let Some(rule) = rules.iter().find(|r| r.ctor == ctor_name_str) else {
            return Ok(None);
        };
        let rule_nfields = usize::try_from(rule.nfields).map_err(|_| KernelError::InvalidExpr)?;
        if fields.len() != rule_nfields {
            return Ok(None);
        }
        let rhs = self.instantiate_header_rhs(&header.level_params, rule.rhs, &lvl_args)?;
        let with_prefix = self.rebuild_app(rhs, prefix_args)?;
        let with_fields = self.rebuild_app(with_prefix, &fields)?;
        Ok(Some(self.rebuild_app(with_fields, extra_args)?))
    }

    fn instantiate_header_rhs(
        &mut self,
        level_params: &[alloc::string::String],
        rhs: ExprId,
        lvl_args: &[crate::level::LevelId],
    ) -> Result<ExprId, KernelError> {
        let mut param_ids = Vec::with_capacity(level_params.len());
        for param in level_params {
            param_ids.push(
                self.names
                    .intern(param)
                    .ok_or(KernelError::ArenaExhausted)?,
            );
        }
        Ok(instantiate_level_params(
            self.levels,
            self.exprs,
            rhs,
            &param_ids,
            lvl_args,
        )?)
    }

    fn extract_major_ctor(
        &mut self,
        major_expr: ExprId,
        params_n: usize,
    ) -> Result<Option<(alloc::string::String, Vec<ExprId>)>, KernelError> {
        let major_whnf = self.whnf(major_expr)?;
        match self.exprs.get(major_whnf).ok_or(KernelError::InvalidExpr)? {
            Expr::Lit(Literal::Nat(lit_id)) => {
                let nat = self
                    .exprs
                    .get_nat_lit(lit_id)
                    .ok_or(KernelError::InvalidExpr)?
                    .clone();
                if let Some(pred) = nat.pred() {
                    let pred_expr = self
                        .exprs
                        .nat_lit(pred)
                        .ok_or(KernelError::ArenaExhausted)?;
                    Ok(Some((
                        alloc::string::String::from("Nat.succ"),
                        alloc::vec![pred_expr],
                    )))
                } else {
                    Ok(Some((alloc::string::String::from("Nat.zero"), Vec::new())))
                }
            }
            Expr::Lit(Literal::Str(lit_id)) => {
                let expanded = self.expand_str_lit(lit_id)?;
                let reduced = self.whnf(expanded)?;
                let (mhead, margs) = self.unwind_app(reduced)?;
                let Expr::Const { name: cname, .. } =
                    self.exprs.get(mhead).ok_or(KernelError::InvalidExpr)?
                else {
                    return Ok(None);
                };
                let Some(cstr) = self.names.get(cname) else {
                    return Ok(None);
                };
                let field_slice = margs.get(params_n..).unwrap_or(&[]).to_vec();
                Ok(Some((alloc::string::String::from(cstr), field_slice)))
            }
            _ => {
                let (mhead, margs) = self.unwind_app(major_whnf)?;
                let Expr::Const { name: cname, .. } =
                    self.exprs.get(mhead).ok_or(KernelError::InvalidExpr)?
                else {
                    return Ok(None);
                };
                let Some(cstr) = self.names.get(cname) else {
                    return Ok(None);
                };
                let Some(Declaration::Constructor {
                    num_params: c_params,
                    num_fields: c_fields,
                    ..
                }) = self.env.get(cstr)
                else {
                    return Ok(None);
                };
                let c_params_n =
                    usize::try_from(*c_params).map_err(|_| KernelError::InvalidExpr)?;
                let c_fields_n =
                    usize::try_from(*c_fields).map_err(|_| KernelError::InvalidExpr)?;
                if margs.len() != c_params_n.saturating_add(c_fields_n) {
                    return Ok(None);
                }
                let field_slice = margs.get(c_params_n..).unwrap_or(&[]).to_vec();
                Ok(Some((alloc::string::String::from(cstr), field_slice)))
            }
        }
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
            .ok_or(KernelError::InvalidExpr)?
            .clone();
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
        let ctor_name = if self.env.contains("String.ofList") {
            "String.ofList"
        } else {
            "String.mk"
        };
        let str_ctor_name = self
            .names
            .intern(ctor_name)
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
