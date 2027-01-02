use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use super::{Block, Call, Case, Family, FamilyRules, Member, Result, count, require};
use crate::env::Declaration;
use crate::error::KernelError::{ArenaExhausted, InvalidExpr, InvalidInductive};
use crate::expr::{Expr, ExprId};
use crate::infer::TypeChecker;
use crate::subst::{instantiate_level_params, instantiate1};

impl Family {
    fn discover_nested(
        &mut self,
        tc: &mut TypeChecker<'_>,
        block: &Block<'_>,
        root: ExprId,
    ) -> Result<()> {
        let mut todo = vec![root];
        let mut seen = BTreeSet::new();
        while let Some(id) = todo.pop() {
            if !seen.insert(id) {
                continue;
            }
            tc.tick()?;
            let node = tc.exprs.get(id).ok_or(InvalidExpr)?;
            match node {
                Expr::App { .. } => {
                    let mut head = id;
                    let mut args = Vec::new();
                    let mut first = true;
                    loop {
                        if first {
                            first = false;
                        } else {
                            tc.tick()?;
                        }
                        match tc.exprs.get(head).ok_or(InvalidExpr)? {
                            Expr::App { fn_expr, arg_expr } => {
                                args.push(arg_expr);
                                head = fn_expr;
                            }
                            Expr::MData { expr: inner } => head = inner,
                            _ => break,
                        }
                    }
                    args.reverse();
                    let nested_params = if let Some(Expr::Const { name, .. }) = tc.exprs.get(head) {
                        let key = String::from(tc.names.get(name).ok_or(InvalidExpr)?);
                        match tc.env.get(&key) {
                            Some(Declaration::Inductive { num_params, .. }) => Some(*num_params),
                            _ => None,
                        }
                    } else {
                        None
                    };
                    if let Some(num_params) = nested_params {
                        let n = usize::try_from(num_params).map_err(|_| InvalidExpr)?;
                        if let Some(params) = args.get(..n) {
                            let mut mentions = false;
                            for &param in params {
                                if tc.mentions_family(param)? {
                                    mentions = true;
                                    break;
                                }
                            }
                            if mentions {
                                let base = tc.rebuild_app(head, params)?;
                                self.nested_member(tc, block, base)?;
                                continue;
                            }
                        }
                    }
                    for &arg in args.iter().rev() {
                        todo.push(arg);
                    }
                    todo.push(head);
                }
                Expr::Forall { ty, body, .. } | Expr::Lam { ty, body, .. } => {
                    todo.push(body);
                    todo.push(ty);
                }
                Expr::Let { ty, val, body, .. } => {
                    todo.push(body);
                    todo.push(val);
                    todo.push(ty);
                }
                Expr::Proj { struct_expr, .. } | Expr::MData { expr: struct_expr } => {
                    todo.push(struct_expr);
                }
                Expr::Lit(_)
                | Expr::BVar(_)
                | Expr::FVar(_)
                | Expr::Sort(_)
                | Expr::Const { .. } => {}
            }
        }
        Ok(())
    }

    pub(super) fn check_case(
        &mut self,
        tc: &mut TypeChecker<'_>,
        block: &Block<'_>,
        base: ExprId,
        ctor: &Declaration,
    ) -> Result<Case> {
        let Declaration::Constructor {
            header, num_fields, ..
        } = ctor
        else {
            return Err(InvalidExpr);
        };
        let (head, params) = tc.unwind_app(base)?;
        let Some(Expr::Const { levels, .. }) = tc.exprs.get(head) else {
            return Err(InvalidExpr);
        };
        let us = tc.exprs.get_levels(levels).ok_or(InvalidExpr)?.to_vec();
        let constant = tc.mk_const_expr(&header.name, &us)?;
        let app = tc.rebuild_app(constant, &params)?;
        let ids = header
            .level_params
            .iter()
            .map(|s| tc.names.intern(s).ok_or(ArenaExhausted))
            .collect::<Result<Vec<_>>>()?;
        let state = &mut **tc;
        let mut ty = instantiate_level_params(state.levels, state.exprs, header.ty, &ids, &us)?;
        for param in params {
            let pi = tc.whnf(ty)?;
            let Some(Expr::Forall { ty: dom, body, .. }) = tc.exprs.get(pi) else {
                return Err(InvalidInductive("constructor missing parameter"));
            };
            let expected = tc.infer_type(param)?;
            require(
                tc.is_def_eq(dom, expected)?,
                "constructor parameter type mismatch",
            )?;
            ty = instantiate1(tc.exprs, body, param)?;
        }
        let (fields, ret) = tc.telescope(ty, *num_fields)?;
        let (target, result) = tc.split_family_app(ret, self.params.len())?;
        require(
            target == base,
            "wrong constructor result or nonuniform parameters",
        )?;
        let mut calls = Vec::new();
        let mut sorts = Vec::with_capacity(fields.len());
        let mut singleton = true;
        for &field in &fields {
            let domain = tc.infer_type(field)?;
            self.discover_nested(tc, block, domain)?;
            let u = tc.ensure_sort_of(domain)?;
            let proof = tc.levels.is_zero_equiv(u);
            require(
                tc.levels.is_zero_equiv(self.level) || tc.levels.leq(u, self.level),
                "field universe exceeds inductive universe",
            )?;
            singleton &= proof || result.contains(&field);
            sorts.push(u);
            if tc.mentions_family(domain)? {
                calls.push(self.positive_call(tc, block, field, domain)?);
            }
        }
        let value = tc.rebuild_app(app, &fields)?;
        Ok(Case {
            name: header.name.clone(),
            fields,
            sorts,
            result,
            value,
            calls,
            singleton,
        })
    }

    fn positive_call(
        &mut self,
        tc: &mut TypeChecker<'_>,
        block: &Block<'_>,
        field: ExprId,
        domain: ExprId,
    ) -> Result<Call> {
        let mut binders = Vec::new();
        let mut ty = tc.whnf(domain)?;
        while let Some(Expr::Forall { ty: dom, body, .. }) = tc.exprs.get(ty) {
            tc.check_free(dom)?;
            let v = tc.binder_local(dom)?;
            binders.push(v);
            let next = instantiate1(tc.exprs, body, v)?;
            ty = tc.whnf(next)?;
        }
        let (base, mut args) = tc.split_family_app(ty, self.params.len())?;
        let target = if let Some(i) = self.members.iter().position(|m| m.base == base) {
            i
        } else {
            self.nested_member(tc, block, base)?
        };
        require(
            self.members.get(target).ok_or(InvalidExpr)?.indices.len() == args.len(),
            "recursive index count mismatch",
        )?;
        args.push(tc.rebuild_app(field, &binders)?);
        Ok(Call {
            target,
            binders,
            args,
        })
    }

    fn nested_member(
        &mut self,
        tc: &mut TypeChecker<'_>,
        block: &Block<'_>,
        base: ExprId,
    ) -> Result<usize> {
        let (head, params) = tc.unwind_app(base)?;
        let Expr::Const { name, levels } = tc.exprs.get(head).ok_or(InvalidExpr)? else {
            return Err(InvalidExpr);
        };
        let level_args = tc.exprs.get_levels(levels).ok_or(InvalidExpr)?.to_vec();
        let key = String::from(tc.names.get(name).ok_or(InvalidExpr)?);
        let Some(Declaration::Inductive {
            num_params,
            num_indices,
            all,
            ..
        }) = tc.env.get(&key)
        else {
            return Err(InvalidInductive("nonuniform recursive application"));
        };
        let num_params = *num_params;
        let root_indices = *num_indices;
        let member_names = all.clone();
        require(
            count(params.len())? == num_params,
            "nested family parameter mismatch",
        )?;
        let first = String::from(block.all.first().ok_or(InvalidExpr)?);
        let mut target = None;
        for member_name in member_names {
            let num_indices = if member_name == key {
                root_indices
            } else {
                let Some(Declaration::Inductive {
                    num_params: sibling_params,
                    num_indices,
                    ..
                }) = tc.env.get(&member_name)
                else {
                    return Err(InvalidInductive("nested member not inductive"));
                };
                require(
                    *sibling_params == num_params,
                    "nested family parameter mismatch",
                )?;
                *num_indices
            };
            let sibling_head = tc.mk_const_expr(&member_name, &level_args)?;
            let sibling_base = tc.rebuild_app(sibling_head, &params)?;
            if let Some(pos) = self
                .members
                .iter()
                .position(|m| m.name == member_name && m.base == sibling_base)
            {
                if member_name == key {
                    target = Some(pos);
                }
                continue;
            }
            let pos = self.members.len();
            let n = pos.saturating_sub(block.types.len()).saturating_add(1);
            require(
                count(n)? <= block.nested && pos < block.recs.len(),
                "unexpected nested inductive",
            )?;
            let closed = tc.bind(&self.params, sibling_base, true)?;
            require(
                !tc.exprs.has_fvar(closed),
                "nested parameter captures a local field",
            )?;
            let tail = tc.infer_type(sibling_base)?;
            let (indices, sort) = tc.telescope(tail, num_indices)?;
            for &index in &indices {
                let domain = tc.infer_type(index)?;
                tc.check_free(domain)?;
            }
            let Some(Expr::Sort(u)) = tc.exprs.get(sort) else {
                return Err(InvalidExpr);
            };
            require(
                tc.levels.is_equiv(u, self.level),
                "nested universe mismatch",
            )?;
            self.members.push(Member {
                name: member_name.clone(),
                rec: format!("{first}.rec_{n}"),
                base: sibling_base,
                indices,
                cases: Vec::new(),
            });
            if member_name == key {
                target = Some(pos);
            }
        }
        target.ok_or(InvalidInductive("nested member missing"))
    }
}
