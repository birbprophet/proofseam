use alloc::vec::Vec;

use crate::env::{Declaration, InductiveFlags};
use crate::error::KernelError;
use crate::expr::{ConstArgsId, Expr, ExprId};
use crate::level::NameId;
use crate::state::State;

impl State<'_> {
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

    pub(crate) fn never_prop(&self, induct: &str) -> bool {
        self.env
            .get(induct)
            .is_some_and(|decl| self.result_is_nonzero(decl.header().ty))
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
}
