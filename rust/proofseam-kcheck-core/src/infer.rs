use alloc::string::String;
use alloc::vec::Vec;
use core::ops::{Deref, DerefMut};

use crate::admission::DeclarationAdmission;
use crate::env::{Declaration, Environment};
use crate::error::KernelError;
use crate::expr::{BinderInfo, ConstArgsId, Expr, ExprArena, ExprId, FVarId, Literal};
use crate::level::{LevelArena, LevelId, NameId, NameTable};
use crate::state::{CacheEvictionPolicy, State};
use crate::subst::{LocalContext, LocalDecl, abstract_fvars, instantiate_rev};

pub struct TypeChecker<'a> {
    state: State<'a>,
}

impl<'a> Deref for TypeChecker<'a> {
    type Target = State<'a>;

    fn deref(&self) -> &Self::Target {
        &self.state
    }
}

impl DerefMut for TypeChecker<'_> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.state
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Mode {
    Check,
    Infer,
}

impl<'a> TypeChecker<'a> {
    #[must_use]
    pub const fn new(
        env: &'a Environment,
        names: &'a mut NameTable,
        levels: &'a mut LevelArena,
        exprs: &'a mut ExprArena,
    ) -> Self {
        Self {
            state: State::new(env, names, levels, exprs),
        }
    }

    pub(crate) fn with_buffer<T>(
        &mut self,
        f: impl FnOnce(&mut Self, &mut Vec<ExprId>) -> Result<T, KernelError>,
    ) -> Result<T, KernelError> {
        let mut buffer = self.buffers.pop().unwrap_or_default();
        let result = f(self, &mut buffer);
        buffer.clear();
        if buffer.capacity() != 0 {
            self.buffers.push(buffer);
        }
        result
    }

    pub(crate) fn scoped<T>(
        &mut self,
        f: impl FnOnce(&mut Self) -> Result<T, KernelError>,
    ) -> Result<T, KernelError> {
        let saved = self.lctx.len();
        let result = f(self);
        self.lctx.truncate(saved);
        result
    }

    #[must_use]
    pub const fn lctx(&self) -> &LocalContext {
        self.state.lctx()
    }

    pub fn lctx_mut(&mut self) -> &mut LocalContext {
        self.state.lctx_mut()
    }

    pub fn evict_caches(&mut self, policy: CacheEvictionPolicy) {
        self.state.evict_caches(policy);
    }

    pub fn check_decl(&mut self, decl: &Declaration) -> Result<(), KernelError> {
        self.admit(decl)
    }

    pub fn infer_type(&mut self, expr: ExprId) -> Result<ExprId, KernelError> {
        self.infer(expr, Mode::Check)
    }

    pub(crate) fn infer_only(&mut self, expr: ExprId) -> Result<ExprId, KernelError> {
        self.infer(expr, Mode::Infer)
    }

    pub(crate) fn infer(&mut self, expr: ExprId, mode: Mode) -> Result<ExprId, KernelError> {
        let key = u64::from(expr.0);
        if let Some(known) = self.checked_types.get(key) {
            return Ok(ExprId(known));
        }
        if mode == Mode::Infer
            && let Some(known) = self.inferred_types.get(key)
        {
            return Ok(ExprId(known));
        }
        self.enter_depth()?;
        let result = self.infer_core(expr, mode);
        self.leave_depth();
        let ty = result?;
        match mode {
            Mode::Check => self.checked_types.insert(key, ty.0),
            Mode::Infer => self.inferred_types.insert(key, ty.0),
        }
        Ok(ty)
    }

    pub(crate) fn infer_core(&mut self, expr: ExprId, mode: Mode) -> Result<ExprId, KernelError> {
        self.tick()?;
        match self.exprs.get(expr).ok_or(KernelError::InvalidExpr)? {
            Expr::BVar(idx) => Err(KernelError::LooseBVar { idx }),
            Expr::FVar(fvar) => self
                .lctx
                .get(fvar)
                .map(LocalDecl::ty)
                .ok_or(KernelError::UnknownFVar { fvar }),
            Expr::Sort(lvl) => {
                let next = self.levels.succ(lvl).ok_or(KernelError::ArenaExhausted)?;
                self.exprs.sort(next).ok_or(KernelError::ArenaExhausted)
            }
            Expr::Const { name, levels } => self.infer_const(expr, name, levels),
            Expr::App { .. } => {
                self.with_app(expr, |tc, head, args| tc.infer_app(head, args, mode))
            }
            Expr::Lam { .. } => self.infer_lam(expr, mode),
            Expr::Forall { .. } => self.infer_forall(expr, mode),
            Expr::Let { .. } => self.infer_let(expr, mode),
            Expr::Lit(Literal::Nat(_)) => {
                if !self.env.primitives.contains("Nat") {
                    return Err(KernelError::UnknownConst {
                        name: String::from("Nat"),
                    });
                }
                self.mk_const_expr("Nat", &[])
            }
            Expr::Lit(Literal::Str(id)) => {
                self.infer_expanded("String", mode, |tc| tc.expand_str_lit(id))
            }
            Expr::Lit(Literal::Bytes(id)) => {
                self.infer_expanded("ByteArray", mode, |tc| tc.expand_bytes_lit(id))
            }
            Expr::Proj {
                type_name,
                idx,
                struct_expr,
            } => self.infer_proj(type_name, idx, struct_expr, mode),
            Expr::MData { expr: inner } => self.infer(inner, mode),
        }
    }

    pub(crate) fn infer_expanded(
        &mut self,
        name: &str,
        mode: Mode,
        expand: impl FnOnce(&mut Self) -> Result<ExprId, KernelError>,
    ) -> Result<ExprId, KernelError> {
        if !matches!(self.env.get(name), Some(Declaration::Inductive { .. })) {
            return Err(KernelError::UnknownConst {
                name: String::from(name),
            });
        }
        let expected = self.mk_const_expr(name, &[])?;
        if mode == Mode::Check {
            let expanded = expand(self)?;
            let actual = self.infer_type(expanded)?;
            if !self.is_def_eq(expected, actual)? {
                return Err(KernelError::TypeMismatch { expected, actual });
            }
        }
        Ok(expected)
    }

    pub(crate) fn infer_const(
        &mut self,
        constant: ExprId,
        name: NameId,
        levels: ConstArgsId,
    ) -> Result<ExprId, KernelError> {
        let env_header = self.decl(name).map(Declaration::header);
        let name_str = self.names.get(name).ok_or(KernelError::InvalidExpr)?;
        let pending;
        let header =
            if let Some(header) = env_header {
                header
            } else {
                pending = self.pending.get(name_str).cloned().ok_or_else(|| {
                    KernelError::UnknownConst {
                        name: String::from(name_str),
                    }
                })?;
                &pending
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
        self.instantiate_params(header.ty, &header.level_params, constant)
    }

    pub(crate) fn infer_app(
        &mut self,
        head: ExprId,
        args: &[ExprId],
        mode: Mode,
    ) -> Result<ExprId, KernelError> {
        let mut fn_ty = self.infer(head, mode)?;
        let mut base = 0_usize;
        for (pos, &arg) in args.iter().enumerate() {
            let Some((dom, body)) = self.next_binder(fn_ty, args, &mut base, pos)? else {
                return Err(KernelError::ExpectedFunction { expr: head });
            };
            if mode == Mode::Check {
                let expected = self.apply_range(dom, args, base, pos)?;
                let actual = self.infer_type(arg)?;
                if !self.is_def_eq(actual, expected)? {
                    return Err(KernelError::TypeMismatch { expected, actual });
                }
            }
            fn_ty = body;
        }
        self.apply_range(fn_ty, args, base, args.len())
    }

    pub(crate) fn apply_range(
        &mut self,
        body: ExprId,
        args: &[ExprId],
        base: usize,
        end: usize,
    ) -> Result<ExprId, KernelError> {
        let applied = args.get(base..end).ok_or(KernelError::InvalidExpr)?;
        Ok(instantiate_rev(self.exprs, body, applied)?)
    }

    pub(crate) fn next_binder(
        &mut self,
        ty: ExprId,
        args: &[ExprId],
        base: &mut usize,
        pos: usize,
    ) -> Result<Option<(ExprId, ExprId)>, KernelError> {
        if let Some(Expr::Forall { ty, body, .. }) = self.exprs.get(ty) {
            return Ok(Some((ty, body)));
        }
        let instance = self.apply_range(ty, args, *base, pos)?;
        let pi = self.whnf(instance)?;
        *base = pos;
        Ok(match self.exprs.get(pi) {
            Some(Expr::Forall { ty, body, .. }) => Some((ty, body)),
            _ => None,
        })
    }

    pub(crate) fn infer_lam(&mut self, expr: ExprId, mode: Mode) -> Result<ExprId, KernelError> {
        let mut fvars: Vec<FVarId> = Vec::new();
        let mut vars: Vec<ExprId> = Vec::new();
        let mut binders: Vec<(NameId, ExprId, BinderInfo)> = Vec::new();
        let body_ty = self.scoped(|tc| {
            let mut cur = expr;
            loop {
                match tc.exprs.get(cur).ok_or(KernelError::InvalidExpr)? {
                    Expr::Lam {
                        name,
                        ty,
                        body,
                        binder_info,
                    } => {
                        let dom = instantiate_rev(tc.exprs, ty, &vars)?;
                        if mode == Mode::Check {
                            tc.ensure_sort_of(dom)?;
                        }
                        fvars.push(tc.open_binder(name, dom, &mut vars)?);
                        binders.push((name, ty, binder_info));
                        cur = body;
                    }
                    Expr::MData { expr: inner } => cur = inner,
                    _ => {
                        let body = instantiate_rev(tc.exprs, cur, &vars)?;
                        return tc.infer(body, mode);
                    }
                }
            }
        })?;
        let mut result = abstract_fvars(self.exprs, body_ty, &fvars)?;
        for &(name, dom, binder_info) in binders.iter().rev() {
            result = self
                .exprs
                .forall(name, dom, result, binder_info)
                .ok_or(KernelError::ArenaExhausted)?;
        }
        Ok(result)
    }

    pub(crate) fn infer_forall(&mut self, expr: ExprId, mode: Mode) -> Result<ExprId, KernelError> {
        let mut domains: Vec<LevelId> = Vec::new();
        let mut result = self.scoped(|tc| {
            let mut vars: Vec<ExprId> = Vec::new();
            let mut cur = expr;
            loop {
                match tc.exprs.get(cur).ok_or(KernelError::InvalidExpr)? {
                    Expr::Forall { name, ty, body, .. } => {
                        let dom = instantiate_rev(tc.exprs, ty, &vars)?;
                        domains.push(tc.sort_of(dom, mode)?);
                        tc.open_binder(name, dom, &mut vars)?;
                        cur = body;
                    }
                    Expr::MData { expr: inner } => cur = inner,
                    _ => {
                        let body = instantiate_rev(tc.exprs, cur, &vars)?;
                        return tc.sort_of(body, mode);
                    }
                }
            }
        })?;
        for &domain in domains.iter().rev() {
            result = self
                .levels
                .mk_imax(domain, result)
                .ok_or(KernelError::ArenaExhausted)?;
        }
        self.exprs.sort(result).ok_or(KernelError::ArenaExhausted)
    }

    pub(crate) fn infer_let(&mut self, expr: ExprId, mode: Mode) -> Result<ExprId, KernelError> {
        self.with_buffer(|tc, values| {
            let mut cur = expr;
            loop {
                match tc.exprs.get(cur).ok_or(KernelError::InvalidExpr)? {
                    Expr::Let { ty, val, body, .. } => {
                        let value = instantiate_rev(tc.exprs, val, values)?;
                        if mode == Mode::Check {
                            let expected = instantiate_rev(tc.exprs, ty, values)?;
                            tc.ensure_sort_of(expected)?;
                            let actual = tc.infer_type(value)?;
                            if !tc.is_def_eq(actual, expected)? {
                                return Err(KernelError::TypeMismatch { expected, actual });
                            }
                        }
                        values.push(value);
                        cur = body;
                    }
                    Expr::MData { expr: inner } => cur = inner,
                    _ => {
                        let body = instantiate_rev(tc.exprs, cur, values)?;
                        return tc.infer(body, mode);
                    }
                }
            }
        })
    }

    pub(crate) fn infer_proj(
        &mut self,
        type_name: NameId,
        idx: u32,
        struct_expr: ExprId,
        mode: Mode,
    ) -> Result<ExprId, KernelError> {
        let struct_ty = self.infer(struct_expr, mode)?;
        let struct_ty = self.whnf(struct_ty)?;
        let guarded = mode == Mode::Check && self.is_prop(struct_ty)?;
        self.projection_type(type_name, idx, struct_expr, struct_ty, guarded)
    }

    pub(crate) fn guard_projection(
        &mut self,
        type_name: NameId,
        idx: u32,
        struct_expr: ExprId,
    ) -> Result<(), KernelError> {
        let Some(Declaration::Inductive { header, .. }) = self.decl(type_name) else {
            return Ok(());
        };
        if self.result_is_nonzero(header.ty) {
            return Ok(());
        }
        let struct_ty = self.infer_only(struct_expr)?;
        let struct_ty = self.whnf(struct_ty)?;
        if self.is_prop(struct_ty)? {
            self.projection_type(type_name, idx, struct_expr, struct_ty, true)?;
        }
        Ok(())
    }

    pub(crate) fn projection_type(
        &mut self,
        type_name: NameId,
        idx: u32,
        struct_expr: ExprId,
        struct_ty: ExprId,
        guarded: bool,
    ) -> Result<ExprId, KernelError> {
        let (mut ty, mut args) = self.projection_telescope(type_name, idx, struct_ty)?;
        let mut fields = 0..=idx;
        let params = args.len();
        let mut base = 0_usize;
        let mut pos = 0_usize;
        loop {
            let Some((dom, body)) = self.next_binder(ty, &args, &mut base, pos)? else {
                return Err(self.invalid_projection(type_name, idx));
            };
            if pos >= params {
                let field = fields.next().ok_or(KernelError::InvalidExpr)?;
                if field == idx || (guarded && self.exprs.has_loose_bvar(body, 0)) {
                    let dom = self.apply_range(dom, &args, base, pos)?;
                    if guarded && !self.is_prop(dom)? {
                        return Err(self.invalid_projection(type_name, idx));
                    }
                    if field == idx {
                        return Ok(dom);
                    }
                }
                args.push(
                    self.exprs
                        .proj(type_name, field, struct_expr)
                        .ok_or(KernelError::ArenaExhausted)?,
                );
            }
            ty = body;
            pos = pos.saturating_add(1);
        }
    }

    pub(crate) fn invalid_projection(&self, type_name: NameId, idx: u32) -> KernelError {
        KernelError::InvalidProjection {
            type_name: String::from(self.names.get(type_name).unwrap_or_default()),
            idx,
        }
    }

    pub(crate) fn projection_telescope(
        &mut self,
        type_name: NameId,
        idx: u32,
        struct_ty: ExprId,
    ) -> Result<(ExprId, Vec<ExprId>), KernelError> {
        let (head, args) = self.unwind_app(struct_ty)?;
        if let Some(Expr::Const { name, levels }) = self.exprs.get(head)
            && name == type_name
            && let Some(Declaration::Inductive {
                num_params,
                num_indices: 0,
                ctors,
                flags,
                ..
            }) = self.decl(name)
            && flags.allows_projections()
            && let [ctor] = ctors.as_slice()
            && usize::try_from(*num_params).is_ok_and(|n| n == args.len())
            && let Some(Declaration::Constructor {
                header, num_fields, ..
            }) = self.env.get(ctor)
            && idx < *num_fields
            && let Some(levels) = self.exprs.get_levels(levels).map(<[_]>::to_vec)
            && levels.len() == header.level_params.len()
        {
            let constant = self.mk_const_expr(ctor, &levels)?;
            let ty = self.instantiate_params(header.ty, &header.level_params, constant)?;
            return Ok((ty, args));
        }
        Err(self.invalid_projection(type_name, idx))
    }

    pub(crate) fn ensure_sort_of(&mut self, expr: ExprId) -> Result<LevelId, KernelError> {
        self.sort_of(expr, Mode::Check)
    }

    pub(crate) fn sort_of(&mut self, expr: ExprId, mode: Mode) -> Result<LevelId, KernelError> {
        let ty = self.infer(expr, mode)?;
        let ty_whnf = self.whnf(ty)?;
        match self.exprs.get(ty_whnf).ok_or(KernelError::InvalidExpr)? {
            Expr::Sort(lvl) => Ok(lvl),
            _ => Err(KernelError::ExpectedSort { expr }),
        }
    }
}
