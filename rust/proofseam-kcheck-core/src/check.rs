use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

use crate::env::{Declaration, EnvError, Environment, QuotKind, Safety};
use crate::expr::{BinderInfo, Expr, ExprArena, ExprId, FVarId, Literal};
use crate::level::{LevelArena, LevelId, NameId, NameTable};
use crate::policy::PolicyError;
use crate::subst::{
    LocalContext, SubstError, abstract_fvars, abstract1, check_expr_level_params,
    instantiate_level_params, instantiate_rev, instantiate1,
};

pub const DEFAULT_MAX_STEPS: u32 = 1_000_000;
pub const DEFAULT_MAX_DEPTH: u32 = 512;

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum KernelError {
    Env(EnvError),
    Subst(SubstError),
    Policy(PolicyError),
    LooseBVar {
        idx: u32,
    },
    UnknownFVar {
        fvar: FVarId,
    },
    UnknownConst {
        name: String,
    },
    LevelParamCountMismatch {
        name: String,
        expected: usize,
        got: usize,
    },
    UndeclaredLevelParam {
        decl: String,
    },
    OpenExpression {
        decl: String,
    },
    ExpectedSort {
        expr: ExprId,
    },
    ExpectedFunction {
        expr: ExprId,
    },
    TypeMismatch {
        expected: ExprId,
        actual: ExprId,
    },
    TheoremNotProp {
        decl: String,
    },
    UnsafeDeclaration {
        decl: String,
    },
    InvalidProjection {
        type_name: String,
        idx: u32,
    },
    InvalidInductive(&'static str),
    InvalidQuot {
        decl: String,
    },
    StepLimitExceeded,
    DepthLimitExceeded,
    ArenaExhausted,
    InvalidExpr,
}

impl From<EnvError> for KernelError {
    fn from(value: EnvError) -> Self {
        match value {
            EnvError::PolicyViolation(err) => Self::Policy(err),
            other => Self::Env(other),
        }
    }
}

impl From<SubstError> for KernelError {
    fn from(value: SubstError) -> Self {
        Self::Subst(value)
    }
}

impl From<PolicyError> for KernelError {
    fn from(value: PolicyError) -> Self {
        Self::Policy(value)
    }
}

impl fmt::Display for KernelError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Env(err) => fmt::Display::fmt(err, f),
            Self::Subst(err) => fmt::Display::fmt(err, f),
            Self::Policy(err) => fmt::Display::fmt(err, f),
            Self::LooseBVar { idx } => write!(f, "loose bound variable #{idx}"),
            Self::UnknownFVar { fvar } => write!(f, "unknown free variable #{}", fvar.0),
            Self::UnknownConst { name } => write!(f, "unknown constant: {name}"),
            Self::LevelParamCountMismatch {
                name,
                expected,
                got,
            } => write!(
                f,
                "universe level argument count mismatch for {name}: expected {expected}, got {got}"
            ),
            Self::UndeclaredLevelParam { decl } => {
                write!(f, "undeclared universe parameter in declaration {decl}")
            }
            Self::OpenExpression { decl } => {
                write!(f, "open expression with loose bound variables in {decl}")
            }
            Self::ExpectedSort { expr } => write!(f, "expected Sort for expression #{}", expr.0),
            Self::ExpectedFunction { expr } => {
                write!(f, "expected function type for expression #{}", expr.0)
            }
            Self::TypeMismatch { expected, actual } => write!(
                f,
                "type mismatch: expected expr #{}, got expr #{}",
                expected.0, actual.0
            ),
            Self::TheoremNotProp { decl } => {
                write!(f, "theorem {decl} must have type in Prop (Sort 0)")
            }
            Self::UnsafeDeclaration { decl } => {
                write!(f, "unsafe or non-safe declaration rejected: {decl}")
            }
            Self::InvalidProjection { type_name, idx } => {
                write!(f, "invalid projection {type_name}.{idx}")
            }
            Self::InvalidInductive(reason) => write!(f, "invalid inductive block: {reason}"),
            Self::InvalidQuot { decl } => write!(f, "invalid quotient declaration: {decl}"),
            Self::StepLimitExceeded => f.write_str("kernel reduction step limit exceeded"),
            Self::DepthLimitExceeded => f.write_str("kernel recursion depth limit exceeded"),
            Self::ArenaExhausted => f.write_str("arena capacity exhausted"),
            Self::InvalidExpr => f.write_str("invalid expression id"),
        }
    }
}

impl core::error::Error for KernelError {}

pub struct TypeChecker<'a> {
    pub(crate) env: &'a Environment,
    pub(crate) names: &'a mut NameTable,
    pub(crate) levels: &'a mut LevelArena,
    pub(crate) exprs: &'a mut ExprArena,
    pub(crate) lctx: LocalContext,
    pub(crate) pending: BTreeMap<String, crate::env::DeclarationHeader>,
    pub(crate) whnf_cache: BTreeMap<ExprId, ExprId>,
    pub(crate) infer_cache: BTreeMap<ExprId, ExprId>,
    pub(crate) eq_cache: BTreeSet<(ExprId, ExprId)>,
    buffers: Vec<Vec<ExprId>>,
    pub(crate) rec_instances: BTreeMap<(NameId, crate::expr::ConstArgsId, ExprId), ExprId>,
    pub(crate) checking_decl: bool,
    pub(crate) steps: u32,
    pub(crate) max_steps: u32,
    pub(crate) depth: u32,
    pub(crate) max_depth: u32,
}

impl<'a> TypeChecker<'a> {
    #[must_use]
    pub const fn new(
        env: &'a Environment,
        names: &'a mut NameTable,
        levels: &'a mut LevelArena,
        exprs: &'a mut ExprArena,
    ) -> Self {
        Self::with_limits(
            env,
            names,
            levels,
            exprs,
            DEFAULT_MAX_STEPS,
            DEFAULT_MAX_DEPTH,
        )
    }

    #[must_use]
    pub const fn with_limits(
        env: &'a Environment,
        names: &'a mut NameTable,
        levels: &'a mut LevelArena,
        exprs: &'a mut ExprArena,
        max_steps: u32,
        max_depth: u32,
    ) -> Self {
        Self {
            env,
            names,
            levels,
            exprs,
            lctx: LocalContext::new(),
            pending: BTreeMap::new(),
            whnf_cache: BTreeMap::new(),
            infer_cache: BTreeMap::new(),
            eq_cache: BTreeSet::new(),
            buffers: Vec::new(),
            rec_instances: BTreeMap::new(),
            checking_decl: false,
            steps: 0,
            max_steps,
            depth: 0,
            max_depth,
        }
    }

    #[must_use]
    pub const fn lctx(&self) -> &LocalContext {
        &self.lctx
    }

    pub const fn lctx_mut(&mut self) -> &mut LocalContext {
        &mut self.lctx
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

    pub(crate) const fn tick(&mut self) -> Result<(), KernelError> {
        if self.steps >= self.max_steps {
            return Err(KernelError::StepLimitExceeded);
        }
        self.steps = self.steps.saturating_add(1);
        Ok(())
    }

    pub(crate) const fn enter_depth(&mut self) -> Result<(), KernelError> {
        if self.depth >= self.max_depth {
            return Err(KernelError::DepthLimitExceeded);
        }
        self.depth = self.depth.saturating_add(1);
        Ok(())
    }

    pub(crate) const fn leave_depth(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    pub fn infer_type(&mut self, expr: ExprId) -> Result<ExprId, KernelError> {
        if !self.exprs.has_fvar(expr)
            && let Some(&cached) = self.infer_cache.get(&expr)
        {
            return Ok(cached);
        }
        self.enter_depth()?;
        let res = self.infer_type_core(expr);
        self.leave_depth();
        let ty = res?;
        if !self.exprs.has_fvar(expr) && !self.exprs.has_fvar(ty) {
            self.infer_cache.insert(expr, ty);
        }
        Ok(ty)
    }

    fn infer_type_core(&mut self, expr: ExprId) -> Result<ExprId, KernelError> {
        self.tick()?;
        let node = self.exprs.get(expr).ok_or(KernelError::InvalidExpr)?;
        match node {
            Expr::BVar(idx) => Err(KernelError::LooseBVar { idx }),
            Expr::FVar(fvar) => self
                .lctx
                .get(fvar)
                .map(crate::subst::LocalDecl::ty)
                .ok_or(KernelError::UnknownFVar { fvar }),
            Expr::Sort(lvl) => {
                let next = self.levels.succ(lvl).ok_or(KernelError::ArenaExhausted)?;
                self.exprs.sort(next).ok_or(KernelError::ArenaExhausted)
            }
            Expr::Const { name, levels } => self.infer_const(name, levels),
            Expr::App { fn_expr, arg_expr } => self.infer_app(fn_expr, arg_expr),
            Expr::Lam { .. } => self.infer_lam(expr),
            Expr::Forall { .. } => self.infer_forall(expr),
            Expr::Let { .. } => self.infer_let(expr),
            Expr::Lit(Literal::Nat(_)) => {
                if !self.env.primitives.contains("Nat") {
                    return Err(KernelError::UnknownConst {
                        name: String::from("Nat"),
                    });
                }
                self.mk_const_expr("Nat", &[])
            }
            Expr::Lit(Literal::Str(id)) => {
                if !matches!(self.env.get("String"), Some(Declaration::Inductive { .. })) {
                    return Err(KernelError::UnknownConst {
                        name: String::from("String"),
                    });
                }
                let expected = self.mk_const_expr("String", &[])?;
                let expanded = self.expand_str_lit(id)?;
                let actual = self.infer_type(expanded)?;
                if !self.is_def_eq(expected, actual)? {
                    return Err(KernelError::TypeMismatch { expected, actual });
                }
                Ok(expected)
            }
            Expr::Proj {
                type_name,
                idx,
                struct_expr,
            } => self.infer_proj(type_name, idx, struct_expr),
            Expr::MData { expr: inner } => self.infer_type(inner),
        }
    }

    fn infer_const(
        &mut self,
        name: NameId,
        levels: crate::expr::ConstArgsId,
    ) -> Result<ExprId, KernelError> {
        let name_str = self.names.get(name).ok_or(KernelError::InvalidExpr)?;
        let header = self
            .env
            .get(name_str)
            .map(Declaration::header)
            .or_else(|| self.pending.get(name_str))
            .ok_or_else(|| KernelError::UnknownConst {
                name: String::from(name_str),
            })?;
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
            param_ids.push(
                self.names
                    .intern(param)
                    .ok_or(KernelError::ArenaExhausted)?,
            );
        }
        Ok(instantiate_level_params(
            self.levels,
            self.exprs,
            header.ty,
            &param_ids,
            &lvl_args,
        )?)
    }

    fn infer_app(&mut self, fn_expr: ExprId, arg_expr: ExprId) -> Result<ExprId, KernelError> {
        let fn_ty = self.infer_type(fn_expr)?;
        let fn_ty_whnf = self.whnf(fn_ty)?;
        let Expr::Forall {
            ty: dom_ty,
            body: cod_body,
            ..
        } = self.exprs.get(fn_ty_whnf).ok_or(KernelError::InvalidExpr)?
        else {
            return Err(KernelError::ExpectedFunction { expr: fn_expr });
        };
        let arg_ty = self.infer_type(arg_expr)?;
        if !self.is_def_eq(arg_ty, dom_ty)? {
            return Err(KernelError::TypeMismatch {
                expected: dom_ty,
                actual: arg_ty,
            });
        }
        Ok(instantiate1(self.exprs, cod_body, arg_expr)?)
    }

    fn infer_lam(&mut self, expr: ExprId) -> Result<ExprId, KernelError> {
        let saved_len = self.lctx.len();
        let mut fvars: Vec<FVarId> = Vec::new();
        let mut fvar_exprs: Vec<ExprId> = Vec::new();
        let mut binders: Vec<(NameId, ExprId, BinderInfo)> = Vec::new();
        let mut cur = expr;
        let body_ty_res = loop {
            match self.exprs.get(cur).ok_or(KernelError::InvalidExpr)? {
                Expr::Lam {
                    name,
                    ty,
                    body,
                    binder_info,
                } => {
                    let ty_inst = match instantiate_rev(self.exprs, ty, &fvar_exprs) {
                        Ok(id) => id,
                        Err(err) => break Err(KernelError::Subst(err)),
                    };
                    if let Err(err) = self.ensure_sort_of(ty_inst) {
                        break Err(err);
                    }
                    let Some(fvar) = self.lctx.push_cdecl(name, ty_inst, binder_info) else {
                        break Err(KernelError::ArenaExhausted);
                    };
                    let Some(fvar_expr) = self.exprs.fvar(fvar) else {
                        break Err(KernelError::ArenaExhausted);
                    };
                    fvars.push(fvar);
                    fvar_exprs.push(fvar_expr);
                    binders.push((name, ty_inst, binder_info));
                    cur = body;
                }
                Expr::MData { expr: inner } => cur = inner,
                _ => {
                    let body_inst = match instantiate_rev(self.exprs, cur, &fvar_exprs) {
                        Ok(id) => id,
                        Err(err) => break Err(KernelError::Subst(err)),
                    };
                    break self.infer_type(body_inst);
                }
            }
        };
        self.lctx.truncate(saved_len);
        let body_ty = body_ty_res?;
        let mut acc = abstract_fvars(self.exprs, body_ty, &fvars)?;
        let mut idx = binders.len();
        while idx > 0 {
            idx = idx.saturating_sub(1);
            let &(name, ty_inst, binder_info) = binders.get(idx).ok_or(KernelError::InvalidExpr)?;
            let prefix_fvars = fvars.get(..idx).unwrap_or(&[]);
            let dom = abstract_fvars(self.exprs, ty_inst, prefix_fvars)?;
            acc = self
                .exprs
                .forall(name, dom, acc, binder_info)
                .ok_or(KernelError::ArenaExhausted)?;
        }
        Ok(acc)
    }

    fn infer_forall(&mut self, expr: ExprId) -> Result<ExprId, KernelError> {
        let saved_len = self.lctx.len();
        let mut dom_levels: Vec<LevelId> = Vec::new();
        let mut fvar_exprs: Vec<ExprId> = Vec::new();
        let mut cur = expr;
        let body_level_res = loop {
            match self.exprs.get(cur).ok_or(KernelError::InvalidExpr)? {
                Expr::Forall {
                    name,
                    ty,
                    body,
                    binder_info,
                } => {
                    let ty_inst = match instantiate_rev(self.exprs, ty, &fvar_exprs) {
                        Ok(id) => id,
                        Err(err) => break Err(KernelError::Subst(err)),
                    };
                    let u = match self.ensure_sort_of(ty_inst) {
                        Ok(lvl) => lvl,
                        Err(err) => break Err(err),
                    };
                    dom_levels.push(u);
                    let Some(fvar) = self.lctx.push_cdecl(name, ty_inst, binder_info) else {
                        break Err(KernelError::ArenaExhausted);
                    };
                    let Some(fvar_expr) = self.exprs.fvar(fvar) else {
                        break Err(KernelError::ArenaExhausted);
                    };
                    fvar_exprs.push(fvar_expr);
                    cur = body;
                }
                Expr::MData { expr: inner } => cur = inner,
                _ => {
                    let body_inst = match instantiate_rev(self.exprs, cur, &fvar_exprs) {
                        Ok(id) => id,
                        Err(err) => break Err(KernelError::Subst(err)),
                    };
                    break self.ensure_sort_of(body_inst);
                }
            }
        };
        self.lctx.truncate(saved_len);
        let mut result_level = body_level_res?;
        for &u in dom_levels.iter().rev() {
            result_level = self
                .levels
                .mk_imax(u, result_level)
                .ok_or(KernelError::ArenaExhausted)?;
        }
        self.exprs
            .sort(result_level)
            .ok_or(KernelError::ArenaExhausted)
    }

    fn infer_let(&mut self, expr: ExprId) -> Result<ExprId, KernelError> {
        let saved_len = self.lctx.len();
        let mut fvars: Vec<FVarId> = Vec::new();
        let mut fvar_exprs: Vec<ExprId> = Vec::new();
        let mut vals: Vec<ExprId> = Vec::new();
        let mut cur = expr;
        let body_ty_res = loop {
            match self.exprs.get(cur).ok_or(KernelError::InvalidExpr)? {
                Expr::Let {
                    name,
                    ty,
                    val,
                    body,
                    non_dep,
                } => {
                    let ty_inst = match instantiate_rev(self.exprs, ty, &fvar_exprs) {
                        Ok(id) => id,
                        Err(err) => break Err(KernelError::Subst(err)),
                    };
                    if let Err(err) = self.ensure_sort_of(ty_inst) {
                        break Err(err);
                    }
                    let val_inst = match instantiate_rev(self.exprs, val, &fvar_exprs) {
                        Ok(id) => id,
                        Err(err) => break Err(KernelError::Subst(err)),
                    };
                    let val_ty = match self.infer_type(val_inst) {
                        Ok(id) => id,
                        Err(err) => break Err(err),
                    };
                    match self.is_def_eq(val_ty, ty_inst) {
                        Ok(true) => {}
                        Ok(false) => {
                            break Err(KernelError::TypeMismatch {
                                expected: ty_inst,
                                actual: val_ty,
                            });
                        }
                        Err(err) => break Err(err),
                    }
                    let Some(fvar) = self.lctx.push_ldecl(name, ty_inst, val_inst, non_dep) else {
                        break Err(KernelError::ArenaExhausted);
                    };
                    let Some(fvar_expr) = self.exprs.fvar(fvar) else {
                        break Err(KernelError::ArenaExhausted);
                    };
                    fvars.push(fvar);
                    fvar_exprs.push(fvar_expr);
                    vals.push(val_inst);
                    cur = body;
                }
                Expr::MData { expr: inner } => cur = inner,
                _ => {
                    let body_inst = match instantiate_rev(self.exprs, cur, &fvar_exprs) {
                        Ok(id) => id,
                        Err(err) => break Err(KernelError::Subst(err)),
                    };
                    break self.infer_type(body_inst);
                }
            }
        };
        self.lctx.truncate(saved_len);
        let mut acc = body_ty_res?;
        let mut idx = fvars.len();
        while idx > 0 {
            idx = idx.saturating_sub(1);
            let fvar = *fvars.get(idx).ok_or(KernelError::InvalidExpr)?;
            let val = *vals.get(idx).ok_or(KernelError::InvalidExpr)?;
            let abstracted = abstract1(self.exprs, acc, fvar)?;
            acc = instantiate1(self.exprs, abstracted, val)?;
        }
        Ok(acc)
    }

    pub(crate) fn infer_proj(
        &mut self,
        type_name: NameId,
        idx: u32,
        struct_expr: ExprId,
    ) -> Result<ExprId, KernelError> {
        let type_str = String::from(self.names.get(type_name).ok_or(KernelError::InvalidExpr)?);
        let struct_ty = self.infer_type(struct_expr)?;
        let struct_ty_whnf = self.whnf(struct_ty)?;
        let (ctor_ty, ind_args) = self.resolve_proj_ctor_ty(&type_str, idx, struct_ty_whnf)?;
        let mut cur_ty = self.apply_proj_params(ctor_ty, &ind_args, &type_str, idx)?;
        let struct_is_prop = self.is_prop(struct_ty_whnf)?;
        for field_idx in 0..idx {
            cur_ty = self.whnf(cur_ty)?;
            let Expr::Forall {
                ty: field_ty, body, ..
            } = self.exprs.get(cur_ty).ok_or(KernelError::InvalidExpr)?
            else {
                return Err(KernelError::InvalidProjection {
                    type_name: type_str,
                    idx,
                });
            };
            if self.exprs.has_loose_bvar(body, 0) {
                if struct_is_prop && !self.is_prop(field_ty)? {
                    return Err(KernelError::InvalidProjection {
                        type_name: type_str,
                        idx,
                    });
                }
                let prev_proj = self
                    .exprs
                    .proj(type_name, field_idx, struct_expr)
                    .ok_or(KernelError::ArenaExhausted)?;
                cur_ty = instantiate1(self.exprs, body, prev_proj)?;
            } else {
                cur_ty = instantiate1(self.exprs, body, struct_expr)?;
            }
        }
        cur_ty = self.whnf(cur_ty)?;
        let Expr::Forall { ty: target_ty, .. } =
            self.exprs.get(cur_ty).ok_or(KernelError::InvalidExpr)?
        else {
            return Err(KernelError::InvalidProjection {
                type_name: type_str,
                idx,
            });
        };
        if struct_is_prop && !self.is_prop(target_ty)? {
            return Err(KernelError::InvalidProjection {
                type_name: type_str,
                idx,
            });
        }
        Ok(target_ty)
    }

    fn resolve_proj_ctor_ty(
        &mut self,
        type_str: &str,
        idx: u32,
        struct_ty_whnf: ExprId,
    ) -> Result<(ExprId, Vec<ExprId>), KernelError> {
        let invalid = || KernelError::InvalidProjection {
            type_name: String::from(type_str),
            idx,
        };
        let (ind_head, ind_args) = self.unwind_app(struct_ty_whnf)?;
        let Expr::Const {
            name: ind_name,
            levels: ind_levels_id,
        } = self.exprs.get(ind_head).ok_or(KernelError::InvalidExpr)?
        else {
            return Err(invalid());
        };
        if self.names.get(ind_name) != Some(type_str) {
            return Err(invalid());
        }
        let Some(Declaration::Inductive {
            num_params,
            num_indices,
            ctors,
            ..
        }) = self.env.get(type_str)
        else {
            return Err(invalid());
        };
        let num_params_usize =
            usize::try_from(*num_params).map_err(|_| KernelError::InvalidExpr)?;
        if *num_indices != 0 || ctors.len() != 1 || ind_args.len() != num_params_usize {
            return Err(invalid());
        }
        let ctor_name = ctors.first().ok_or_else(invalid)?;
        let Some(Declaration::Constructor {
            header: ctor_header,
            num_fields,
            ..
        }) = self.env.get(ctor_name.as_str())
        else {
            return Err(invalid());
        };
        if idx >= *num_fields {
            return Err(invalid());
        }
        let ind_levels = self
            .exprs
            .get_levels(ind_levels_id)
            .ok_or(KernelError::InvalidExpr)?
            .to_vec();
        if ind_levels.len() != ctor_header.level_params.len() {
            return Err(invalid());
        }
        let mut param_ids = Vec::with_capacity(ctor_header.level_params.len());
        for p in &ctor_header.level_params {
            param_ids.push(self.names.intern(p).ok_or(KernelError::ArenaExhausted)?);
        }
        let ctor_ty = instantiate_level_params(
            self.levels,
            self.exprs,
            ctor_header.ty,
            &param_ids,
            &ind_levels,
        )?;
        Ok((ctor_ty, ind_args))
    }

    fn apply_proj_params(
        &mut self,
        mut ctor_ty: ExprId,
        ind_args: &[ExprId],
        type_str: &str,
        idx: u32,
    ) -> Result<ExprId, KernelError> {
        for &param_arg in ind_args {
            ctor_ty = self.whnf(ctor_ty)?;
            let Expr::Forall { body, .. } =
                self.exprs.get(ctor_ty).ok_or(KernelError::InvalidExpr)?
            else {
                return Err(KernelError::InvalidProjection {
                    type_name: String::from(type_str),
                    idx,
                });
            };
            ctor_ty = instantiate1(self.exprs, body, param_arg)?;
        }
        Ok(ctor_ty)
    }

    pub(crate) fn ensure_sort_of(&mut self, expr: ExprId) -> Result<LevelId, KernelError> {
        let ty = self.infer_type(expr)?;
        let ty_whnf = self.whnf(ty)?;
        match self.exprs.get(ty_whnf).ok_or(KernelError::InvalidExpr)? {
            Expr::Sort(lvl) => Ok(lvl),
            _ => Err(KernelError::ExpectedSort { expr }),
        }
    }

    pub fn check_decl(&mut self, decl: &Declaration) -> Result<(), KernelError> {
        let header = decl.header();
        let declared_param_ids = self.validate_decl_header(header)?;
        match decl {
            Declaration::Axiom { is_unsafe, .. } => {
                ensure_safe(!*is_unsafe, &header.name)?;
                self.env.policy().check_axiom(&header.name)?;
                let _ = self.ensure_sort_of(header.ty)?;
                Ok(())
            }
            Declaration::Definition { value, safety, .. } => {
                ensure_safe(*safety == Safety::Safe, &header.name)?;
                let _ = self.ensure_sort_of(header.ty)?;
                self.check_value(&header.name, *value, header.ty, &declared_param_ids)
            }
            Declaration::Theorem { value, .. } => {
                let ty_level = self.ensure_sort_of(header.ty)?;
                if !self.levels.is_zero_equiv(ty_level) {
                    return Err(KernelError::TheoremNotProp {
                        decl: header.name.clone(),
                    });
                }
                self.check_value(&header.name, *value, header.ty, &declared_param_ids)
            }
            Declaration::Opaque {
                value, is_unsafe, ..
            } => {
                ensure_safe(!*is_unsafe, &header.name)?;
                let _ = self.ensure_sort_of(header.ty)?;
                self.check_value(&header.name, *value, header.ty, &declared_param_ids)
            }
            Declaration::Quot { kind, .. } => {
                let _ = self.ensure_sort_of(header.ty)?;
                self.check_quot(header.name.as_str(), *kind, header.ty, &declared_param_ids)
            }
            Declaration::Inductive { .. }
            | Declaration::Constructor { .. }
            | Declaration::Recursor { .. } => {
                Err(KernelError::InvalidInductive("expected a complete family"))
            }
        }
    }

    pub(crate) fn validate_decl_header(
        &mut self,
        header: &crate::env::DeclarationHeader,
    ) -> Result<Vec<NameId>, KernelError> {
        self.checking_decl = true;
        if header.name.is_empty() {
            return Err(KernelError::Env(EnvError::EmptyName));
        }
        if self.env.contains(&header.name) {
            return Err(KernelError::Env(EnvError::DuplicateDeclaration {
                name: header.name.clone(),
            }));
        }
        let mut seen_params = BTreeSet::new();
        let mut declared_param_ids = Vec::with_capacity(header.level_params.len());
        for param in &header.level_params {
            if param.is_empty() {
                return Err(KernelError::Env(EnvError::EmptyLevelParam {
                    decl: header.name.clone(),
                }));
            }
            if !seen_params.insert(param.as_str()) {
                return Err(KernelError::Env(EnvError::DuplicateLevelParam {
                    decl: header.name.clone(),
                    param: param.clone(),
                }));
            }
            let pid = self
                .names
                .intern(param)
                .ok_or(KernelError::ArenaExhausted)?;
            declared_param_ids.push(pid);
        }
        if !self.exprs.is_closed(header.ty) || self.exprs.has_fvar(header.ty) {
            return Err(KernelError::OpenExpression {
                decl: header.name.clone(),
            });
        }
        if !check_expr_level_params(self.levels, self.exprs, header.ty, &declared_param_ids)? {
            return Err(KernelError::UndeclaredLevelParam {
                decl: header.name.clone(),
            });
        }
        Ok(declared_param_ids)
    }

    pub(crate) fn check_recursor_rules(
        &self,
        decl_name: &str,
        rules: &[crate::env::RecursorRule],
        declared_param_ids: &[NameId],
    ) -> Result<(), KernelError> {
        for rule in rules {
            if !self.exprs.is_closed(rule.rhs) || self.exprs.has_fvar(rule.rhs) {
                return Err(KernelError::OpenExpression {
                    decl: String::from(decl_name),
                });
            }
            if !check_expr_level_params(self.levels, self.exprs, rule.rhs, declared_param_ids)? {
                return Err(KernelError::UndeclaredLevelParam {
                    decl: String::from(decl_name),
                });
            }
        }
        Ok(())
    }

    fn check_value(
        &mut self,
        decl_name: &str,
        value: ExprId,
        expected_ty: ExprId,
        declared_params: &[NameId],
    ) -> Result<(), KernelError> {
        if !self.exprs.is_closed(value) || self.exprs.has_fvar(value) {
            return Err(KernelError::OpenExpression {
                decl: String::from(decl_name),
            });
        }
        if !check_expr_level_params(self.levels, self.exprs, value, declared_params)? {
            return Err(KernelError::UndeclaredLevelParam {
                decl: String::from(decl_name),
            });
        }
        let actual_ty = self.infer_type(value)?;
        if !self.is_def_eq(actual_ty, expected_ty)? {
            return Err(KernelError::TypeMismatch {
                expected: expected_ty,
                actual: actual_ty,
            });
        }
        Ok(())
    }

    fn check_quot(
        &mut self,
        name: &str,
        kind: QuotKind,
        ty: ExprId,
        params: &[NameId],
    ) -> Result<(), KernelError> {
        let invalid = || KernelError::InvalidQuot {
            decl: String::from(name),
        };
        let expected_ty = match kind {
            QuotKind::Type => {
                if name != "Quot" || params.len() != 1 {
                    return Err(invalid());
                }
                let u_param = *params.first().ok_or_else(invalid)?;
                let u = self
                    .levels
                    .param(u_param)
                    .ok_or(KernelError::ArenaExhausted)?;
                self.mk_quot_type_sig(u)?
            }
            QuotKind::Ctor => {
                if name != "Quot.mk"
                    || params.len() != 1
                    || !self.env.has_quot("Quot", QuotKind::Type)
                {
                    return Err(invalid());
                }
                let u_param = *params.first().ok_or_else(invalid)?;
                let u = self
                    .levels
                    .param(u_param)
                    .ok_or(KernelError::ArenaExhausted)?;
                self.mk_quot_ctor_sig(u)?
            }
            QuotKind::Lift => {
                if name != "Quot.lift"
                    || params.len() != 2
                    || !self.env.has_quot("Quot", QuotKind::Type)
                    || !self.env.has_quot("Quot.mk", QuotKind::Ctor)
                    || !self.env.primitives.contains("Eq")
                {
                    return Err(invalid());
                }
                let u_param = *params.first().ok_or_else(invalid)?;
                let v_param = *params.get(1).ok_or_else(invalid)?;
                let u = self
                    .levels
                    .param(u_param)
                    .ok_or(KernelError::ArenaExhausted)?;
                let v = self
                    .levels
                    .param(v_param)
                    .ok_or(KernelError::ArenaExhausted)?;
                self.mk_quot_lift_sig(u, v)?
            }
            QuotKind::Ind => {
                if name != "Quot.ind"
                    || params.len() != 1
                    || !self.env.has_quot("Quot", QuotKind::Type)
                    || !self.env.has_quot("Quot.mk", QuotKind::Ctor)
                {
                    return Err(invalid());
                }
                let u_param = *params.first().ok_or_else(invalid)?;
                let u = self
                    .levels
                    .param(u_param)
                    .ok_or(KernelError::ArenaExhausted)?;
                self.mk_quot_ind_sig(u)?
            }
        };
        if !self.is_def_eq(ty, expected_ty)? {
            return Err(invalid());
        }
        Ok(())
    }

    fn mk_quot_type_sig(&mut self, u: LevelId) -> Result<ExprId, KernelError> {
        let anon = NameId(0);
        let sort_u = self.exprs.sort(u).ok_or(KernelError::ArenaExhausted)?;
        let prop = self
            .exprs
            .sort(self.levels.zero())
            .ok_or(KernelError::ArenaExhausted)?;
        let b0 = self.exprs.bvar(0).ok_or(KernelError::ArenaExhausted)?;
        let b1 = self.exprs.bvar(1).ok_or(KernelError::ArenaExhausted)?;
        let rel_inner = self
            .exprs
            .forall(anon, b1, prop, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let rel_ty = self
            .exprs
            .forall(anon, b0, rel_inner, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let body = self
            .exprs
            .forall(anon, rel_ty, sort_u, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        self.exprs
            .forall(anon, sort_u, body, BinderInfo::Implicit)
            .ok_or(KernelError::ArenaExhausted)
    }

    fn mk_quot_ctor_sig(&mut self, u: LevelId) -> Result<ExprId, KernelError> {
        let anon = NameId(0);
        let sort_u = self.exprs.sort(u).ok_or(KernelError::ArenaExhausted)?;
        let prop = self
            .exprs
            .sort(self.levels.zero())
            .ok_or(KernelError::ArenaExhausted)?;
        let b0 = self.exprs.bvar(0).ok_or(KernelError::ArenaExhausted)?;
        let b1 = self.exprs.bvar(1).ok_or(KernelError::ArenaExhausted)?;
        let b2 = self.exprs.bvar(2).ok_or(KernelError::ArenaExhausted)?;
        let quot_name = self
            .names
            .intern("Quot")
            .ok_or(KernelError::ArenaExhausted)?;
        let quot_c = self
            .exprs
            .const_expr(quot_name, &[u])
            .ok_or(KernelError::ArenaExhausted)?;
        let q_a = self
            .exprs
            .app(quot_c, b2)
            .ok_or(KernelError::ArenaExhausted)?;
        let q_ar = self.exprs.app(q_a, b1).ok_or(KernelError::ArenaExhausted)?;
        let a_to_q = self
            .exprs
            .forall(anon, b1, q_ar, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let rel_inner = self
            .exprs
            .forall(anon, b1, prop, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let rel_ty = self
            .exprs
            .forall(anon, b0, rel_inner, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let r_to_rest = self
            .exprs
            .forall(anon, rel_ty, a_to_q, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        self.exprs
            .forall(anon, sort_u, r_to_rest, BinderInfo::Implicit)
            .ok_or(KernelError::ArenaExhausted)
    }

    fn mk_quot_lift_sig(&mut self, u: LevelId, v: LevelId) -> Result<ExprId, KernelError> {
        let anon = NameId(0);
        let sort_u = self.exprs.sort(u).ok_or(KernelError::ArenaExhausted)?;
        let sort_v = self.exprs.sort(v).ok_or(KernelError::ArenaExhausted)?;
        let b0 = self.exprs.bvar(0).ok_or(KernelError::ArenaExhausted)?;
        let b1 = self.exprs.bvar(1).ok_or(KernelError::ArenaExhausted)?;
        let b2 = self.exprs.bvar(2).ok_or(KernelError::ArenaExhausted)?;
        let b3 = self.exprs.bvar(3).ok_or(KernelError::ArenaExhausted)?;
        let b4 = self.exprs.bvar(4).ok_or(KernelError::ArenaExhausted)?;

        let quot_c = self.mk_const_expr("Quot", &[u])?;
        let eq_c = self.mk_const_expr("Eq", &[v])?;
        let q_ar = self.mk_app2(quot_c, b4, b3)?;
        let final_arr = self
            .exprs
            .forall(anon, q_ar, b3, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;

        let eq_beta = self
            .exprs
            .app(eq_c, b4)
            .ok_or(KernelError::ArenaExhausted)?;
        let f_a = self.exprs.app(b3, b2).ok_or(KernelError::ArenaExhausted)?;
        let f_b = self.exprs.app(b3, b1).ok_or(KernelError::ArenaExhausted)?;
        let eq_fa_fb = self.mk_app2(eq_beta, f_a, f_b)?;
        let r_ab = self.mk_app2(b4, b1, b0)?;
        let h_step3 = self
            .exprs
            .forall(anon, r_ab, eq_fa_fb, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let h_step2 = self
            .exprs
            .forall(anon, b4, h_step3, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let h_ty = self
            .exprs
            .forall(anon, b3, h_step2, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;

        let h_to_final = self
            .exprs
            .forall(anon, h_ty, final_arr, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let f_ty = self
            .exprs
            .forall(anon, b2, b1, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let f_to_rest = self
            .exprs
            .forall(anon, f_ty, h_to_final, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let beta_to_rest = self
            .exprs
            .forall(anon, sort_v, f_to_rest, BinderInfo::Implicit)
            .ok_or(KernelError::ArenaExhausted)?;
        let rel_ty = self.mk_rel_ty()?;
        let r_to_rest = self
            .exprs
            .forall(anon, rel_ty, beta_to_rest, BinderInfo::Implicit)
            .ok_or(KernelError::ArenaExhausted)?;
        self.exprs
            .forall(anon, sort_u, r_to_rest, BinderInfo::Implicit)
            .ok_or(KernelError::ArenaExhausted)
    }

    pub(crate) fn mk_const_expr(
        &mut self,
        name: &str,
        lvls: &[LevelId],
    ) -> Result<ExprId, KernelError> {
        let id = self.names.intern(name).ok_or(KernelError::ArenaExhausted)?;
        self.exprs
            .const_expr(id, lvls)
            .ok_or(KernelError::ArenaExhausted)
    }

    fn mk_app2(&mut self, f: ExprId, a: ExprId, b: ExprId) -> Result<ExprId, KernelError> {
        let fa = self.exprs.app(f, a).ok_or(KernelError::ArenaExhausted)?;
        self.exprs.app(fa, b).ok_or(KernelError::ArenaExhausted)
    }

    fn mk_rel_ty(&mut self) -> Result<ExprId, KernelError> {
        let anon = NameId(0);
        let prop = self
            .exprs
            .sort(self.levels.zero())
            .ok_or(KernelError::ArenaExhausted)?;
        let b0 = self.exprs.bvar(0).ok_or(KernelError::ArenaExhausted)?;
        let b1 = self.exprs.bvar(1).ok_or(KernelError::ArenaExhausted)?;
        let rel_inner = self
            .exprs
            .forall(anon, b1, prop, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        self.exprs
            .forall(anon, b0, rel_inner, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)
    }

    fn mk_quot_ind_sig(&mut self, u: LevelId) -> Result<ExprId, KernelError> {
        let anon = NameId(0);
        let sort_u = self.exprs.sort(u).ok_or(KernelError::ArenaExhausted)?;
        let prop = self
            .exprs
            .sort(self.levels.zero())
            .ok_or(KernelError::ArenaExhausted)?;
        let b0 = self.exprs.bvar(0).ok_or(KernelError::ArenaExhausted)?;
        let b1 = self.exprs.bvar(1).ok_or(KernelError::ArenaExhausted)?;
        let b2 = self.exprs.bvar(2).ok_or(KernelError::ArenaExhausted)?;
        let b3 = self.exprs.bvar(3).ok_or(KernelError::ArenaExhausted)?;

        let quot_name = self
            .names
            .intern("Quot")
            .ok_or(KernelError::ArenaExhausted)?;
        let quot_c = self
            .exprs
            .const_expr(quot_name, &[u])
            .ok_or(KernelError::ArenaExhausted)?;
        let mk_name = self
            .names
            .intern("Quot.mk")
            .ok_or(KernelError::ArenaExhausted)?;
        let mk_c = self
            .exprs
            .const_expr(mk_name, &[u])
            .ok_or(KernelError::ArenaExhausted)?;

        let beta_q = self.exprs.app(b2, b0).ok_or(KernelError::ArenaExhausted)?;
        let quot_app_alpha_outer = self
            .exprs
            .app(quot_c, b3)
            .ok_or(KernelError::ArenaExhausted)?;
        let quot_outer = self
            .exprs
            .app(quot_app_alpha_outer, b2)
            .ok_or(KernelError::ArenaExhausted)?;
        let forall_q = self
            .exprs
            .forall(anon, quot_outer, beta_q, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;

        let mk_a = self
            .exprs
            .app(mk_c, b3)
            .ok_or(KernelError::ArenaExhausted)?;
        let mk_ar = self
            .exprs
            .app(mk_a, b2)
            .ok_or(KernelError::ArenaExhausted)?;
        let mk_ara = self
            .exprs
            .app(mk_ar, b0)
            .ok_or(KernelError::ArenaExhausted)?;
        let beta_mk = self
            .exprs
            .app(b1, mk_ara)
            .ok_or(KernelError::ArenaExhausted)?;
        let h_ty = self
            .exprs
            .forall(anon, b2, beta_mk, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;

        let h_to_q = self
            .exprs
            .forall(anon, h_ty, forall_q, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let quot_app_alpha_inner = self
            .exprs
            .app(quot_c, b1)
            .ok_or(KernelError::ArenaExhausted)?;
        let quot_inner = self
            .exprs
            .app(quot_app_alpha_inner, b0)
            .ok_or(KernelError::ArenaExhausted)?;
        let beta_ty = self
            .exprs
            .forall(anon, quot_inner, prop, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let beta_to_rest = self
            .exprs
            .forall(anon, beta_ty, h_to_q, BinderInfo::Implicit)
            .ok_or(KernelError::ArenaExhausted)?;
        let rel_inner = self
            .exprs
            .forall(anon, b1, prop, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let rel_ty = self
            .exprs
            .forall(anon, b0, rel_inner, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let r_to_rest = self
            .exprs
            .forall(anon, rel_ty, beta_to_rest, BinderInfo::Implicit)
            .ok_or(KernelError::ArenaExhausted)?;
        self.exprs
            .forall(anon, sort_u, r_to_rest, BinderInfo::Implicit)
            .ok_or(KernelError::ArenaExhausted)
    }
}

fn ensure_safe(is_safe: bool, decl: &str) -> Result<(), KernelError> {
    if is_safe {
        Ok(())
    } else {
        Err(KernelError::UnsafeDeclaration {
            decl: String::from(decl),
        })
    }
}

pub fn check_and_insert_decl(
    env: &mut Environment,
    names: &mut NameTable,
    levels: &mut LevelArena,
    exprs: &mut ExprArena,
    decl: Declaration,
) -> Result<(), KernelError> {
    let mut tc = TypeChecker::new(env, names, levels, exprs);
    tc.check_decl(&decl)?;
    let primitive = tc.certify_primitive(&decl).ok().flatten();
    env.insert(decl)?;
    if let Some(name) = primitive {
        env.primitives.insert(name);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use alloc::string::String;
    use alloc::vec;

    use super::{KernelError, TypeChecker, check_and_insert_decl};
    use crate::env::{
        Declaration, DeclarationHeader, Environment, QuotKind, ReducibilityHint, Safety,
    };
    use crate::expr::{BinderInfo, ExprArena};
    use crate::inductive::add_test_family;
    use crate::level::{LevelArena, NameId, NameTable};
    use crate::nat::Nat;
    use crate::policy::{AxiomPolicy, PolicyError};

    fn mk_header(name: &str, params: &[&str], ty: crate::expr::ExprId) -> DeclarationHeader {
        DeclarationHeader {
            name: String::from(name),
            level_params: params.iter().map(|p| String::from(*p)).collect(),
            ty,
        }
    }

    fn add_nat(
        env: &mut Environment,
        names: &mut NameTable,
        levels: &mut LevelArena,
        exprs: &mut ExprArena,
    ) -> Result<(), KernelError> {
        let one = levels
            .succ(levels.zero())
            .ok_or(KernelError::ArenaExhausted)?;
        let type0 = exprs.sort(one).ok_or(KernelError::ArenaExhausted)?;
        let nat_name = names.intern("Nat").ok_or(KernelError::ArenaExhausted)?;
        let nat_ty = exprs
            .const_expr(nat_name, &[])
            .ok_or(KernelError::ArenaExhausted)?;
        let nat_to_nat = exprs
            .forall(NameId(0), nat_ty, nat_ty, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        add_test_family(
            env,
            names,
            levels,
            exprs,
            vec![
                Declaration::Inductive {
                    header: mk_header("Nat", &[], type0),
                    is_unsafe: false,
                    num_params: 0,
                    num_indices: 0,
                    num_nested: 0,
                    all: vec![String::from("Nat")],
                    ctors: vec![String::from("Nat.zero"), String::from("Nat.succ")],
                    is_rec: true,
                    is_reflexive: false,
                },
                Declaration::Constructor {
                    header: mk_header("Nat.zero", &[], nat_ty),
                    is_unsafe: false,
                    induct: String::from("Nat"),
                    cidx: 0,
                    num_params: 0,
                    num_fields: 0,
                },
                Declaration::Constructor {
                    header: mk_header("Nat.succ", &[], nat_to_nat),
                    is_unsafe: false,
                    induct: String::from("Nat"),
                    cidx: 1,
                    num_params: 0,
                    num_fields: 1,
                },
            ],
        )
    }

    fn add_bool(
        env: &mut Environment,
        names: &mut NameTable,
        levels: &mut LevelArena,
        exprs: &mut ExprArena,
    ) -> Result<(), KernelError> {
        let one = levels
            .succ(levels.zero())
            .ok_or(KernelError::ArenaExhausted)?;
        let type0 = exprs.sort(one).ok_or(KernelError::ArenaExhausted)?;
        let bool_name = names.intern("Bool").ok_or(KernelError::ArenaExhausted)?;
        let bool_ty = exprs
            .const_expr(bool_name, &[])
            .ok_or(KernelError::ArenaExhausted)?;
        add_test_family(
            env,
            names,
            levels,
            exprs,
            vec![
                Declaration::Inductive {
                    header: mk_header("Bool", &[], type0),
                    is_unsafe: false,
                    num_params: 0,
                    num_indices: 0,
                    num_nested: 0,
                    all: vec![String::from("Bool")],
                    ctors: vec![String::from("Bool.false"), String::from("Bool.true")],
                    is_rec: false,
                    is_reflexive: false,
                },
                Declaration::Constructor {
                    header: mk_header("Bool.false", &[], bool_ty),
                    is_unsafe: false,
                    induct: String::from("Bool"),
                    cidx: 0,
                    num_params: 0,
                    num_fields: 0,
                },
                Declaration::Constructor {
                    header: mk_header("Bool.true", &[], bool_ty),
                    is_unsafe: false,
                    induct: String::from("Bool"),
                    cidx: 1,
                    num_params: 0,
                    num_fields: 0,
                },
            ],
        )
    }

    fn add_nat_and_bool(
        env: &mut Environment,
        names: &mut NameTable,
        levels: &mut LevelArena,
        exprs: &mut ExprArena,
    ) -> Result<(), KernelError> {
        add_nat(env, names, levels, exprs)?;
        add_bool(env, names, levels, exprs)
    }

    #[test]
    fn checks_polymorphic_identity_def_let_app_and_theorem() -> Result<(), KernelError> {
        let mut env = Environment::new(AxiomPolicy::standard());
        let mut names = NameTable::new();
        let mut levels = LevelArena::new();
        let mut exprs = ExprArena::new();

        let u_name = names.intern("u").ok_or(KernelError::ArenaExhausted)?;
        let a_name = names.intern("a").ok_or(KernelError::ArenaExhausted)?;
        let x_name = names.intern("x").ok_or(KernelError::ArenaExhausted)?;
        let u = levels.param(u_name).ok_or(KernelError::ArenaExhausted)?;
        let sort_u = exprs.sort(u).ok_or(KernelError::ArenaExhausted)?;
        let prop = exprs
            .sort(levels.zero())
            .ok_or(KernelError::ArenaExhausted)?;
        let b0 = exprs.bvar(0).ok_or(KernelError::ArenaExhausted)?;
        let b1 = exprs.bvar(1).ok_or(KernelError::ArenaExhausted)?;

        let id_inner_ty = exprs
            .forall(x_name, b0, b1, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let id_ty = exprs
            .forall(a_name, sort_u, id_inner_ty, BinderInfo::Implicit)
            .ok_or(KernelError::ArenaExhausted)?;
        let id_inner_val = exprs
            .lam(x_name, b0, b0, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let id_val = exprs
            .lam(a_name, sort_u, id_inner_val, BinderInfo::Implicit)
            .ok_or(KernelError::ArenaExhausted)?;

        check_and_insert_decl(
            &mut env,
            &mut names,
            &mut levels,
            &mut exprs,
            Declaration::Definition {
                header: mk_header("id", &["u"], id_ty),
                value: id_val,
                hints: ReducibilityHint::Abbrev,
                safety: Safety::Safe,
                all: vec![String::from("id")],
            },
        )?;

        let p_to_p = exprs
            .forall(x_name, b0, b1, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let thm_ty = exprs
            .forall(a_name, prop, p_to_p, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let id_name = names.intern("id").ok_or(KernelError::ArenaExhausted)?;
        let id_prop = exprs
            .const_expr(id_name, &[levels.zero()])
            .ok_or(KernelError::ArenaExhausted)?;
        let thm_val = exprs
            .let_expr(x_name, thm_ty, id_prop, b0, false)
            .ok_or(KernelError::ArenaExhausted)?;

        check_and_insert_decl(
            &mut env,
            &mut names,
            &mut levels,
            &mut exprs,
            Declaration::Theorem {
                header: mk_header("prop_id", &[], thm_ty),
                value: thm_val,
                all: vec![String::from("prop_id")],
            },
        )?;

        let non_prop_thm = Declaration::Theorem {
            header: mk_header("bad_thm", &["u"], id_ty),
            value: id_val,
            all: vec![String::from("bad_thm")],
        };
        assert_eq!(
            check_and_insert_decl(&mut env, &mut names, &mut levels, &mut exprs, non_prop_thm),
            Err(KernelError::TheoremNotProp {
                decl: String::from("bad_thm")
            })
        );
        Ok(())
    }

    #[test]
    fn rejects_forged_false_theorem_and_ill_typed_terms_and_level_mismatch()
    -> Result<(), KernelError> {
        let mut env = Environment::new(AxiomPolicy::standard());
        let mut names = NameTable::new();
        let mut levels = LevelArena::new();
        let mut exprs = ExprArena::new();

        let prop = exprs
            .sort(levels.zero())
            .ok_or(KernelError::ArenaExhausted)?;
        let one = levels
            .succ(levels.zero())
            .ok_or(KernelError::ArenaExhausted)?;
        let type0 = exprs.sort(one).ok_or(KernelError::ArenaExhausted)?;
        let b0 = exprs.bvar(0).ok_or(KernelError::ArenaExhausted)?;
        let false_ty = exprs
            .forall(NameId(0), prop, b0, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let bogus_proof = exprs
            .lam(NameId(0), prop, prop, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;

        let forged = Declaration::Theorem {
            header: mk_header("forged_false", &[], false_ty),
            value: bogus_proof,
            all: vec![String::from("forged_false")],
        };
        assert!(matches!(
            check_and_insert_decl(&mut env, &mut names, &mut levels, &mut exprs, forged),
            Err(KernelError::TypeMismatch { .. })
        ));

        let u_name = names.intern("u").ok_or(KernelError::ArenaExhausted)?;
        let u = levels.param(u_name).ok_or(KernelError::ArenaExhausted)?;
        let sort_u = exprs.sort(u).ok_or(KernelError::ArenaExhausted)?;
        let undeclared = Declaration::Definition {
            header: mk_header("undeclared_u", &[], type0),
            value: sort_u,
            hints: ReducibilityHint::Abbrev,
            safety: Safety::Safe,
            all: vec![String::from("undeclared_u")],
        };
        assert_eq!(
            check_and_insert_decl(&mut env, &mut names, &mut levels, &mut exprs, undeclared),
            Err(KernelError::UndeclaredLevelParam {
                decl: String::from("undeclared_u")
            })
        );

        let wrong_sort = Declaration::Definition {
            header: mk_header("wrong_level", &[], prop),
            value: type0,
            hints: ReducibilityHint::Abbrev,
            safety: Safety::Safe,
            all: vec![String::from("wrong_level")],
        };
        assert!(matches!(
            check_and_insert_decl(&mut env, &mut names, &mut levels, &mut exprs, wrong_sort),
            Err(KernelError::TypeMismatch { .. })
        ));

        let bad_ax = Declaration::Axiom {
            header: mk_header("sorryAx", &[], prop),
            is_unsafe: false,
        };
        assert_eq!(
            check_and_insert_decl(&mut env, &mut names, &mut levels, &mut exprs, bad_ax),
            Err(KernelError::Policy(PolicyError::DisallowedAxiom {
                name: String::from("sorryAx")
            }))
        );
        Ok(())
    }

    #[test]
    fn proof_irrelevance_and_eta_conversion() -> Result<(), KernelError> {
        let mut env = Environment::new(AxiomPolicy::custom(["P", "p1", "p2"]));
        let mut names = NameTable::new();
        let mut levels = LevelArena::new();
        let mut exprs = ExprArena::new();
        add_nat_and_bool(&mut env, &mut names, &mut levels, &mut exprs)?;

        let prop = exprs
            .sort(levels.zero())
            .ok_or(KernelError::ArenaExhausted)?;
        let prop_name = names.intern("P").ok_or(KernelError::ArenaExhausted)?;
        let prop_expr = exprs
            .const_expr(prop_name, &[])
            .ok_or(KernelError::ArenaExhausted)?;
        for (ax_name, ax_ty) in [("P", prop), ("p1", prop_expr), ("p2", prop_expr)] {
            check_and_insert_decl(
                &mut env,
                &mut names,
                &mut levels,
                &mut exprs,
                Declaration::Axiom {
                    header: mk_header(ax_name, &[], ax_ty),
                    is_unsafe: false,
                },
            )?;
        }
        let first_proof_id = names.intern("p1").ok_or(KernelError::ArenaExhausted)?;
        let second_proof_id = names.intern("p2").ok_or(KernelError::ArenaExhausted)?;
        let first_proof = exprs
            .const_expr(first_proof_id, &[])
            .ok_or(KernelError::ArenaExhausted)?;
        let second_proof = exprs
            .const_expr(second_proof_id, &[])
            .ok_or(KernelError::ArenaExhausted)?;

        let nat_name = names.intern("Nat").ok_or(KernelError::ArenaExhausted)?;
        let nat_ty = exprs
            .const_expr(nat_name, &[])
            .ok_or(KernelError::ArenaExhausted)?;
        let b0 = exprs.bvar(0).ok_or(KernelError::ArenaExhausted)?;
        let succ_name = names
            .intern("Nat.succ")
            .ok_or(KernelError::ArenaExhausted)?;
        let succ_c = exprs
            .const_expr(succ_name, &[])
            .ok_or(KernelError::ArenaExhausted)?;
        let succ_app_b0 = exprs.app(succ_c, b0).ok_or(KernelError::ArenaExhausted)?;
        let eta_succ = exprs
            .lam(NameId(0), nat_ty, succ_app_b0, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;

        let mut tc = TypeChecker::new(&env, &mut names, &mut levels, &mut exprs);
        assert!(tc.is_def_eq(first_proof, second_proof)?);
        assert!(tc.is_def_eq(eta_succ, succ_c)?);
        assert!(tc.is_def_eq(succ_c, eta_succ)?);
        Ok(())
    }

    fn mk_const(
        names: &mut NameTable,
        exprs: &mut ExprArena,
        name: &str,
    ) -> Result<crate::expr::ExprId, KernelError> {
        let id = names.intern(name).ok_or(KernelError::ArenaExhausted)?;
        exprs.const_expr(id, &[]).ok_or(KernelError::ArenaExhausted)
    }

    #[test]
    fn lazy_delta_ordered_unfolding_and_opaque_non_unfolding() -> Result<(), KernelError> {
        let mut env = Environment::new(AxiomPolicy::standard());
        let mut names = NameTable::new();
        let mut levels = LevelArena::new();
        let mut exprs = ExprArena::new();
        add_nat(&mut env, &mut names, &mut levels, &mut exprs)?;

        let nat_ty = mk_const(&mut names, &mut exprs, "Nat")?;
        let nat_to_nat = exprs
            .forall(NameId(0), nat_ty, nat_ty, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let b0 = exprs.bvar(0).ok_or(KernelError::ArenaExhausted)?;
        let id_nat = exprs
            .lam(NameId(0), nat_ty, b0, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let lit5 = exprs
            .nat_lit(Nat::from_u64(5))
            .ok_or(KernelError::ArenaExhausted)?;

        check_and_insert_decl(
            &mut env,
            &mut names,
            &mut levels,
            &mut exprs,
            Declaration::Definition {
                header: mk_header("base", &[], nat_ty),
                value: lit5,
                hints: ReducibilityHint::Regular(1),
                safety: Safety::Safe,
                all: vec![String::from("base")],
            },
        )?;
        let base_c = mk_const(&mut names, &mut exprs, "base")?;
        check_and_insert_decl(
            &mut env,
            &mut names,
            &mut levels,
            &mut exprs,
            Declaration::Definition {
                header: mk_header("wrapper", &[], nat_ty),
                value: base_c,
                hints: ReducibilityHint::Regular(2),
                safety: Safety::Safe,
                all: vec![String::from("wrapper")],
            },
        )?;
        let wrap_c = mk_const(&mut names, &mut exprs, "wrapper")?;
        check_and_insert_decl(
            &mut env,
            &mut names,
            &mut levels,
            &mut exprs,
            Declaration::Definition {
                header: mk_header("f_opaque_hint", &[], nat_to_nat),
                value: id_nat,
                hints: ReducibilityHint::Opaque,
                safety: Safety::Safe,
                all: vec![String::from("f_opaque_hint")],
            },
        )?;
        check_and_insert_decl(
            &mut env,
            &mut names,
            &mut levels,
            &mut exprs,
            Declaration::Opaque {
                header: mk_header("sealed", &[], nat_ty),
                value: lit5,
                is_unsafe: false,
                all: vec![String::from("sealed")],
            },
        )?;
        let f_op_c = mk_const(&mut names, &mut exprs, "f_opaque_hint")?;
        let sealed_c = mk_const(&mut names, &mut exprs, "sealed")?;
        let f_op_wrap = exprs
            .app(f_op_c, wrap_c)
            .ok_or(KernelError::ArenaExhausted)?;
        let f_op_base = exprs
            .app(f_op_c, base_c)
            .ok_or(KernelError::ArenaExhausted)?;

        let mut tc = TypeChecker::new(&env, &mut names, &mut levels, &mut exprs);
        assert!(tc.is_def_eq(wrap_c, lit5)?);
        assert!(tc.is_def_eq(f_op_wrap, f_op_base)?);
        assert!(!tc.is_def_eq(sealed_c, lit5)?);
        Ok(())
    }

    #[test]
    fn nat_kernel_arithmetic_fast_path_and_mdata() -> Result<(), KernelError> {
        let mut env = Environment::new(AxiomPolicy::standard());
        let mut names = NameTable::new();
        let mut levels = LevelArena::new();
        let mut exprs = ExprArena::new();
        add_nat_and_bool(&mut env, &mut names, &mut levels, &mut exprs)?;

        let lit2 = exprs
            .nat_lit(Nat::from_u64(2))
            .ok_or(KernelError::ArenaExhausted)?;
        let lit3 = exprs
            .nat_lit(Nat::from_u64(3))
            .ok_or(KernelError::ArenaExhausted)?;
        let lit5 = exprs
            .nat_lit(Nat::from_u64(5))
            .ok_or(KernelError::ArenaExhausted)?;
        let lit6 = exprs
            .nat_lit(Nat::from_u64(6))
            .ok_or(KernelError::ArenaExhausted)?;
        let lit0 = exprs
            .nat_lit(Nat::ZERO)
            .ok_or(KernelError::ArenaExhausted)?;
        let lit1 = exprs.nat_lit(Nat::ONE).ok_or(KernelError::ArenaExhausted)?;
        let lit7 = exprs
            .nat_lit(Nat::from_u64(7))
            .ok_or(KernelError::ArenaExhausted)?;

        let mk_bin = |op: &str,
                      a: crate::expr::ExprId,
                      b: crate::expr::ExprId,
                      n: &mut NameTable,
                      e: &mut ExprArena|
         -> Result<crate::expr::ExprId, KernelError> {
            let op_id = n.intern(op).ok_or(KernelError::ArenaExhausted)?;
            let op_c = e
                .const_expr(op_id, &[])
                .ok_or(KernelError::ArenaExhausted)?;
            let oa = e.app(op_c, a).ok_or(KernelError::ArenaExhausted)?;
            e.app(oa, b).ok_or(KernelError::ArenaExhausted)
        };

        let add_2_3 = mk_bin("Nat.add", lit2, lit3, &mut names, &mut exprs)?;
        let sub_2_5 = mk_bin("Nat.sub", lit2, lit5, &mut names, &mut exprs)?;
        let mul_2_3 = mk_bin("Nat.mul", lit2, lit3, &mut names, &mut exprs)?;
        let div_7_3 = mk_bin("Nat.div", lit7, lit3, &mut names, &mut exprs)?;
        let mod_7_3 = mk_bin("Nat.mod", lit7, lit3, &mut names, &mut exprs)?;
        let div_7_0 = mk_bin("Nat.div", lit7, lit0, &mut names, &mut exprs)?;
        let mod_7_0 = mk_bin("Nat.mod", lit7, lit0, &mut names, &mut exprs)?;
        let beq_3_3 = mk_bin("Nat.beq", lit3, lit3, &mut names, &mut exprs)?;
        let ble_5_3 = mk_bin("Nat.ble", lit5, lit3, &mut names, &mut exprs)?;
        let mdata_add = exprs.mdata(add_2_3).ok_or(KernelError::ArenaExhausted)?;
        let true_c = exprs
            .const_expr(
                names
                    .intern("Bool.true")
                    .ok_or(KernelError::ArenaExhausted)?,
                &[],
            )
            .ok_or(KernelError::ArenaExhausted)?;
        let false_c = exprs
            .const_expr(
                names
                    .intern("Bool.false")
                    .ok_or(KernelError::ArenaExhausted)?,
                &[],
            )
            .ok_or(KernelError::ArenaExhausted)?;

        let mut tc = TypeChecker::new(&env, &mut names, &mut levels, &mut exprs);
        assert_eq!(tc.whnf(mdata_add)?, add_2_3);
        assert!(matches!(
            tc.infer_type(add_2_3),
            Err(KernelError::UnknownConst { .. })
        ));
        assert!(tc.is_def_eq(mdata_add, lit5)?);
        assert!(tc.is_def_eq(sub_2_5, lit0)?);
        assert!(tc.is_def_eq(mul_2_3, lit6)?);
        assert!(tc.is_def_eq(div_7_3, lit2)?);
        assert!(tc.is_def_eq(mod_7_3, lit1)?);
        assert!(tc.is_def_eq(div_7_0, lit0)?);
        assert!(tc.is_def_eq(mod_7_0, lit7)?);
        assert!(tc.is_def_eq(beq_3_3, true_c)?);
        assert!(tc.is_def_eq(ble_5_3, false_c)?);
        assert!(!tc.is_def_eq(lit2, lit3)?);
        Ok(())
    }

    #[test]
    fn checks_quot_type_and_rejects_forged_quot() -> Result<(), KernelError> {
        let mut env = Environment::new(AxiomPolicy::standard());
        let mut names = NameTable::new();
        let mut levels = LevelArena::new();
        let mut exprs = ExprArena::new();

        let u_name = names.intern("u").ok_or(KernelError::ArenaExhausted)?;
        let u = levels.param(u_name).ok_or(KernelError::ArenaExhausted)?;
        let sort_u = exprs.sort(u).ok_or(KernelError::ArenaExhausted)?;
        let prop = exprs
            .sort(levels.zero())
            .ok_or(KernelError::ArenaExhausted)?;
        let b0 = exprs.bvar(0).ok_or(KernelError::ArenaExhausted)?;
        let b1 = exprs.bvar(1).ok_or(KernelError::ArenaExhausted)?;
        let rel_inner = exprs
            .forall(NameId(0), b1, prop, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let rel_ty = exprs
            .forall(NameId(0), b0, rel_inner, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let rel_to_sort = exprs
            .forall(NameId(0), rel_ty, sort_u, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let quot_ty = exprs
            .forall(NameId(0), sort_u, rel_to_sort, BinderInfo::Implicit)
            .ok_or(KernelError::ArenaExhausted)?;

        let forged_quot = Declaration::Quot {
            header: mk_header("Quot", &["u"], prop),
            kind: QuotKind::Type,
        };
        assert_eq!(
            check_and_insert_decl(&mut env, &mut names, &mut levels, &mut exprs, forged_quot),
            Err(KernelError::InvalidQuot {
                decl: String::from("Quot")
            })
        );

        let valid_quot = Declaration::Quot {
            header: mk_header("Quot", &["u"], quot_ty),
            kind: QuotKind::Type,
        };
        check_and_insert_decl(&mut env, &mut names, &mut levels, &mut exprs, valid_quot)?;
        assert!(env.contains("Quot"));
        Ok(())
    }

    #[test]
    fn checks_structure_projection_reduction() -> Result<(), KernelError> {
        let mut env = Environment::new(AxiomPolicy::standard());
        let mut names = NameTable::new();
        let mut levels = LevelArena::new();
        let mut exprs = ExprArena::new();
        add_nat_and_bool(&mut env, &mut names, &mut levels, &mut exprs)?;

        let one = levels
            .succ(levels.zero())
            .ok_or(KernelError::ArenaExhausted)?;
        let type0 = exprs.sort(one).ok_or(KernelError::ArenaExhausted)?;
        let nat_ty = exprs
            .const_expr(names.intern("Nat").ok_or(KernelError::ArenaExhausted)?, &[])
            .ok_or(KernelError::ArenaExhausted)?;
        let bool_ty = exprs
            .const_expr(
                names.intern("Bool").ok_or(KernelError::ArenaExhausted)?,
                &[],
            )
            .ok_or(KernelError::ArenaExhausted)?;
        let pair_name = names.intern("Pair").ok_or(KernelError::ArenaExhausted)?;
        let pair_ty = exprs
            .const_expr(pair_name, &[])
            .ok_or(KernelError::ArenaExhausted)?;
        let bool_to_pair = exprs
            .forall(NameId(0), bool_ty, pair_ty, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let pair_mk_ty = exprs
            .forall(NameId(0), nat_ty, bool_to_pair, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        add_test_family(
            &mut env,
            &mut names,
            &mut levels,
            &mut exprs,
            vec![
                Declaration::Inductive {
                    header: mk_header("Pair", &[], type0),
                    is_unsafe: false,
                    num_params: 0,
                    num_indices: 0,
                    num_nested: 0,
                    all: vec![String::from("Pair")],
                    ctors: vec![String::from("Pair.mk")],
                    is_rec: false,
                    is_reflexive: false,
                },
                Declaration::Constructor {
                    header: mk_header("Pair.mk", &[], pair_mk_ty),
                    is_unsafe: false,
                    induct: String::from("Pair"),
                    cidx: 0,
                    num_params: 0,
                    num_fields: 2,
                },
            ],
        )?;
        let mk_c = exprs
            .const_expr(
                names.intern("Pair.mk").ok_or(KernelError::ArenaExhausted)?,
                &[],
            )
            .ok_or(KernelError::ArenaExhausted)?;
        let lit7 = exprs
            .nat_lit(Nat::from_u64(7))
            .ok_or(KernelError::ArenaExhausted)?;
        let true_c = exprs
            .const_expr(
                names
                    .intern("Bool.true")
                    .ok_or(KernelError::ArenaExhausted)?,
                &[],
            )
            .ok_or(KernelError::ArenaExhausted)?;
        let mk_7 = exprs.app(mk_c, lit7).ok_or(KernelError::ArenaExhausted)?;
        let pair_val = exprs.app(mk_7, true_c).ok_or(KernelError::ArenaExhausted)?;
        let proj0 = exprs
            .proj(pair_name, 0, pair_val)
            .ok_or(KernelError::ArenaExhausted)?;
        let proj1 = exprs
            .proj(pair_name, 1, pair_val)
            .ok_or(KernelError::ArenaExhausted)?;

        let mut tc = TypeChecker::new(&env, &mut names, &mut levels, &mut exprs);
        assert_eq!(tc.infer_type(proj0)?, nat_ty);
        assert_eq!(tc.infer_type(proj1)?, bool_ty);
        assert_eq!(tc.whnf(proj0)?, lit7);
        assert_eq!(tc.whnf(proj1)?, true_c);
        Ok(())
    }

    #[test]
    fn rejects_prop_to_type_projection_elim() -> Result<(), KernelError> {
        let mut env = Environment::new(AxiomPolicy::standard());
        let mut names = NameTable::new();
        let mut levels = LevelArena::new();
        let mut exprs = ExprArena::new();
        add_nat(&mut env, &mut names, &mut levels, &mut exprs)?;

        let prop = exprs
            .sort(levels.zero())
            .ok_or(KernelError::ArenaExhausted)?;
        let nat_ty = exprs
            .const_expr(names.intern("Nat").ok_or(KernelError::ArenaExhausted)?, &[])
            .ok_or(KernelError::ArenaExhausted)?;
        let squash_name = names.intern("Squash").ok_or(KernelError::ArenaExhausted)?;
        let squash_ty = exprs
            .const_expr(squash_name, &[])
            .ok_or(KernelError::ArenaExhausted)?;
        let squash_mk_ty = exprs
            .forall(NameId(0), nat_ty, squash_ty, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        add_test_family(
            &mut env,
            &mut names,
            &mut levels,
            &mut exprs,
            vec![
                Declaration::Inductive {
                    header: mk_header("Squash", &[], prop),
                    is_unsafe: false,
                    num_params: 0,
                    num_indices: 0,
                    num_nested: 0,
                    all: vec![String::from("Squash")],
                    ctors: vec![String::from("Squash.mk")],
                    is_rec: false,
                    is_reflexive: false,
                },
                Declaration::Constructor {
                    header: mk_header("Squash.mk", &[], squash_mk_ty),
                    is_unsafe: false,
                    induct: String::from("Squash"),
                    cidx: 0,
                    num_params: 0,
                    num_fields: 1,
                },
            ],
        )?;
        let smk_c = exprs
            .const_expr(
                names
                    .intern("Squash.mk")
                    .ok_or(KernelError::ArenaExhausted)?,
                &[],
            )
            .ok_or(KernelError::ArenaExhausted)?;
        let lit7 = exprs
            .nat_lit(Nat::from_u64(7))
            .ok_or(KernelError::ArenaExhausted)?;
        let squash_val = exprs.app(smk_c, lit7).ok_or(KernelError::ArenaExhausted)?;
        let bad_proj = exprs
            .proj(squash_name, 0, squash_val)
            .ok_or(KernelError::ArenaExhausted)?;

        let mut tc = TypeChecker::new(&env, &mut names, &mut levels, &mut exprs);
        assert_eq!(
            tc.infer_type(bad_proj),
            Err(KernelError::InvalidProjection {
                type_name: String::from("Squash"),
                idx: 0
            })
        );
        assert!(matches!(
            tc.whnf(bad_proj),
            Err(KernelError::InvalidProjection { .. })
        ));
        Ok(())
    }

    #[test]
    fn caches_do_not_cross_replaced_local_bindings() -> Result<(), KernelError> {
        let env = Environment::default();
        let mut names = NameTable::new();
        let mut levels = LevelArena::new();
        let mut exprs = ExprArena::new();
        let zero = levels.zero();
        let one = levels.succ(zero).ok_or(KernelError::ArenaExhausted)?;
        let two = levels.succ(one).ok_or(KernelError::ArenaExhausted)?;
        let prop = exprs.sort(zero).ok_or(KernelError::ArenaExhausted)?;
        let small = exprs.sort(one).ok_or(KernelError::ArenaExhausted)?;
        let large = exprs.sort(two).ok_or(KernelError::ArenaExhausted)?;
        let mut tc = TypeChecker::new(&env, &mut names, &mut levels, &mut exprs);
        let first = tc
            .lctx_mut()
            .push_ldecl(NameId(0), small, prop, false)
            .ok_or(KernelError::ArenaExhausted)?;
        let x = tc.exprs.fvar(first).ok_or(KernelError::ArenaExhausted)?;
        assert_eq!(tc.infer_type(x)?, small);
        assert_eq!(tc.whnf(x)?, prop);
        assert!(tc.is_def_eq(prop, x)?);
        *tc.lctx_mut() = crate::subst::LocalContext::new();
        let second = tc
            .lctx_mut()
            .push_ldecl(NameId(0), large, small, false)
            .ok_or(KernelError::ArenaExhausted)?;
        assert_eq!(first, second);
        assert!(!tc.is_def_eq(x, prop)?);
        assert_eq!(tc.whnf(x)?, small);
        assert_eq!(tc.infer_type(x)?, large);
        tc.lctx_mut().truncate(0);
        assert_eq!(
            tc.infer_type(x),
            Err(KernelError::UnknownFVar { fvar: first })
        );
        Ok(())
    }

    #[test]
    fn nested_app_limits_restore_depth_and_scratch() -> Result<(), KernelError> {
        let env = Environment::default();
        let mut names = NameTable::new();
        let mut levels = LevelArena::new();
        let mut exprs = ExprArena::new();
        let sort = exprs
            .sort(levels.zero())
            .ok_or(KernelError::ArenaExhausted)?;
        let var = exprs.bvar(0).ok_or(KernelError::ArenaExhausted)?;
        let id = exprs
            .lam(NameId(0), sort, var, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let app = exprs.app(id, sort).ok_or(KernelError::ArenaExhausted)?;
        let mut tc = TypeChecker::with_limits(&env, &mut names, &mut levels, &mut exprs, 12, 2);
        assert_eq!(tc.whnf(app), Err(KernelError::DepthLimitExceeded));
        assert_eq!(tc.depth, 0);
        tc.max_depth = 10;
        tc.max_steps = 2;
        assert_eq!(tc.whnf(app), Err(KernelError::StepLimitExceeded));
        assert_eq!(tc.depth, 0);
        tc.max_steps = 12;
        assert_eq!(tc.whnf(app)?, sort);
        Ok(())
    }
}
