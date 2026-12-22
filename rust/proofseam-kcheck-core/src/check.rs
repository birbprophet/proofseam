use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;

use crate::env::{Declaration, EnvError, Environment, QuotKind, Safety};
use crate::expr::{BinderInfo, ConstArgsId, Expr, ExprArena, ExprId, FVarId, LitId, Literal};
use crate::level::{LevelArena, LevelId, NameId, NameTable};
use crate::policy::PolicyError;
use crate::subst::{
    LocalContext, SubstError, abstract_fvars, check_expr_level_params_cached,
    instantiate_level_params, instantiate_rev,
};
use crate::table::{Cache, pair_key};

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
    InvalidStandardAxiom {
        decl: String,
    },
    NatLimitExceeded,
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
        match value {
            SubstError::WorkLimitExceeded => Self::StepLimitExceeded,
            other => Self::Subst(other),
        }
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
            Self::InvalidStandardAxiom { decl } => {
                write!(f, "standard axiom does not have its canonical type: {decl}")
            }
            Self::NatLimitExceeded => f.write_str("natural number size limit exceeded"),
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
    buffers: Vec<Vec<ExprId>>,
    pub(crate) global_base: u32,
    pub(crate) level_base: u32,
    pub(crate) checking_decl: bool,
    pub(crate) steps: u64,
    pub(crate) max_steps: u64,
    pub(crate) depth: u32,
    pub(crate) max_depth: u32,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Mode {
    Check,
    Infer,
}

impl<'a> TypeChecker<'a> {
    #[must_use]
    pub fn new(
        env: &'a Environment,
        names: &'a mut NameTable,
        levels: &'a mut LevelArena,
        exprs: &'a mut ExprArena,
    ) -> Self {
        let limits = env.limits();
        levels.refuel(limits.max_steps);
        exprs.refuel(limits.max_steps);
        let global_base = exprs.global_base();
        let level_base = levels.scope_base();
        exprs.clear_local_caches();
        Self {
            env,
            names,
            levels,
            exprs,
            lctx: LocalContext::new(),
            pending: BTreeMap::new(),
            buffers: Vec::new(),
            global_base,
            level_base,
            checking_decl: false,
            steps: 0,
            max_steps: limits.max_steps,
            depth: 0,
            max_depth: limits.max_depth,
        }
    }

    #[must_use]
    pub const fn lctx(&self) -> &LocalContext {
        &self.lctx
    }

    pub fn lctx_mut(&mut self) -> &mut LocalContext {
        self.exprs.clear_global_caches();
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

#[inline]
    pub(crate) const fn tick(&mut self) -> Result<(), KernelError> {
        self.spend(1)
    }

#[inline]
    pub(crate) const fn spend(&mut self, cost: u64) -> Result<(), KernelError> {
        self.steps = self.steps.saturating_add(cost);
        if self.steps > self.max_steps || self.levels.exhausted() {
            return Err(KernelError::StepLimitExceeded);
        }
        Ok(())
    }

#[inline]
    pub(crate) const fn enter_depth(&mut self) -> Result<(), KernelError> {
        if self.depth >= self.max_depth {
            return Err(KernelError::DepthLimitExceeded);
        }
        self.depth = self.depth.saturating_add(1);
        Ok(())
    }

#[inline]
    pub(crate) const fn leave_depth(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

#[inline]
    pub(crate) fn decl(&mut self, name: NameId) -> Option<&'a Declaration> {
        if let Some(idx) = self.names.decl_index(name) {
            return self.env.get_by_index(idx);
        }
        let name = self.names.get(name)?;
        self.env.get(name)
    }

#[inline]
    pub(crate) fn is_name(&self, name: NameId, expected: &str) -> bool {
        self.names.get(name) == Some(expected)
    }

    fn params_match(&self, stored: &[NameId], params: &[String]) -> bool {
        stored.len() == params.len()
            && stored
                .iter()
                .zip(params)
                .all(|(&id, param)| self.names.get(id) == Some(param.as_str()))
    }

    pub(crate) fn instantiate_params(
        &mut self,
        expr: ExprId,
        params: &[String],
        levels: ConstArgsId,
    ) -> Result<ExprId, KernelError> {
        const GLOBAL_TAG: u32 = 1 << 31;
        if params.is_empty() || !self.exprs.may_have_level_param(expr) {
            return Ok(expr);
        }
        let key = pair_key(expr.0, levels.0);
        if let Some(idx) = self.exprs.instances.get(key) {
            let found = if idx & GLOBAL_TAG != 0 {
                usize::try_from(idx & !GLOBAL_TAG)
                    .ok()
                    .and_then(|entry_idx| self.exprs.global_instance_entries.get(entry_idx))
                    .filter(|entry| self.params_match(&entry.0, params))
                    .map(|entry| entry.1)
            } else {
                usize::try_from(idx)
                    .ok()
                    .and_then(|entry_idx| self.exprs.instance_entries.get(entry_idx))
                    .filter(|entry| self.params_match(&entry.0, params))
                    .map(|entry| entry.1)
            };
            if let Some(value) = found {
                return Ok(value);
            }
        }
        let mut args = core::mem::take(&mut self.exprs.level_args_scratch);
        let mut ids = core::mem::take(&mut self.exprs.param_ids_scratch);
        args.clear();
        ids.clear();
        let result = (|| -> Result<ExprId, KernelError> {
            let (all_levels_global, levels_global) = {
                let level_args = self
                    .exprs
                    .get_levels(levels)
                    .ok_or_else(|| KernelError::InvalidExpr)?;
                let all = level_args.iter().all(|lvl| lvl.0 < self.level_base);
                args.extend_from_slice(level_args);
                (all, self.exprs.is_global_levels(levels))
            };
            let persistent = self.is_global(expr) && levels_global && all_levels_global;
            if persistent
                && let Some(gidx) = self.exprs.global_instances.get(key)
                && let Some(entry) = usize::try_from(gidx & !GLOBAL_TAG)
                    .ok()
                    .and_then(|entry_idx| self.exprs.global_instance_entries.get(entry_idx))
                && self.params_match(&entry.0, params)
            {
                if let Ok(idx) = u32::try_from(gidx & !GLOBAL_TAG) {
                    self.exprs.instances.insert(key, idx | GLOBAL_TAG);
                }
                return Ok(entry.1);
            }
            for param in params {
                ids.push(
                    self.names
                        .intern(param)
                        .ok_or_else(|| KernelError::ArenaExhausted)?,
                );
            }
            let value =
                instantiate_level_params(self.levels, self.exprs, expr, &ids, &args)?;
            if let Ok(idx) = u32::try_from(self.exprs.instance_entries.len()) {
                self.exprs
                    .instance_entries
                    .push((ids.clone(), value));
                self.exprs.instances.insert(key, idx);
            }
            if persistent {
                if self.is_global(value) {
                    if let Ok(idx) = u32::try_from(self.exprs.global_instance_entries.len()) {
                        self.exprs
                            .global_instance_entries
                            .push((ids.clone(), value));
                        self.exprs.global_instances.insert(key, idx);
                    }
                } else {
                    self.exprs
                        .pending_promotions
                        .push_back((key, ids.clone(), value));
                }
            }
            Ok(value)
        })();
        self.exprs.level_args_scratch = args;
        self.exprs.param_ids_scratch = ids;
        result
    }

    pub fn infer_type(&mut self, expr: ExprId) -> Result<ExprId, KernelError> {
        self.infer(expr, Mode::Check)
    }

    pub(crate) fn infer_only(&mut self, expr: ExprId) -> Result<ExprId, KernelError> {
        self.infer(expr, Mode::Infer)
    }

    #[inline]
    pub(crate) const fn is_global(&self, id: ExprId) -> bool {
        id.0 < self.global_base
    }

    pub(crate) fn infer(&mut self, expr: ExprId, mode: Mode) -> Result<ExprId, KernelError> {
        let key = u64::from(expr.0);
        if let Some(known) = self.exprs.checked_types.get(key) {
            return Ok(ExprId(known));
        }
        if mode == Mode::Infer
            && let Some(known) = self.exprs.inferred_types.get(key)
        {
            return Ok(ExprId(known));
        }
        let global = self.is_global(expr);
        if global {
            if let Some(known) = self.exprs.global_checked.get(key) {
                self.exprs.checked_types.insert(key, known);
                return Ok(ExprId(known));
            }
            if mode == Mode::Infer
                && let Some(known) = self.exprs.global_inferred.get(key)
            {
                self.exprs.inferred_types.insert(key, known);
                return Ok(ExprId(known));
            }
        }
        self.enter_depth()?;
        let result = self.infer_core(expr, mode);
        self.leave_depth();
        let ty = result?;
        match mode {
            Mode::Check => self.exprs.checked_types.insert(key, ty.0),
            Mode::Infer => self.exprs.inferred_types.insert(key, ty.0),
        }
        if global && self.is_global(ty) {
            match mode {
                Mode::Check => self.exprs.global_checked.insert(key, ty.0),
                Mode::Infer => self.exprs.global_inferred.insert(key, ty.0),
            }
        }
        Ok(ty)
    }

    fn infer_core(&mut self, expr: ExprId, mode: Mode) -> Result<ExprId, KernelError> {
        self.tick()?;
        match self.exprs.get(expr).ok_or_else(|| KernelError::InvalidExpr)? {
            Expr::BVar(idx) => Err(KernelError::LooseBVar { idx }),
            Expr::FVar(fvar) => self
                .lctx
                .get(fvar)
                .map(crate::subst::LocalDecl::ty)
                .ok_or(KernelError::UnknownFVar { fvar }),
            Expr::Sort(lvl) => {
                let next = self.levels.succ(lvl).ok_or_else(|| KernelError::ArenaExhausted)?;
                self.exprs.sort(next).ok_or_else(|| KernelError::ArenaExhausted)
            }
            Expr::Const { name, levels } => self.infer_const(name, levels),
            Expr::App { .. } => {
                self.with_app(expr, |tc, head, args| tc.infer_app(head, args, mode))
            }
            Expr::Lam { .. } => self.infer_lam(expr, mode),
            Expr::Forall { .. } => self.infer_forall(expr, mode),
            Expr::Let { .. } => self.infer_let(expr, mode),
            Expr::Lit(Literal::Nat(_)) => {
                if !self.env.has_primitive("Nat") {
                    return Err(KernelError::UnknownConst {
                        name: String::from("Nat"),
                    });
                }
                self.mk_const_expr("Nat", &[])
            }
            Expr::Lit(Literal::Str(id)) => self.infer_str(id, mode),
            Expr::Proj {
                type_name,
                idx,
                struct_expr,
            } => self.infer_proj(type_name, idx, struct_expr, mode),
            Expr::MData { expr: inner } => self.infer(inner, mode),
        }
    }

    fn infer_str(&mut self, id: LitId, mode: Mode) -> Result<ExprId, KernelError> {
        if !matches!(self.env.get("String"), Some(Declaration::Inductive { .. })) {
            return Err(KernelError::UnknownConst {
                name: String::from("String"),
            });
        }
        let expected = self.mk_const_expr("String", &[])?;
        if mode == Mode::Check {
            let expanded = self.expand_str_lit(id)?;
            let actual = self.infer_type(expanded)?;
            if !self.is_def_eq(expected, actual)? {
                return Err(KernelError::TypeMismatch { expected, actual });
            }
        }
        Ok(expected)
    }

    fn infer_const(&mut self, name: NameId, levels: ConstArgsId) -> Result<ExprId, KernelError> {
        let env_header = self.decl(name).map(Declaration::header);
        let name_str = self.names.get(name).ok_or_else(|| KernelError::InvalidExpr)?;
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
            .ok_or_else(|| KernelError::InvalidExpr)?
            .len();
        if got != header.level_params.len() {
            return Err(KernelError::LevelParamCountMismatch {
                name: header.name.clone(),
                expected: header.level_params.len(),
                got,
            });
        }
        self.instantiate_params(header.ty, &header.level_params, levels)
    }

    fn infer_app(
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

#[inline]
    fn apply_range(
        &mut self,
        body: ExprId,
        args: &[ExprId],
        base: usize,
        end: usize,
    ) -> Result<ExprId, KernelError> {
        let applied = args.get(base..end).ok_or_else(|| KernelError::InvalidExpr)?;
        if applied.is_empty() {
            return Ok(body);
        }
        Ok(instantiate_rev(self.exprs, body, applied)?)
    }

#[inline]
    fn next_binder(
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

    fn open_binder(
        &mut self,
        name: NameId,
        ty: ExprId,
        vars: &mut Vec<ExprId>,
    ) -> Result<FVarId, KernelError> {
        let fvar = self
            .lctx
            .push_cdecl(name, ty, BinderInfo::Default)
            .ok_or_else(|| KernelError::ArenaExhausted)?;
        vars.push(self.exprs.fvar(fvar).ok_or_else(|| KernelError::ArenaExhausted)?);
        Ok(fvar)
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

    fn infer_lam(&mut self, expr: ExprId, mode: Mode) -> Result<ExprId, KernelError> {
        let mut fvars: Vec<FVarId> = Vec::new();
        let mut vars: Vec<ExprId> = Vec::new();
        let mut binders: Vec<(NameId, ExprId, BinderInfo)> = Vec::new();
        let body_ty = self.scoped(|tc| {
            let mut cur = expr;
            loop {
                match tc.exprs.get(cur).ok_or_else(|| KernelError::InvalidExpr)? {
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

    fn infer_forall(&mut self, expr: ExprId, mode: Mode) -> Result<ExprId, KernelError> {
        let mut domains: Vec<LevelId> = Vec::new();
        let mut result = self.scoped(|tc| {
            let mut vars: Vec<ExprId> = Vec::new();
            let mut cur = expr;
            loop {
                match tc.exprs.get(cur).ok_or_else(|| KernelError::InvalidExpr)? {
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

    fn infer_let(&mut self, expr: ExprId, mode: Mode) -> Result<ExprId, KernelError> {
        self.with_buffer(|tc, values| {
            let mut cur = expr;
            loop {
                match tc.exprs.get(cur).ok_or_else(|| KernelError::InvalidExpr)? {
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
        let mut sort = header.ty;
        while let Some(Expr::Forall { body: next, .. } | Expr::MData { expr: next }) =
            self.exprs.get(sort)
        {
            sort = next;
        }
        if matches!(self.exprs.get(sort), Some(Expr::Sort(level)) if self.levels.is_nonzero(level))
        {
            return Ok(());
        }
        let struct_ty = self.infer_only(struct_expr)?;
        let struct_ty = self.whnf(struct_ty)?;
        if self.is_prop(struct_ty)? {
            self.projection_type(type_name, idx, struct_expr, struct_ty, true)?;
        }
        Ok(())
    }

    fn projection_type(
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
                let field = fields.next().ok_or_else(|| KernelError::InvalidExpr)?;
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

    fn invalid_projection(&self, type_name: NameId, idx: u32) -> KernelError {
        KernelError::InvalidProjection {
            type_name: String::from(self.names.get(type_name).unwrap_or_default()),
            idx,
        }
    }

    fn projection_telescope(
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
            && self
                .exprs
                .get_levels(levels)
                .is_some_and(|args| args.len() == header.level_params.len())
        {
            let ty = self.instantiate_params(header.ty, &header.level_params, levels)?;
            return Ok((ty, args));
        }
        Err(self.invalid_projection(type_name, idx))
    }

    pub(crate) fn ensure_sort_of(&mut self, expr: ExprId) -> Result<LevelId, KernelError> {
        self.sort_of(expr, Mode::Check)
    }

    fn sort_of(&mut self, expr: ExprId, mode: Mode) -> Result<LevelId, KernelError> {
        let ty = self.infer(expr, mode)?;
        let ty_whnf = self.whnf(ty)?;
        match self.exprs.get(ty_whnf).ok_or_else(|| KernelError::InvalidExpr)? {
            Expr::Sort(lvl) => Ok(lvl),
            _ => Err(KernelError::ExpectedSort { expr }),
        }
    }

    pub(crate) const fn finish(&self) -> Result<(), KernelError> {
        if self.levels.exhausted() {
            return Err(KernelError::StepLimitExceeded);
        }
        Ok(())
    }

    pub fn check_decl(&mut self, decl: &Declaration) -> Result<(), KernelError> {
        let header = decl.header();
        let declared_param_ids = self.validate_decl_header(header)?;
        match decl {
            Declaration::Axiom { is_unsafe, .. } => {
                ensure_safe(!*is_unsafe, &header.name)?;
                self.env.policy().check_axiom(&header.name)?;
                let _ = self.ensure_sort_of(header.ty)?;
                self.check_standard_axiom(header)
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
        if !check_expr_level_params_cached(self.levels, self.exprs, header.ty, &declared_param_ids)? {
            return Err(KernelError::UndeclaredLevelParam {
                decl: header.name.clone(),
            });
        }
        Ok(declared_param_ids)
    }

    pub(crate) fn check_recursor_rules(
        &mut self,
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
            if !check_expr_level_params_cached(self.levels, self.exprs, rule.rhs, declared_param_ids)? {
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
        if !check_expr_level_params_cached(self.levels, self.exprs, value, declared_params)? {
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
                let base = self.mk_quot_type_sig(u, u)?;
                if self.is_def_eq(ty, base)? {
                    return Ok(());
                }
                if !self.env.is_v320() {
                    return Err(invalid());
                }
                let one = self
                    .levels
                    .succ(self.levels.zero())
                    .ok_or(KernelError::ArenaExhausted)?;
                let raised = self.levels.max(one, u).ok_or(KernelError::ArenaExhausted)?;
                let expected = self.mk_quot_type_sig(u, raised)?;
                if self.is_def_eq(ty, expected)? {
                    return Ok(());
                }
                return Err(invalid());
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
                    || !self.env.has_primitive("Eq")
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

    fn mk_quot_type_sig(&mut self, u: LevelId, result: LevelId) -> Result<ExprId, KernelError> {
        let anon = NameId(0);
        let sort_u = self.exprs.sort(u).ok_or(KernelError::ArenaExhausted)?;
        let sort_result = self.exprs.sort(result).ok_or(KernelError::ArenaExhausted)?;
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
            .forall(anon, rel_ty, sort_result, BinderInfo::Default)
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

    fn check_standard_axiom(
        &mut self,
        header: &crate::env::DeclarationHeader,
    ) -> Result<(), KernelError> {
        if header.name == "Quot.sound" {
            let raised_variants: &[bool] = if self.env.is_v320() {
                &[false, true]
            } else {
                &[false]
            };
            for &raised in raised_variants {
                if let Some(expected) = self.quot_sound_type(header, raised)?
                    && self.is_def_eq(header.ty, expected)?
                {
                    return Ok(());
                }
            }
            return Err(KernelError::InvalidStandardAxiom {
                decl: header.name.clone(),
            });
        }
        let expected = match header.name.as_str() {
            "propext" => self.propext_type(header)?,
            "Classical.choice" => self.choice_type(header)?,
            _ => return Ok(()),
        };
        if let Some(expected) = expected
            && self.is_def_eq(header.ty, expected)?
        {
            return Ok(());
        }
        Err(KernelError::InvalidStandardAxiom {
            decl: header.name.clone(),
        })
    }

    fn axiom_level(
        &mut self,
        header: &crate::env::DeclarationHeader,
    ) -> Result<Option<LevelId>, KernelError> {
        let [param] = header.level_params.as_slice() else {
            return Ok(None);
        };
        let id = self
            .names
            .intern(param)
            .ok_or(KernelError::ArenaExhausted)?;
        self.levels
            .param(id)
            .map(Some)
            .ok_or(KernelError::ArenaExhausted)
    }

    fn propext_type(
        &mut self,
        header: &crate::env::DeclarationHeader,
    ) -> Result<Option<ExprId>, KernelError> {
        if !header.level_params.is_empty()
            || !self.env.has_primitive("Iff")
            || !self.env.has_primitive("Eq")
        {
            return Ok(None);
        }
        let zero = self.levels.zero();
        let one = self.levels.succ(zero).ok_or(KernelError::ArenaExhausted)?;
        let prop = self.exprs.sort(zero).ok_or(KernelError::ArenaExhausted)?;
        let a = self.local(prop)?;
        let b = self.local(prop)?;
        let iff = self.mk_const_expr("Iff", &[])?;
        let iff = self.mk_app2(iff, a, b)?;
        let hypothesis = self.local(iff)?;
        let eq = self.mk_const_expr("Eq", &[one])?;
        let goal = self.rebuild_app(eq, &[prop, a, b])?;
        self.bind(&[a, b, hypothesis], goal, false).map(Some)
    }

    fn choice_type(
        &mut self,
        header: &crate::env::DeclarationHeader,
    ) -> Result<Option<ExprId>, KernelError> {
        let Some(u) = self.axiom_level(header)? else {
            return Ok(None);
        };
        if !self.env.has_primitive("Nonempty") {
            return Ok(None);
        }
        let sort = self.exprs.sort(u).ok_or(KernelError::ArenaExhausted)?;
        let alpha = self.local(sort)?;
        let nonempty = self.mk_const_expr("Nonempty", &[u])?;
        let nonempty = self.rebuild_app(nonempty, &[alpha])?;
        let hypothesis = self.local(nonempty)?;
        self.bind(&[alpha, hypothesis], alpha, false).map(Some)
    }

    fn quot_sound_type(
        &mut self,
        header: &crate::env::DeclarationHeader,
        raised: bool,
    ) -> Result<Option<ExprId>, KernelError> {
        let Some(u) = self.axiom_level(header)? else {
            return Ok(None);
        };
        if !self.env.has_primitive("Eq")
            || !self.env.has_quot("Quot", QuotKind::Type)
            || !self.env.has_quot("Quot.mk", QuotKind::Ctor)
        {
            return Ok(None);
        }
        let sort = self.exprs.sort(u).ok_or(KernelError::ArenaExhausted)?;
        let prop = self
            .exprs
            .sort(self.levels.zero())
            .ok_or(KernelError::ArenaExhausted)?;
        let alpha = self.local(sort)?;
        let a = self.local(alpha)?;
        let b = self.local(alpha)?;
        let relation = self.bind(&[a, b], prop, false)?;
        let rel = self.local(relation)?;
        let related = self.mk_app2(rel, a, b)?;
        let hypothesis = self.local(related)?;
        let quot = self.mk_const_expr("Quot", &[u])?;
        let quot = self.mk_app2(quot, alpha, rel)?;
        let mk = self.mk_const_expr("Quot.mk", &[u])?;
        let mk = self.mk_app2(mk, alpha, rel)?;
        let left = self.exprs.app(mk, a).ok_or(KernelError::ArenaExhausted)?;
        let right = self.exprs.app(mk, b).ok_or(KernelError::ArenaExhausted)?;
        let eq_level = if raised {
            let one = self
                .levels
                .succ(self.levels.zero())
                .ok_or(KernelError::ArenaExhausted)?;
            self.levels.max(one, u).ok_or(KernelError::ArenaExhausted)?
        } else {
            u
        };
        let eq = self.mk_const_expr("Eq", &[eq_level])?;
        let goal = self.rebuild_app(eq, &[quot, left, right])?;
        self.bind(&[alpha, rel, a, b, hypothesis], goal, false)
            .map(Some)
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

pub(crate) fn isolated<T>(
    names: &mut NameTable,
    levels: &mut LevelArena,
    exprs: &mut ExprArena,
    f: impl FnOnce(&mut NameTable, &mut LevelArena, &mut ExprArena) -> Result<T, KernelError>,
) -> Result<T, KernelError> {
    let level_mark = levels.len();
    levels.set_scope_base(level_mark);
    let expr_mark = exprs.open_scope();
    let result = f(names, levels, exprs);
    exprs
        .close_scope(expr_mark)
        .ok_or_else(|| KernelError::InvalidExpr)?;
    let _ = level_mark;
    result
}

pub fn check_and_insert_decl(
    env: &mut Environment,
    names: &mut NameTable,
    levels: &mut LevelArena,
    exprs: &mut ExprArena,
    decl: Declaration,
) -> Result<(), KernelError> {
    let primitive = isolated(names, levels, exprs, |names, levels, exprs| {
        let mut tc = TypeChecker::new(env, names, levels, exprs);
        tc.check_decl(&decl)?;
        tc.finish()?;
        Ok(tc.certify_primitive(&decl).ok().flatten())
    })?;
    let name_id = names.lookup(decl.name());
    let idx = env.insert_get_index(decl)?;
    if let Some(id) = name_id {
        names.set_decl_index(id, idx);
    }
    if let Some(name) = primitive {
        env.add_primitive(name);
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
    use crate::limits::Limits;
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
                    flags: crate::env::InductiveFlags::V310,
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
                    flags: crate::env::InductiveFlags::V310,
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
                    flags: crate::env::InductiveFlags::V310,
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
                    flags: crate::env::InductiveFlags::V310,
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
        let limits = Limits {
            max_steps: 12,
            max_depth: 1,
            max_nodes: 64,
        };
        let env = Environment::with_limits(AxiomPolicy::strict(), limits);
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
        let mut tc = TypeChecker::new(&env, &mut names, &mut levels, &mut exprs);
        assert_eq!(tc.whnf(app), Err(KernelError::DepthLimitExceeded));
        assert_eq!(tc.depth, 0);
        tc.max_depth = 10;
        tc.max_steps = 1;
        assert_eq!(tc.whnf(app), Err(KernelError::StepLimitExceeded));
        assert_eq!(tc.depth, 0);
        tc.max_steps = 12;
        tc.steps = 0;
        assert_eq!(tc.whnf(app)?, sort);
        Ok(())
    }
}
