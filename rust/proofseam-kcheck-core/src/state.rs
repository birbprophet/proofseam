use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;

use crate::env::{Declaration, DeclarationHeader, Environment};
use crate::error::KernelError;
use crate::expr::{BinderInfo, Expr, ExprArena, ExprId, FVarId};
use crate::level::{LevelArena, LevelId, NameId, NameTable};
use crate::subst::{LocalContext, abstract_fvars, instantiate_level_params};
use crate::table::{Cache, pair_key};

pub struct State<'a> {
    pub(crate) env: &'a Environment,
    pub(crate) names: &'a mut NameTable,
    pub(crate) levels: &'a mut LevelArena,
    pub(crate) exprs: &'a mut ExprArena,
    pub(crate) lctx: LocalContext,
    pub(crate) pending: BTreeMap<String, DeclarationHeader>,
    pub(crate) whnf_cache: Cache,
    pub(crate) core_cache: Cache,
    pub(crate) cheap_cache: Cache,
    pub(crate) checked_types: Cache,
    pub(crate) inferred_types: Cache,
    pub(crate) equal: Cache,
    pub(crate) unequal: Cache,
    pub(crate) unit_like: Cache,
    pub(crate) instances: Cache,
    pub(crate) decl_index: Cache,
    pub(crate) decls: Vec<Option<&'a Declaration>>,
    pub(crate) buffers: Vec<Vec<ExprId>>,
    pub(crate) checking_decl: bool,
    pub(crate) steps: u64,
    pub(crate) max_steps: u64,
    pub(crate) spare: u64,
    pub(crate) depth: u32,
    pub(crate) max_depth: u32,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum CacheEvictionPolicy {
    All,
    WhnfOnly,
    TypeOnly,
    DefEqOnly,
    RetainEvenKeys,
}

impl<'a> State<'a> {
    #[must_use]
    pub(crate) const fn new(
        env: &'a Environment,
        names: &'a mut NameTable,
        levels: &'a mut LevelArena,
        exprs: &'a mut ExprArena,
    ) -> Self {
        let limits = env.limits();
        levels.refuel(limits.max_steps);
        exprs.refuel(limits.max_steps);
        Self {
            env,
            names,
            levels,
            exprs,
            lctx: LocalContext::new(),
            pending: BTreeMap::new(),
            whnf_cache: Cache::new(),
            core_cache: Cache::new(),
            cheap_cache: Cache::new(),
            checked_types: Cache::new(),
            inferred_types: Cache::new(),
            equal: Cache::new(),
            unequal: Cache::new(),
            unit_like: Cache::new(),
            instances: Cache::new(),
            decl_index: Cache::new(),
            decls: Vec::new(),
            buffers: Vec::new(),
            checking_decl: false,
            steps: 0,
            max_steps: limits.max_steps,
            spare: limits.max_steps.wrapping_shr(4),
            depth: 0,
            max_depth: limits.max_depth,
        }
    }

    #[must_use]
    pub const fn lctx(&self) -> &LocalContext {
        &self.lctx
    }

    fn clear_all_caches(&mut self) {
        for cache in [
            &mut self.whnf_cache,
            &mut self.core_cache,
            &mut self.cheap_cache,
            &mut self.checked_types,
            &mut self.inferred_types,
            &mut self.equal,
            &mut self.unequal,
            &mut self.unit_like,
        ] {
            cache.clear();
        }
    }

    pub fn evict_caches(&mut self, policy: CacheEvictionPolicy) {
        match policy {
            CacheEvictionPolicy::All => self.clear_all_caches(),
            CacheEvictionPolicy::WhnfOnly => {
                for slot in [
                    &mut self.whnf_cache,
                    &mut self.core_cache,
                    &mut self.cheap_cache,
                ] {
                    slot.clear();
                }
            }
            CacheEvictionPolicy::TypeOnly => {
                for slot in [&mut self.checked_types, &mut self.inferred_types] {
                    slot.clear();
                }
            }
            CacheEvictionPolicy::DefEqOnly => {
                for slot in [&mut self.equal, &mut self.unequal] {
                    slot.clear();
                }
            }
            CacheEvictionPolicy::RetainEvenKeys => {
                for slot in [
                    &mut self.whnf_cache,
                    &mut self.core_cache,
                    &mut self.cheap_cache,
                    &mut self.checked_types,
                    &mut self.inferred_types,
                    &mut self.equal,
                    &mut self.unequal,
                ] {
                    slot.retain(|key| key & 1 == 0);
                }
            }
        }
    }

    pub fn lctx_mut(&mut self) -> &mut LocalContext {
        self.evict_caches(CacheEvictionPolicy::All);
        &mut self.lctx
    }

    pub(crate) const fn tick(&mut self) -> Result<(), KernelError> {
        self.spend(1)
    }

    pub(crate) const fn spend(&mut self, cost: u64) -> Result<(), KernelError> {
        self.steps = self.steps.saturating_add(cost);
        if self.steps > self.max_steps || self.levels.exhausted() {
            return Err(KernelError::StepLimitExceeded);
        }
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

    pub(crate) const fn finish(&self) -> Result<(), KernelError> {
        if self.levels.exhausted() {
            return Err(KernelError::StepLimitExceeded);
        }
        Ok(())
    }

    pub(crate) fn decl(&mut self, name: NameId) -> Option<&'a Declaration> {
        let key = u64::from(name.0);
        if let Some(idx) = self.decl_index.get(key) {
            return self.decls.get(usize::try_from(idx).ok()?).copied()?;
        }
        let found = self.names.get(name).and_then(|name| self.env.get(name));
        if let Ok(idx) = u32::try_from(self.decls.len()) {
            self.decls.push(found);
            self.decl_index.insert(key, idx);
        }
        found
    }

    pub(crate) fn is_name(&self, name: NameId, expected: &str) -> bool {
        self.names.get(name) == Some(expected)
    }

    pub(crate) fn instantiate_params(
        &mut self,
        expr: ExprId,
        params: &[String],
        constant: ExprId,
    ) -> Result<ExprId, KernelError> {
        if params.is_empty() || !self.exprs.may_have_level_param(expr) {
            return Ok(expr);
        }
        let key = pair_key(expr.0, constant.0);
        if let Some(known) = self.instances.get(key) {
            return Ok(ExprId(known));
        }
        let Some(Expr::Const { levels, .. }) = self.exprs.get(constant) else {
            return Err(KernelError::InvalidExpr);
        };
        let args = self
            .exprs
            .get_levels(levels)
            .ok_or(KernelError::InvalidExpr)?
            .to_vec();
        let mut ids = Vec::with_capacity(params.len());
        for param in params {
            ids.push(
                self.names
                    .intern(param)
                    .ok_or(KernelError::ArenaExhausted)?,
            );
        }
        let value = instantiate_level_params(self.levels, self.exprs, expr, &ids, &args)?;
        self.instances.insert(key, value.0);
        Ok(value)
    }

    pub(crate) fn open_binder(
        &mut self,
        name: NameId,
        ty: ExprId,
        vars: &mut Vec<ExprId>,
    ) -> Result<FVarId, KernelError> {
        let fvar = self
            .lctx
            .push_cdecl(name, ty, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        vars.push(self.exprs.fvar(fvar).ok_or(KernelError::ArenaExhausted)?);
        Ok(fvar)
    }

    pub(crate) fn result_is_nonzero(&self, mut sort: ExprId) -> bool {
        while let Some(Expr::Forall { body: next, .. } | Expr::MData { expr: next }) =
            self.exprs.get(sort)
        {
            sort = next;
        }
        matches!(self.exprs.get(sort), Some(Expr::Sort(level)) if self.levels.is_nonzero(level))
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

    pub(crate) fn mk_declared_const(
        &mut self,
        name: &str,
        lvls: &[LevelId],
    ) -> Result<ExprId, KernelError> {
        if !self.env.contains(name) {
            return Err(KernelError::UnknownConst {
                name: String::from(name),
            });
        }
        self.mk_const_expr(name, lvls)
    }

    pub(crate) fn universe_params(
        &mut self,
        names: &[String],
    ) -> Result<Vec<LevelId>, KernelError> {
        names
            .iter()
            .map(|s| {
                let id = self.names.intern(s).ok_or(KernelError::ArenaExhausted)?;
                self.levels.param(id).ok_or(KernelError::ArenaExhausted)
            })
            .collect()
    }

    pub(crate) fn local(&mut self, ty: ExprId) -> Result<ExprId, KernelError> {
        let id = self
            .lctx
            .push_cdecl(NameId(0), ty, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        self.exprs.fvar(id).ok_or(KernelError::ArenaExhausted)
    }

    pub(crate) fn bind(
        &mut self,
        vars: &[ExprId],
        body: ExprId,
        lambda: bool,
    ) -> Result<ExprId, KernelError> {
        let mut fvars = Vec::with_capacity(vars.len());
        for &v in vars {
            let Some(Expr::FVar(f)) = self.exprs.get(v) else {
                return Err(KernelError::InvalidExpr);
            };
            fvars.push(f);
        }
        let mut body = abstract_fvars(self.exprs, body, &fvars)?;
        while let Some(f) = fvars.pop() {
            let ty = self.lctx.get(f).ok_or(KernelError::InvalidExpr)?.ty();
            let ty = abstract_fvars(self.exprs, ty, &fvars)?;
            body = if lambda {
                self.exprs.lam(NameId(0), ty, body, BinderInfo::Default)
            } else {
                self.exprs.forall(NameId(0), ty, body, BinderInfo::Default)
            }
            .ok_or(KernelError::ArenaExhausted)?;
        }
        Ok(body)
    }
}
