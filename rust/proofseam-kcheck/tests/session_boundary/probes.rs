use proofseam_kcheck_core::check::{KernelError, TypeChecker};
use proofseam_kcheck_core::env::Environment;
use proofseam_kcheck_core::expr::{ExprId, FVarId};
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::policy::AxiomPolicy;

use super::Result;
use super::state::{DeclRecipe, EvictPolicy, State, StreamEvent};

#[derive(Clone, Copy)]
pub struct SpecPair {
    pub wrap_a: ExprId,
    pub wrap_b: ExprId,
    pub ign_a: ExprId,
    pub ign_b: ExprId,
}

pub fn mk_erased_redex(st: &mut State, sort_expr: ExprId) -> Result<ExprId> {
    let bad_arg = st.app(sort_expr, sort_expr)?;
    let erased_fun = st.lam(sort_expr, sort_expr)?;
    st.app(erased_fun, bad_arg)
}

pub struct ProbeKit {
    pub prop: ExprId,
    pub type0: ExprId,
    pub type1: ExprId,
    pub fvar0: ExprId,
    pub fvar1: ExprId,
    pub erased_a: (ExprId, ExprId),
    pub erased_b: (ExprId, ExprId),
    pub type_a: (ExprId, ExprId),
    pub type_b: (ExprId, ExprId),
    pub unequal_a: (ExprId, ExprId),
    pub unequal_b: (ExprId, ExprId),
    pub spec_pair: Option<(String, String, SpecPair)>,
}

impl ProbeKit {
    pub fn build(st: &mut State, events: &[StreamEvent]) -> Result<Self> {
        let zero = st.levels.zero();
        let one = st.level_nat(1)?;
        let two = st.level_nat(2)?;
        let three = st.level_nat(3)?;
        let four = st.level_nat(4)?;
        let prop = st.sort(zero)?;
        let type0 = st.sort(one)?;
        let type1 = st.sort(two)?;
        let type2 = st.sort(three)?;
        let type3 = st.sort(four)?;
        let fvar0 = st
            .exprs
            .fvar(FVarId(0))
            .ok_or(KernelError::ArenaExhausted)?;
        let fvar1 = st
            .exprs
            .fvar(FVarId(1))
            .ok_or(KernelError::ArenaExhausted)?;

        let erased_bad = mk_erased_redex(st, prop)?;
        let erased_alt_0 = mk_erased_redex(st, type0)?;
        let erased_b = if erased_bad.0 & 1 == erased_alt_0.0 & 1 {
            (mk_erased_redex(st, type1)?, type1)
        } else {
            (erased_alt_0, type0)
        };
        let erased_a = (erased_bad, prop);
        assert_ne!(erased_a.0.0 & 1, erased_b.0.0 & 1);

        let (type_a, type_b) = if prop.0 & 1 == type0.0 & 1 {
            ((type1, type2), (type2, type3))
        } else {
            ((prop, type0), (type0, type1))
        };
        assert_ne!(type_a.0.0 & 1, type_b.0.0 & 1);

        let (unequal_a, unequal_b) = if prop.0.max(type0.0) & 1 == type0.0.max(type1.0) & 1 {
            ((prop, type1), (prop, type2))
        } else {
            ((prop, type0), (type0, type1))
        };
        assert_ne!(
            unequal_a.0.0.max(unequal_a.1.0) & 1,
            unequal_b.0.0.max(unequal_b.1.0) & 1
        );

        let mut spec_pair = None;
        for ev in events {
            if let StreamEvent::CheckDecl(DeclRecipe::WrapIgnoreDef {
                name, ignore_fn, ..
            }) = ev
            {
                let prop_arrow_prop = st.pi(prop, prop)?;
                let wrap_c = st.constant(name, &[])?;
                let ign_c = st.constant(ignore_fn, &[])?;
                let wrap_a = st.app(wrap_c, prop)?;
                let wrap_b = st.app(wrap_c, prop_arrow_prop)?;
                let ign_a = st.app(ign_c, prop)?;
                let ign_b_first = st.app(ign_c, prop_arrow_prop)?;
                let ign_b = if wrap_a.0.max(wrap_b.0) & 1 == ign_a.0.max(ign_b_first.0) & 1 {
                    let p2 = st.pi(prop, prop_arrow_prop)?;
                    let p3 = st.pi(prop, p2)?;
                    st.app(ign_c, p3)?
                } else {
                    ign_b_first
                };
                assert_ne!(wrap_a.0.max(wrap_b.0) & 1, ign_a.0.max(ign_b.0) & 1);
                spec_pair = Some((
                    name.clone(),
                    ignore_fn.clone(),
                    SpecPair {
                        wrap_a,
                        wrap_b,
                        ign_a,
                        ign_b,
                    },
                ));
                break;
            }
        }

        Ok(Self {
            prop,
            type0,
            type1,
            fvar0,
            fvar1,
            erased_a,
            erased_b,
            type_a,
            type_b,
            unequal_a,
            unequal_b,
            spec_pair,
        })
    }

    pub fn active_spec(&self, env: &Environment) -> Option<SpecPair> {
        let (wrap_name, ign_name, pair) = self.spec_pair.as_ref()?;
        if env.contains(wrap_name) && env.contains(ign_name) {
            Some(*pair)
        } else {
            None
        }
    }

    pub fn full_caches(&self, env: &Environment) -> SessionCaches {
        let mut caches = SessionCaches::default();
        caches.push_whnf(self.erased_a.0, self.erased_a.1);
        caches.push_whnf(self.erased_b.0, self.erased_b.1);
        caches.push_type(self.type_a.0, self.type_a.1);
        caches.push_type(self.type_b.0, self.type_b.1);
        caches.push_def_eq(self.unequal_a.0, self.unequal_a.1, false);
        caches.push_def_eq(self.unequal_b.0, self.unequal_b.1, false);
        if let Some(sp) = self.active_spec(env) {
            caches.push_def_eq(sp.wrap_a, sp.wrap_b, true);
            caches.push_def_eq(sp.ign_a, sp.ign_b, true);
        }
        caches
    }
}

#[derive(Clone, Default)]
pub struct SessionCaches {
    pub whnf: Vec<(ExprId, ExprId)>,
    pub types: Vec<(ExprId, ExprId)>,
    pub def_eq: Vec<(ExprId, ExprId, bool)>,
}

pub const fn is_even_expr_key(expr: ExprId) -> bool {
    expr.0 & 1 == 0
}

pub fn is_even_pair_key(lhs: ExprId, rhs: ExprId) -> bool {
    lhs.0.max(rhs.0) & 1 == 0
}

pub fn split_by_predicate<T: Copy>(
    entries: &[T],
    mut keep: impl FnMut(T) -> bool,
) -> (Vec<T>, Vec<T>) {
    let mut kept = Vec::new();
    let mut dropped = Vec::new();
    for &item in entries {
        if keep(item) {
            kept.push(item);
        } else {
            dropped.push(item);
        }
    }
    (kept, dropped)
}

impl SessionCaches {
    pub const fn is_empty(&self) -> bool {
        self.whnf.is_empty() && self.types.is_empty() && self.def_eq.is_empty()
    }

    pub fn split_eviction(&self, policy: EvictPolicy) -> (Self, Self) {
        match policy {
            EvictPolicy::All => (Self::default(), self.clone()),
            EvictPolicy::WhnfOnly => (
                Self {
                    whnf: Vec::new(),
                    types: self.types.clone(),
                    def_eq: self.def_eq.clone(),
                },
                Self {
                    whnf: self.whnf.clone(),
                    types: Vec::new(),
                    def_eq: Vec::new(),
                },
            ),
            EvictPolicy::TypeOnly => (
                Self {
                    whnf: self.whnf.clone(),
                    types: Vec::new(),
                    def_eq: self.def_eq.clone(),
                },
                Self {
                    whnf: Vec::new(),
                    types: self.types.clone(),
                    def_eq: Vec::new(),
                },
            ),
            EvictPolicy::SpecOnly => (
                Self {
                    whnf: self.whnf.clone(),
                    types: self.types.clone(),
                    def_eq: Vec::new(),
                },
                Self {
                    whnf: Vec::new(),
                    types: Vec::new(),
                    def_eq: self.def_eq.clone(),
                },
            ),
            EvictPolicy::KeepEveryOther => {
                let (w_keep, w_drop) =
                    split_by_predicate(&self.whnf, |(expr, _)| is_even_expr_key(expr));
                let (t_keep, t_drop) =
                    split_by_predicate(&self.types, |(expr, _)| is_even_expr_key(expr));
                let (d_keep, d_drop) =
                    split_by_predicate(&self.def_eq, |(lhs, rhs, _)| is_even_pair_key(lhs, rhs));
                (
                    Self {
                        whnf: w_keep,
                        types: t_keep,
                        def_eq: d_keep,
                    },
                    Self {
                        whnf: w_drop,
                        types: t_drop,
                        def_eq: d_drop,
                    },
                )
            }
        }
    }

    pub fn push_whnf(&mut self, expr: ExprId, reduced: ExprId) {
        if !self.whnf.contains(&(expr, reduced)) {
            self.whnf.push((expr, reduced));
        }
    }

    pub fn push_type(&mut self, expr: ExprId, ty: ExprId) {
        if !self.types.contains(&(expr, ty)) {
            self.types.push((expr, ty));
        }
    }

    pub fn push_def_eq(&mut self, lhs: ExprId, rhs: ExprId, expected: bool) {
        if !self.def_eq.contains(&(lhs, rhs, expected)) {
            self.def_eq.push((lhs, rhs, expected));
        }
    }
}

pub fn env_with_budget(source: &Environment, max_steps: u64) -> Result<Environment> {
    let mut env = Environment::with_limits(
        AxiomPolicy::standard(),
        Limits {
            max_steps,
            ..Limits::DEFAULT
        },
    );
    for (_, decl) in source.iter() {
        env.insert(decl.clone())?;
    }
    Ok(env)
}

pub fn populate_cache_entries(
    tc: &mut TypeChecker<'_>,
    entries: &SessionCaches,
) -> std::result::Result<(), KernelError> {
    for &(expr, expected) in &entries.whnf {
        assert_eq!(tc.whnf(expr)?, expected);
    }
    for &(expr, expected) in &entries.types {
        assert_eq!(tc.infer_type(expr)?, expected);
    }
    for &(lhs, rhs, expected) in &entries.def_eq {
        assert_eq!(tc.is_def_eq(lhs, rhs)?, expected);
    }
    Ok(())
}

pub fn assert_all_cached_zero_step(
    tc: &mut TypeChecker<'_>,
    entries: &SessionCaches,
) -> Result<()> {
    for &(expr, expected) in &entries.whnf {
        assert_eq!(tc.whnf(expr)?, expected);
    }
    for &(expr, expected) in &entries.types {
        assert_eq!(tc.infer_type(expr)?, expected);
    }
    for &(lhs, rhs, expected) in &entries.def_eq {
        assert_eq!(tc.is_def_eq(lhs, rhs)?, expected);
        assert_eq!(tc.is_def_eq(rhs, lhs)?, expected);
    }
    Ok(())
}

pub fn assert_all_evicted_miss(tc: &mut TypeChecker<'_>, evicted: &SessionCaches) {
    for &(expr, _) in &evicted.whnf {
        assert_eq!(tc.whnf(expr), Err(KernelError::StepLimitExceeded));
    }
    for &(expr, _) in &evicted.types {
        assert_eq!(tc.infer_type(expr), Err(KernelError::StepLimitExceeded));
    }
    for &(lhs, rhs, _) in &evicted.def_eq {
        assert_eq!(tc.is_def_eq(lhs, rhs), Err(KernelError::StepLimitExceeded));
    }
}

fn probe_budget<F>(st: &mut State, budget: u64, run: &mut F) -> Result<Option<Environment>>
where
    F: FnMut(&mut TypeChecker<'_>) -> std::result::Result<(), KernelError>,
{
    let tight_env = env_with_budget(&st.env, budget)?;
    let mut tc = TypeChecker::new(&tight_env, &mut st.names, &mut st.levels, &mut st.exprs);
    let res = run(&mut tc);
    drop(tc);
    match res {
        Ok(()) => Ok(Some(tight_env)),
        Err(KernelError::StepLimitExceeded) => Ok(None),
        Err(other) => Err(other.into()),
    }
}

pub fn exact_budget<F>(st: &mut State, cap: u64, hint: u64, mut run: F) -> Result<Environment>
where
    F: FnMut(&mut TypeChecker<'_>) -> std::result::Result<(), KernelError>,
{
    let mut lo = 1_u64;
    let mut bound = hint.clamp(1, cap.max(1));
    let mut found = None;
    let mut verified_below = false;
    while bound <= cap {
        if let Some(env) = probe_budget(st, bound, &mut run)? {
            found = Some((bound, env));
            break;
        }
        lo = bound.saturating_add(1);
        verified_below = true;
        if bound == cap {
            break;
        }
        bound = bound.saturating_mul(2).min(cap);
    }
    let (mut exact, mut exact_env) = found.ok_or("failed to find exact step boundary")?;
    let mut hi = exact.saturating_sub(1);
    while lo <= hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo).wrapping_shr(1));
        if let Some(env) = probe_budget(st, mid, &mut run)? {
            exact = mid;
            exact_env = env;
            hi = mid.saturating_sub(1);
        } else {
            lo = mid.saturating_add(1);
            verified_below = true;
        }
    }
    if !verified_below || exact <= 1 {
        assert!(probe_budget(st, exact.saturating_sub(1), &mut run)?.is_none());
    }
    Ok(exact_env)
}

pub fn verify_selective_eviction_live(
    fresh: &mut State,
    fresh_probes: &ProbeKit,
    policy: EvictPolicy,
) -> Result<()> {
    let before = fresh_probes.full_caches(&fresh.env);
    let (retained, evicted) = before.split_eviction(policy);
    assert!(
        !evicted.is_empty(),
        "policy {policy:?} must evict at least one warmed entry"
    );
    if policy != EvictPolicy::All {
        assert!(
            !retained.is_empty(),
            "selective policy {policy:?} must retain at least one warmed entry"
        );
    }
    let tight_env = exact_budget(fresh, 1024, 32, |tc| populate_cache_entries(tc, &before))?;
    let mut tc = TypeChecker::new(
        &tight_env,
        &mut fresh.names,
        &mut fresh.levels,
        &mut fresh.exprs,
    );
    populate_cache_entries(&mut tc, &before)?;
    assert_all_cached_zero_step(&mut tc, &before)?;
    tc.evict_caches(policy.to_kernel_policy());
    assert_all_cached_zero_step(&mut tc, &retained)?;
    assert_all_evicted_miss(&mut tc, &evicted);
    assert_all_cached_zero_step(&mut tc, &retained)?;
    if !retained.is_empty() {
        let _ = tc.lctx_mut();
        assert_all_evicted_miss(&mut tc, &retained);
    }
    drop(tc);

    let mut equiv_tc = TypeChecker::new(
        &fresh.env,
        &mut fresh.names,
        &mut fresh.levels,
        &mut fresh.exprs,
    );
    populate_cache_entries(&mut equiv_tc, &before)?;
    equiv_tc.evict_caches(policy.to_kernel_policy());
    populate_cache_entries(&mut equiv_tc, &before)?;
    assert_all_cached_zero_step(&mut equiv_tc, &before)?;
    assert!(equiv_tc.infer_type(fresh_probes.erased_a.0).is_err());
    assert!(equiv_tc.infer_type(fresh_probes.erased_b.0).is_err());
    Ok(())
}

pub fn verify_single_cache_retention_and_clear<F, G>(
    st: &mut State,
    mut warm: F,
    mut verify_extra: G,
) -> Result<()>
where
    F: FnMut(&mut TypeChecker<'_>) -> std::result::Result<(), KernelError>,
    G: FnMut(&mut TypeChecker<'_>) -> Result<()>,
{
    let tight_env = exact_budget(st, 256, 4, &mut warm)?;
    let mut tc = TypeChecker::new(&tight_env, &mut st.names, &mut st.levels, &mut st.exprs);
    warm(&mut tc)?;
    warm(&mut tc)?;
    verify_extra(&mut tc)?;
    let _ = tc.lctx_mut();
    assert_eq!(warm(&mut tc), Err(KernelError::StepLimitExceeded));
    Ok(())
}
