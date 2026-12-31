use std::collections::BTreeSet;

use proofseam_kcheck_core::check::{CacheEvictionPolicy, KernelError, TypeChecker};
use proofseam_kcheck_core::env::Environment;
use proofseam_kcheck_core::expr::{BinderInfo, ExprId, FVarId};
use proofseam_kcheck_core::level::NameId;
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::subst::LocalContext;

use super::Result;
use super::probes::{
    ProbeKit, SessionCaches, assert_all_cached_zero_step, env_with_budget, exact_steps_for_checker,
    is_even_expr_key, is_even_pair_key, populate_cache_entries,
    verify_single_cache_retention_and_clear,
};
use super::state::{DeclRecipe, State, build_decl};

#[derive(Clone, Copy)]
pub(crate) struct SevenCacheProbes {
    pub(crate) erased_bad: ExprId,
    pub(crate) erased_alt: ExprId,
    pub(crate) erased_third: ExprId,
    pub(crate) prop: ExprId,
    pub(crate) type0: ExprId,
    pub(crate) type1: ExprId,
    pub(crate) inferred_sort: ExprId,
    pub(crate) eq_pair: (ExprId, ExprId),
    pub(crate) spec_pair: (ExprId, ExprId),
    pub(crate) neq_pair: (ExprId, ExprId),
}

pub(crate) fn warm_all_seven_caches(
    tc: &mut TypeChecker<'_>,
    p: SevenCacheProbes,
) -> std::result::Result<(), KernelError> {
    assert_eq!(tc.whnf(p.erased_bad)?, p.prop);
    assert_eq!(tc.whnf_core(p.erased_alt, false)?, p.type0);
    assert_eq!(tc.whnf_core(p.erased_third, true)?, p.type1);
    assert_eq!(tc.infer_type(p.prop)?, p.type0);
    assert!(!tc.is_prop(p.inferred_sort)?);
    assert!(tc.is_def_eq(p.eq_pair.0, p.eq_pair.1)?);
    assert!(!tc.is_def_eq(p.neq_pair.0, p.neq_pair.1)?);
    Ok(())
}

pub(crate) fn assert_seven_caches_after_evict(
    tc: &mut TypeChecker<'_>,
    p: SevenCacheProbes,
    policy: CacheEvictionPolicy,
) -> Result<()> {
    let whnf_kept = match policy {
        CacheEvictionPolicy::TypeOnly | CacheEvictionPolicy::DefEqOnly => (true, true, true),
        CacheEvictionPolicy::WhnfOnly | CacheEvictionPolicy::All => (false, false, false),
        CacheEvictionPolicy::RetainEvenKeys => (
            is_even_expr_key(p.erased_bad),
            is_even_expr_key(p.erased_alt),
            is_even_expr_key(p.erased_third),
        ),
    };
    let type_kept = match policy {
        CacheEvictionPolicy::WhnfOnly | CacheEvictionPolicy::DefEqOnly => (true, true),
        CacheEvictionPolicy::TypeOnly | CacheEvictionPolicy::All => (false, false),
        CacheEvictionPolicy::RetainEvenKeys => {
            (is_even_expr_key(p.prop), is_even_expr_key(p.inferred_sort))
        }
    };
    let defeq_kept = match policy {
        CacheEvictionPolicy::WhnfOnly | CacheEvictionPolicy::TypeOnly => (true, true),
        CacheEvictionPolicy::DefEqOnly | CacheEvictionPolicy::All => (false, false),
        CacheEvictionPolicy::RetainEvenKeys => (
            is_even_pair_key(p.eq_pair.0, p.eq_pair.1),
            is_even_pair_key(p.neq_pair.0, p.neq_pair.1),
        ),
    };
    if whnf_kept.0 {
        assert_eq!(tc.whnf(p.erased_bad)?, p.prop);
    } else {
        assert_eq!(tc.whnf(p.erased_bad), Err(KernelError::StepLimitExceeded));
    }
    if whnf_kept.1 {
        assert_eq!(tc.whnf_core(p.erased_alt, false)?, p.type0);
    } else {
        assert_eq!(
            tc.whnf_core(p.erased_alt, false),
            Err(KernelError::StepLimitExceeded)
        );
    }
    if whnf_kept.2 {
        assert_eq!(tc.whnf_core(p.erased_third, true)?, p.type1);
    } else {
        assert_eq!(
            tc.whnf_core(p.erased_third, true),
            Err(KernelError::StepLimitExceeded)
        );
    }
    if type_kept.0 {
        assert_eq!(tc.infer_type(p.prop)?, p.type0);
    } else {
        assert_eq!(tc.infer_type(p.prop), Err(KernelError::StepLimitExceeded));
    }
    if type_kept.1 {
        assert!(!tc.is_prop(p.inferred_sort)?);
    } else {
        assert_eq!(
            tc.is_prop(p.inferred_sort),
            Err(KernelError::StepLimitExceeded)
        );
    }
    if defeq_kept.0 {
        assert!(tc.is_def_eq(p.eq_pair.0, p.eq_pair.1)?);
        assert!(tc.is_def_eq(p.eq_pair.1, p.eq_pair.0)?);
    } else {
        assert_eq!(
            tc.is_def_eq(p.eq_pair.0, p.eq_pair.1),
            Err(KernelError::StepLimitExceeded)
        );
    }
    if defeq_kept.1 {
        assert!(!tc.is_def_eq(p.neq_pair.0, p.neq_pair.1)?);
        assert!(!tc.is_def_eq(p.neq_pair.1, p.neq_pair.0)?);
    } else {
        assert_eq!(
            tc.is_def_eq(p.neq_pair.0, p.neq_pair.1),
            Err(KernelError::StepLimitExceeded)
        );
    }
    Ok(())
}

pub(crate) fn verify_seven_caches_selective_policies(
    st: &mut State,
    p: SevenCacheProbes) -> Result<(,
)> {
    let exact_k = exact_steps_for_checker(st, 512, |tc| warm_all_seven_caches(tc, p))?;
    for policy in [
        CacheEvictionPolicy::WhnfOnly,
        CacheEvictionPolicy::TypeOnly,
        CacheEvictionPolicy::DefEqOnly,
        CacheEvictionPolicy::RetainEvenKeys,
        CacheEvictionPolicy::All,
    ] {
        let tight_env = env_with_budget(&st.env, exact_k)?;
        let mut tc = TypeChecker::new(&tight_env, &mut st.names, &mut st.levels, &mut st.exprs);
        warm_all_seven_caches(&mut tc, p)?;
        warm_all_seven_caches(&mut tc, p)?;
        tc.evict_caches(policy);
        assert_seven_caches_after_evict(&mut tc, p, policy)?;
        let _ = tc.lctx_mut();
        assert_seven_caches_after_evict(&mut tc, p, CacheEvictionPolicy::All)?;
    }
    Ok(())
}

pub(crate) fn verify_all_seven_caches_live(st: &mut State, p: SevenCacheProbes) -> Result<()> {
    verify_seven_caches_selective_policies(st, p)?;
    verify_single_cache_retention_and_clear(
        st,
        |tc| {
            assert_eq!(tc.whnf(p.erased_bad)?, p.prop);
            Ok(())
        },
        |tc| {
            assert_eq!(tc.whnf(p.erased_alt), Err(KernelError::StepLimitExceeded));
            Ok(())
        },
    )?;
    verify_single_cache_retention_and_clear(
        st,
        |tc| {
            assert_eq!(tc.whnf_core(p.erased_bad, true)?, p.prop);
            Ok(())
        },
        |tc| {
            assert_eq!(
                tc.whnf_core(p.erased_bad, false),
                Err(KernelError::StepLimitExceeded)
            );
            Ok(())
        },
    )?;
    verify_single_cache_retention_and_clear(
        st,
        |tc| {
            assert_eq!(tc.whnf_core(p.erased_bad, false)?, p.prop);
            Ok(())
        },
        |tc| {
            assert_eq!(tc.whnf_core(p.erased_bad, true)?, p.prop);
            Ok(())
        },
    )?;
    verify_single_cache_retention_and_clear(
        st,
        |tc| {
            assert!(!tc.is_prop(p.prop)?);
            Ok(())
        },
        |tc| {
            assert_eq!(tc.infer_type(p.prop), Err(KernelError::StepLimitExceeded));
            Ok(())
        },
    )?;
    verify_single_cache_retention_and_clear(
        st,
        |tc| {
            assert_eq!(tc.infer_type(p.prop)?, p.type0);
            Ok(())
        },
        |tc| {
            assert!(!tc.is_prop(p.prop)?);
            Ok(())
        },
    )?;
    verify_single_cache_retention_and_clear(
        st,
        |tc| {
            assert!(tc.is_def_eq(p.eq_pair.0, p.eq_pair.1)?);
            Ok(())
        },
        |tc| {
            assert!(tc.is_def_eq(p.eq_pair.1, p.eq_pair.0)?);
            assert_eq!(
                tc.is_def_eq(p.spec_pair.0, p.spec_pair.1),
                Err(KernelError::StepLimitExceeded)
            );
            Ok(())
        },
    )?;
    verify_single_cache_retention_and_clear(
        st,
        |tc| {
            assert!(!tc.is_def_eq(p.neq_pair.0, p.neq_pair.1)?);
            Ok(())
        },
        |tc| {
            assert!(!tc.is_def_eq(p.neq_pair.1, p.neq_pair.0)?);
            Ok(())
        },
    )?;
    Ok(())
}

pub(crate) fn build_fresh_state(accepted: &[&DeclRecipe], limits: Limits) -> Result<State> {
    let mut fresh = State::with_limits(limits);
    for prev in accepted {
        let prev_decl = build_decl(&mut fresh, prev)?;
        fresh.check_insert(prev_decl)?;
    }
    Ok(fresh)
}

pub(crate) fn probe_persistent_caches(
    tc: &mut TypeChecker<'_>,
    env_ref: &Environment,
    probes: &ProbeKit,
    caches: &mut SessionCaches,
) -> Result<()> {
    let full = probes.full_caches(env_ref);
    populate_cache_entries(tc, &full)?;
    assert!(tc.infer_type(probes.erased_a.0).is_err());
    assert!(tc.infer_type(probes.erased_b.0).is_err());
    for &(expr, reduced) in &full.whnf {
        caches.push_whnf(expr, reduced);
    }
    for &(expr, ty) in &full.types {
        caches.push_type(expr, ty);
    }
    for &(lhs, rhs, expected) in &full.def_eq {
        assert_eq!(tc.is_def_eq(rhs, lhs)?, expected);
        caches.push_def_eq(lhs, rhs, expected);
    }
    Ok(())
}

pub(crate) fn probe_lctx_cache_invalidation(
    tc: &mut TypeChecker<'_>,
    probes: &ProbeKit) -> Result<(,
)> {
    *tc.lctx_mut() = LocalContext::new();
    let fv0 = tc
        .lctx_mut()
        .push_ldecl(NameId(0), probes.type0, probes.prop, false)
        .ok_or(KernelError::ArenaExhausted)?;
    let fv1 = tc
        .lctx_mut()
        .push_cdecl(NameId(0), probes.prop, BinderInfo::Default)
        .ok_or(KernelError::ArenaExhausted)?;
    assert_eq!(fv0, FVarId(0));
    assert_eq!(fv1, FVarId(1));

    assert_eq!(tc.whnf(probes.fvar0)?, probes.prop);
    assert_eq!(tc.whnf_core(probes.fvar0, true)?, probes.prop);
    assert_eq!(tc.whnf_core(probes.fvar0, false)?, probes.prop);
    assert_eq!(tc.infer_type(probes.fvar0)?, probes.type0);
    assert!(tc.is_prop(probes.fvar1)?);
    assert!(tc.is_def_eq(probes.fvar0, probes.prop)?);
    assert!(!tc.is_def_eq(probes.fvar0, probes.type0)?);

    *tc.lctx_mut() = LocalContext::new();
    let fv0_new = tc
        .lctx_mut()
        .push_ldecl(NameId(0), probes.type1, probes.type0, false)
        .ok_or(KernelError::ArenaExhausted)?;
    let fv1_new = tc
        .lctx_mut()
        .push_cdecl(NameId(0), probes.type0, BinderInfo::Default)
        .ok_or(KernelError::ArenaExhausted)?;
    assert_eq!(fv0_new, FVarId(0));
    assert_eq!(fv1_new, FVarId(1));

    assert_eq!(tc.whnf(probes.fvar0)?, probes.type0);
    assert_eq!(tc.whnf_core(probes.fvar0, true)?, probes.type0);
    assert_eq!(tc.whnf_core(probes.fvar0, false)?, probes.type0);
    assert_eq!(tc.infer_type(probes.fvar0)?, probes.type1);
    assert!(!tc.is_prop(probes.fvar1)?);
    assert!(!tc.is_def_eq(probes.fvar0, probes.prop)?);
    assert!(tc.is_def_eq(probes.fvar0, probes.type0)?);

    tc.lctx_mut().truncate(0);
    assert_eq!(
        tc.infer_type(probes.fvar0),
        Err(KernelError::UnknownFVar { fvar: FVarId(0) })
    );
    Ok(())
}

pub(crate) fn env_decl_names(env: &Environment) -> BTreeSet<String> {
    env.iter().map(|(name, _)| String::from(name)).collect()
}

pub(crate) fn verify_retained_caches_against_fresh(
    tc: &mut TypeChecker<'_>,
    env_ref: &Environment,
    probes: &ProbeKit,
    caches: &SessionCaches,
    fresh: &mut State,
    fresh_probes: &ProbeKit,
) -> Result<()> {
    assert_all_cached_zero_step(tc, caches)?;
    assert_eq!(
        env_decl_names(env_ref),
        fresh.decl_names(),
        "eviction environment names diverged from fresh"
    );
    assert_eq!(
        env_ref.counts(),
        fresh.env.counts(),
        "eviction environment counts diverged from fresh"
    );
    let mut fresh_tc = TypeChecker::new(
        &fresh.env,
        &mut fresh.names,
        &mut fresh.levels,
        &mut fresh.exprs,
    );
    assert_eq!(tc.whnf(probes.erased_a.0)?, probes.erased_a.1);
    assert_eq!(
        fresh_tc.whnf(fresh_probes.erased_a.0)?,
        fresh_probes.erased_a.1
    );
    assert_eq!(tc.whnf(probes.erased_b.0)?, probes.erased_b.1);
    assert_eq!(
        fresh_tc.whnf(fresh_probes.erased_b.0)?,
        fresh_probes.erased_b.1
    );
    assert_eq!(
        tc.infer_type(probes.erased_a.0).is_ok(),
        fresh_tc.infer_type(fresh_probes.erased_a.0).is_ok()
    );
    assert_eq!(tc.infer_type(probes.type_a.0)?, probes.type_a.1);
    assert_eq!(
        fresh_tc.infer_type(fresh_probes.type_a.0)?,
        fresh_probes.type_a.1
    );
    if let (Some(sp), Some(fsp)) = (
        probes.active_spec(env_ref),
        fresh_probes.active_spec(&fresh.env),
    ) {
        assert_eq!(
            tc.is_def_eq(sp.wrap_a, sp.wrap_b)?,
            fresh_tc.is_def_eq(fsp.wrap_a, fsp.wrap_b)?
        );
        assert_eq!(
            tc.is_def_eq(sp.ign_a, sp.ign_b)?,
            fresh_tc.is_def_eq(fsp.ign_a, fsp.ign_b)?
        );
    }
    Ok(())
}
