use std::collections::BTreeSet;

use proofseam_kcheck_core::check::{KernelError, TypeChecker};
use proofseam_kcheck_core::env::{Declaration, ReducibilityHint, Safety};
use proofseam_kcheck_core::expr::{ExprId, FVarId};
use proofseam_kcheck_core::level::NameId;
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::subst::LocalContext;

use super::probes::mk_erased_redex;
use super::seven_caches::{SevenCacheProbes, verify_all_seven_caches_live};
use super::state::{DeclRecipe, EvictPolicy, State, StreamEvent, build_decl, mk_header};
use super::stream_runner::run_stream_differential;
use super::{Result, SEED_COUNT, seed_count};

pub(crate) struct Rng(pub(crate) u64);

impl Rng {
    pub(crate) const fn next_u32(&mut self) -> u32 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        u32::from_le_bytes([
            self.0.to_le_bytes()[4],
            self.0.to_le_bytes()[5],
            self.0.to_le_bytes()[6],
            self.0.to_le_bytes()[7],
        ])
    }
}

pub(crate) fn next_recipe(
    rng: &mut Rng,
    seed: u32,
    step: u32,
    u: &str,
    v: &str,
    ignore_name: &str,
    accepted_targets: &mut Vec<String>,
) -> DeclRecipe {
    let name = format!("D_{seed}_{step}");
    match rng.next_u32() & 15 {
        0..=2 => {
            let target_idx = usize::try_from(rng.next_u32() & 1).unwrap_or(0);
            let target = accepted_targets
                .get(target_idx)
                .cloned()
                .unwrap_or_else(|| format!("Base_{seed}"));
            let next = DeclRecipe::ValidConstRef {
                name: name.clone(),
                param: String::from(u),
                target,
                height: (rng.next_u32() & 7).saturating_add(2),
            };
            accepted_targets.push(name);
            next
        }
        3 => DeclRecipe::UnivParamMismatch {
            name,
            declared: String::from(v),
            used: String::from(u),
        },
        4 => DeclRecipe::UnknownConstRef {
            name,
            missing: format!("Ghost_{seed}_{step}"),
        },
        5 => DeclRecipe::BadSortSelfType {
            name,
            param: String::from(u),
        },
        6 => DeclRecipe::ValidPropTheorem { name },
        7 => DeclRecipe::BadNonPropTheorem { name },
        8 => DeclRecipe::ErasedIllTypedDef { name },
        9 => DeclRecipe::UnsafeDef { name },
        10 => DeclRecipe::DisallowedAxiom {
            name: format!("sorryAx_{seed}_{step}"),
        },
        11 => DeclRecipe::SpecDefEqProof {
            name,
            ignore_fn: String::from(ignore_name),
        },
        12 => {
            let dup_name = accepted_targets
                .first()
                .cloned()
                .unwrap_or_else(|| format!("Base_{seed}"));
            DeclRecipe::ValidSortDef {
                name: dup_name,
                param: String::from(u),
                height: 1,
            }
        }
        13 => DeclRecipe::DeepNestedLam {
            name,
            depth: (rng.next_u32() & 3).saturating_add(1),
        },
        14 => DeclRecipe::ValidSortDef {
            name,
            param: String::from(v),
            height: (rng.next_u32() & 5).saturating_add(1),
        },
        _ => DeclRecipe::UnivParamMismatch {
            name,
            declared: String::from(u),
            used: String::from(v),
        },
    }
}

pub(crate) const ALL_POLICIES: [EvictPolicy; 5] = [
    EvictPolicy::All,
    EvictPolicy::WhnfOnly,
    EvictPolicy::TypeOnly,
    EvictPolicy::SpecOnly,
    EvictPolicy::KeepEveryOther,
];

pub(crate) fn generate_seed_stream(seed: u32) -> Vec<StreamEvent> {
    let mut rng = Rng(u64::from(seed)
        .wrapping_mul(0x9e37_79b9_7f4a_7c15)
        .wrapping_add(175));
    let u_idx = (rng.next_u32() & 3).saturating_add(1);
    let v_idx = u_idx.saturating_add(1);
    let u = format!("u{u_idx}");
    let v = format!("u{v_idx}");
    let ignore_name = format!("Ign_{seed}");
    let wrap_name = format!("WrapIgn_{seed}");
    let base_name = format!("Base_{seed}");
    let reuse_name = format!("Reuse_{seed}");
    let ign_height = (rng.next_u32() & 3).saturating_add(1);

    let mut events = vec![
        StreamEvent::CheckDecl(DeclRecipe::ValidSortDef {
            name: base_name.clone(),
            param: u.clone(),
            height: 1,
        }),
        StreamEvent::CheckDecl(DeclRecipe::IgnoreConstDef {
            name: ignore_name.clone(),
            height: ign_height,
        }),
        StreamEvent::CheckDecl(DeclRecipe::WrapIgnoreDef {
            name: wrap_name,
            ignore_fn: ignore_name.clone(),
            height: ign_height.saturating_add(1),
        }),
        StreamEvent::CheckDecl(DeclRecipe::BadSortSelfType {
            name: reuse_name.clone(),
            param: u.clone(),
        }),
        StreamEvent::CheckDecl(DeclRecipe::ValidConstRef {
            name: reuse_name.clone(),
            param: u.clone(),
            target: base_name.clone(),
            height: 2,
        }),
    ];

    let mut accepted_targets = vec![base_name, reuse_name];
    for step in 0..18_u32 {
        let recipe = next_recipe(
            &mut rng,
            seed,
            step,
            &u,
            &v,
            &ignore_name,
            &mut accepted_targets,
        );
        events.push(StreamEvent::CheckDecl(recipe));
        if step & 3 == 3 {
            let pol_idx = usize::try_from(seed.saturating_add(step))
                .unwrap_or(0)
                .checked_rem(ALL_POLICIES.len())
                .unwrap_or(0);
            if let Some(&policy) = ALL_POLICIES.get(pol_idx) {
                events.push(StreamEvent::Evict(policy));
            }
        }
    }
    events
}

pub(crate) fn expected_recipe_accept(recipe: &DeclRecipe, accepted: &BTreeSet<String>) -> bool {
    match recipe {
        DeclRecipe::ValidSortDef { name, .. }
        | DeclRecipe::ValidPropTheorem { name }
        | DeclRecipe::IgnoreConstDef { name, .. }
        | DeclRecipe::DeepNestedLam { name, .. } => !accepted.contains(name),
        DeclRecipe::ValidConstRef { name, target, .. } => {
            !accepted.contains(name) && accepted.contains(target)
        }
        DeclRecipe::WrapIgnoreDef {
            name, ignore_fn, ..
        }
        | DeclRecipe::SpecDefEqProof { name, ignore_fn } => {
            !accepted.contains(name) && accepted.contains(ignore_fn)
        }
        DeclRecipe::BadSortSelfType { .. }
        | DeclRecipe::UnknownConstRef { .. }
        | DeclRecipe::UnivParamMismatch { .. }
        | DeclRecipe::BadNonPropTheorem { .. }
        | DeclRecipe::ErasedIllTypedDef { .. }
        | DeclRecipe::UnsafeDef { .. }
        | DeclRecipe::DisallowedAxiom { .. } => false,
    }
}

pub(crate) fn recipe_name(recipe: &DeclRecipe) -> &str {
    match recipe {
        DeclRecipe::ValidSortDef { name, .. }
        | DeclRecipe::BadSortSelfType { name, .. }
        | DeclRecipe::UnknownConstRef { name, .. }
        | DeclRecipe::UnivParamMismatch { name, .. }
        | DeclRecipe::ValidConstRef { name, .. }
        | DeclRecipe::BadNonPropTheorem { name }
        | DeclRecipe::ValidPropTheorem { name }
        | DeclRecipe::ErasedIllTypedDef { name }
        | DeclRecipe::UnsafeDef { name }
        | DeclRecipe::DisallowedAxiom { name }
        | DeclRecipe::IgnoreConstDef { name, .. }
        | DeclRecipe::WrapIgnoreDef { name, .. }
        | DeclRecipe::SpecDefEqProof { name, .. }
        | DeclRecipe::DeepNestedLam { name, .. } => name,
    }
}

pub(crate) fn multi_seed_declaration_stream_differential() -> Result<()> {
    let seeds = seed_count(SEED_COUNT)?;
    let seeds_usize = usize::try_from(seeds)?;
    let mut total_accepted = 0_usize;
    let mut total_rejected = 0_usize;
    let mut seen_policies = BTreeSet::new();
    for seed in 0..seeds {
        let events = generate_seed_stream(seed);
        let outcome = run_stream_differential(&events, Limits::DEFAULT)?;
        let decl_recipes: Vec<&DeclRecipe> = events
            .iter()
            .filter_map(|ev| match ev {
                StreamEvent::CheckDecl(r) => Some(r),
                StreamEvent::Evict(_) => None,
            })
            .collect();
        assert_eq!(outcome.verdicts.len(), decl_recipes.len());
        assert_eq!(outcome.evictions_applied.len(), 4);
        for policy in outcome.evictions_applied {
            seen_policies.insert(policy);
        }
        let mut accepted_names = BTreeSet::new();
        for (&recipe, &actual) in decl_recipes.iter().zip(&outcome.verdicts) {
            let expected = expected_recipe_accept(recipe, &accepted_names);
            assert_eq!(actual, expected, "seed {seed} recipe {recipe:?}");
            if actual {
                accepted_names.insert(String::from(recipe_name(recipe)));
            }
        }
        let accepted = outcome.verdicts.iter().filter(|&&ok| ok).count();
        let rejected = outcome.verdicts.len().saturating_sub(accepted);
        assert!(accepted >= 4, "seed {seed} accepted too few: {accepted}");
        assert!(rejected >= 1, "seed {seed} rejected none");
        total_accepted = total_accepted.saturating_add(accepted);
        total_rejected = total_rejected.saturating_add(rejected);
    }
    if seeds >= 2 {
        assert_eq!(seen_policies.len(), 5);
    } else {
        assert_eq!(seen_policies.len(), 4);
    }
    assert!(total_accepted >= seeds_usize.saturating_mul(4));
    assert!(total_rejected >= seeds_usize);
    if seeds >= SEED_COUNT {
        assert!(total_accepted >= 350 && total_rejected >= 300);
    }
    Ok(())
}

pub(crate) fn multi_seed_step_and_depth_exhaustion_rollback() -> Result<()> {
    let seeds = seed_count(SEED_COUNT)?;
    for seed in 0..seeds {
        let tight_depth = Limits {
            max_depth: 5,
            max_steps: 200,
            ..Limits::DEFAULT
        };
        let depth_events = vec![
            StreamEvent::CheckDecl(DeclRecipe::ValidSortDef {
                name: format!("OkA_{seed}"),
                param: String::from("u"),
                height: 1,
            }),
            StreamEvent::CheckDecl(DeclRecipe::DeepNestedLam {
                name: format!("TooDeep_{seed}"),
                depth: 12,
            }),
            StreamEvent::CheckDecl(DeclRecipe::ValidSortDef {
                name: format!("TooDeep_{seed}"),
                param: String::from("u"),
                height: 1,
            }),
            StreamEvent::CheckDecl(DeclRecipe::ValidConstRef {
                name: format!("OkB_{seed}"),
                param: String::from("u"),
                target: format!("TooDeep_{seed}"),
                height: 2,
            }),
        ];
        let depth_outcome = run_stream_differential(&depth_events, tight_depth)?;
        assert_eq!(depth_outcome.verdicts, vec![true, false, true, true]);

        let tight_steps = Limits {
            max_depth: 64,
            max_steps: 10,
            ..Limits::DEFAULT
        };
        let step_events = vec![
            StreamEvent::CheckDecl(DeclRecipe::ValidSortDef {
                name: format!("StepOk_{seed}"),
                param: String::from("u"),
                height: 1,
            }),
            StreamEvent::CheckDecl(DeclRecipe::DeepNestedLam {
                name: format!("TooManySteps_{seed}"),
                depth: 20,
            }),
            StreamEvent::CheckDecl(DeclRecipe::ValidSortDef {
                name: format!("TooManySteps_{seed}"),
                param: String::from("u"),
                height: 1,
            }),
        ];
        let step_outcome = run_stream_differential(&step_events, tight_steps)?;
        assert_eq!(step_outcome.verdicts, vec![true, false, true]);

        let mut probe = State::with_limits(tight_depth);
        let deep_decl = build_decl(
            &mut probe,
            &DeclRecipe::DeepNestedLam {
                name: format!("ProbeDeep_{seed}"),
                depth: 12,
            },
        )?;
        assert_eq!(
            probe.check_insert(deep_decl),
            Err(KernelError::DepthLimitExceeded)
        );
        assert!(probe.env.is_empty());

        let mut step_probe = State::with_limits(tight_steps);
        let steps_decl = build_decl(
            &mut step_probe,
            &DeclRecipe::DeepNestedLam {
                name: format!("ProbeSteps_{seed}"),
                depth: 20,
            },
        )?;
        assert_eq!(
            step_probe.check_insert(steps_decl),
            Err(KernelError::StepLimitExceeded)
        );
        assert!(step_probe.env.is_empty());
    }
    Ok(())
}

pub(crate) fn check_persistent_fvar_invalidation(
    st: &mut State,
    prop: ExprId,
    type0: ExprId,
    type1: ExprId,
) -> Result<()> {
    let fv_expr = st
        .exprs
        .fvar(FVarId(0))
        .ok_or(KernelError::ArenaExhausted)?;
    let mut tc2 = TypeChecker::new(&st.env, &mut st.names, &mut st.levels, &mut st.exprs);
    let fv1 = tc2
        .lctx_mut()
        .push_ldecl(NameId(0), type0, prop, false)
        .ok_or(KernelError::ArenaExhausted)?;
    assert_eq!(fv1, FVarId(0));
    assert_eq!(tc2.whnf(fv_expr)?, prop);
    assert_eq!(tc2.infer_type(fv_expr)?, type0);
    *tc2.lctx_mut() = LocalContext::new();
    let fv2 = tc2
        .lctx_mut()
        .push_ldecl(NameId(0), type1, type0, false)
        .ok_or(KernelError::ArenaExhausted)?;
    assert_eq!(fv2, FVarId(0));
    assert_eq!(tc2.whnf(fv_expr)?, type0);
    assert_eq!(tc2.infer_type(fv_expr)?, type1);
    assert!(!tc2.is_def_eq(fv_expr, prop)?);
    tc2.lctx_mut().truncate(0);
    assert_eq!(
        tc2.infer_type(fv_expr),
        Err(KernelError::UnknownFVar { fvar: FVarId(0) })
    );
    Ok(())
}

pub(crate) fn check_persistent_seed_caches(seed: u32) -> Result<()> {
    let mut rng = Rng(u64::from(seed)
        .wrapping_mul(0x517c_c1b7_2722_0a95)
        .wrapping_add(7));
    let height = (rng.next_u32() & 7).saturating_add(1);
    let u_lvl = (rng.next_u32() & 3).saturating_add(1);

    let mut st = State::default();
    let zero = st.levels.zero();
    let one = st.level_nat(1)?;
    let two = st.level_nat(2)?;
    let high = st.level_nat(u_lvl.saturating_add(1))?;
    let high_succ = st.levels.succ(high).ok_or(KernelError::ArenaExhausted)?;

    let prop = st.sort(zero)?;
    let type0 = st.sort(one)?;
    let type1 = st.sort(two)?;
    let sort_high = st.sort(high)?;
    let sort_high_succ = st.sort(high_succ)?;
    let b0 = st.bvar(0)?;

    let ignore_ty = st.pi(sort_high_succ, type0)?;
    let ignore_val = st.lam(sort_high_succ, prop)?;
    st.check_insert(Declaration::Definition {
        header: mk_header("Ignore", &[], ignore_ty),
        value: ignore_val,
        hints: ReducibilityHint::Regular(height),
        safety: Safety::Safe,
        all: vec![String::from("Ignore")],
    })?;

    let keep_ty = st.pi(sort_high_succ, sort_high_succ)?;
    let keep_val = st.lam(sort_high_succ, b0)?;
    st.check_insert(Declaration::Definition {
        header: mk_header("Keep", &[], keep_ty),
        value: keep_val,
        hints: ReducibilityHint::Regular(height),
        safety: Safety::Safe,
        all: vec![String::from("Keep")],
    })?;

    let ignore_c = st.constant("Ignore", &[])?;
    let wrap_body = st.app(ignore_c, b0)?;
    let wrap_ty = st.pi(sort_high_succ, type0)?;
    let wrap_val = st.lam(sort_high_succ, wrap_body)?;
    st.check_insert(Declaration::Definition {
        header: mk_header("WrapIgnore", &[], wrap_ty),
        value: wrap_val,
        hints: ReducibilityHint::Regular(height.saturating_add(1)),
        safety: Safety::Safe,
        all: vec![String::from("WrapIgnore")],
    })?;

    let wrap_c = st.constant("WrapIgnore", &[])?;
    let keep_c = st.constant("Keep", &[])?;
    let wrap_a = st.app(wrap_c, prop)?;
    let wrap_b = st.app(wrap_c, sort_high)?;
    let ign_a = st.app(ignore_c, prop)?;
    let ign_b = st.app(ignore_c, sort_high)?;
    let keep_a = st.app(keep_c, prop)?;
    let keep_b = st.app(keep_c, sort_high)?;

    let erased_bad = mk_erased_redex(&mut st, prop)?;
    let erased_alt = mk_erased_redex(&mut st, type0)?;
    let erased_third = mk_erased_redex(&mut st, type1)?;
    let seven = st.level_nat(7)?;
    let inferred_sort = st.sort(seven)?;

    verify_all_seven_caches_live(
        &mut st,
        SevenCacheProbes {
            erased_bad,
            erased_alt,
            erased_third,
            prop,
            type0,
            type1,
            inferred_sort,
            eq_pair: (wrap_a, wrap_b),
            spec_pair: (ign_a, ign_b),
            neq_pair: (keep_a, keep_b),
        },
    )?;

    let mut tc = TypeChecker::new(&st.env, &mut st.names, &mut st.levels, &mut st.exprs);
    assert_eq!(tc.whnf(erased_bad)?, prop);
    assert!(tc.infer_type(prop).is_ok());
    assert!(tc.infer_type(erased_bad).is_err());

    assert!(tc.is_def_eq(wrap_a, wrap_b)?);
    assert!(tc.is_def_eq(ign_a, ign_b)?);
    assert!(tc.is_def_eq(ign_a, ign_b)?);
    assert!(tc.is_def_eq(ign_b, ign_a)?);
    assert!(!tc.is_def_eq(keep_a, keep_b)?);
    assert!(!tc.is_def_eq(keep_a, keep_b)?);
    assert!(tc.is_def_eq(keep_a, keep_a)?);
    drop(tc);

    check_persistent_fvar_invalidation(&mut st, prop, type0, type1)
}

pub(crate) fn multi_seed_persistent_checker_cache_and_spec_isolation() -> Result<()> {
    let seeds = seed_count(SEED_COUNT)?;
    for seed in 0..seeds {
        check_persistent_seed_caches(seed)?;
    }
    Ok(())
}
