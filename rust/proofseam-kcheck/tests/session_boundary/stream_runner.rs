use std::fmt::{self, Write as _};
use std::hash::{DefaultHasher, Hasher as _};

use proofseam_kcheck_core::check::{KernelError, TypeChecker};
use proofseam_kcheck_core::env::{Declaration, Environment};
use proofseam_kcheck_core::limits::Limits;

use super::Result;
use super::probes::{
    ProbeKit, SessionCaches, assert_all_cached_zero_step, verify_selective_eviction_live,
};
use super::seven_caches::{
    build_fresh_state, probe_lctx_cache_invalidation, probe_persistent_caches,
    verify_retained_caches_against_fresh,
};
use super::state::{DeclRecipe, EvictPolicy, State, StreamEvent, build_decl};

struct DebugHasher(DefaultHasher);

impl fmt::Write for DebugHasher {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.0.write(s.as_bytes());
        Ok(())
    }
}

fn env_digest(env: &Environment) -> Result<u64> {
    let mut hasher = DebugHasher(DefaultHasher::new());
    write!(hasher, "{env:?}")?;
    Ok(hasher.0.finish())
}

pub struct StreamOutcome {
    pub verdicts: Vec<bool>,
    pub evictions_applied: Vec<EvictPolicy>,
}

pub fn assert_env_parity(persistent: &State, fresh: &State, label: &str) {
    assert_eq!(
        persistent.decl_names(),
        fresh.decl_names(),
        "{label}: environment names diverged"
    );
    assert_eq!(
        persistent.env.counts(),
        fresh.env.counts(),
        "{label}: environment counts diverged"
    );
}

pub fn commit_pending_insert<'a>(
    persistent: &mut State,
    step_idx: usize,
    recipe: &'a DeclRecipe,
    decl: Declaration,
    accepted_recipes: &mut Vec<&'a DeclRecipe>,
    limits: Limits,
) -> Result<bool> {
    let decl_name = String::from(decl.name());
    let before = persistent.snapshot();
    let persist_ok = !persistent.levels.exhausted() && persistent.env.insert(decl).is_ok();
    if !persist_ok {
        persistent.assert_unchanged(&before, &decl_name);
    }
    let mut fresh = build_fresh_state(accepted_recipes, limits)?;
    let fresh_decl = build_decl(&mut fresh, recipe)?;
    let fresh_res = fresh.check_insert(fresh_decl);
    let fresh_ok = fresh_res.is_ok();
    assert_eq!(
        persist_ok, fresh_ok,
        "step {step_idx} ({decl_name}): persistent={persist_ok}, fresh={fresh_res:?}"
    );
    assert_env_parity(persistent, &fresh, &format!("step {step_idx}"));
    if persist_ok {
        accepted_recipes.push(recipe);
    }
    Ok(persist_ok)
}

pub fn prebuild_decls(st: &mut State, events: &[StreamEvent]) -> Result<Vec<Option<Declaration>>> {
    let mut built = Vec::with_capacity(events.len());
    for ev in events {
        match ev {
            StreamEvent::CheckDecl(recipe) => built.push(Some(build_decl(st, recipe)?)),
            StreamEvent::Evict(_) => built.push(None),
        }
    }
    Ok(built)
}

pub fn assert_rejected_against_fresh(
    env_ref: &Environment,
    accepted_recipes: &[&DeclRecipe],
    recipe: &DeclRecipe,
    limits: Limits,
    cursor: usize,
    decl_name: &str,
    persist_err: &KernelError,
) -> Result<()> {
    let mut fresh = build_fresh_state(accepted_recipes, limits)?;
    let fresh_decl = build_decl(&mut fresh, recipe)?;
    let fresh_res = fresh.check_insert(fresh_decl);
    assert!(
        fresh_res.is_err(),
        "step {cursor} ({decl_name}): persistent={persist_err:?}, fresh={fresh_res:?}"
    );
    assert_eq!(env_ref.counts(), fresh.env.counts());
    Ok(())
}

pub enum EpochStop<'a> {
    Done,
    Insert(usize, &'a DeclRecipe, Declaration),
    ResetBudget,
}

pub struct SessionRun<'a> {
    pub events: &'a [StreamEvent],
    pub limits: Limits,
    pub probes: ProbeKit,
    pub built_decls: Vec<Option<Declaration>>,
    pub verdicts: Vec<bool>,
    pub evictions_applied: Vec<EvictPolicy>,
    pub accepted_recipes: Vec<&'a DeclRecipe>,
    pub caches: SessionCaches,
    pub cursor: usize,
}

impl<'a> SessionRun<'a> {
    pub fn handle_evict(
        &mut self,
        tc: &mut TypeChecker<'_>,
        env_ref: &Environment,
        policy: EvictPolicy,
        epoch_warmed: &mut bool,
    ) -> Result<()> {
        if self.limits == Limits::DEFAULT && !*epoch_warmed {
            probe_persistent_caches(tc, env_ref, &self.probes, &mut self.caches)?;
            *epoch_warmed = true;
        }
        self.evictions_applied.push(policy);
        self.cursor = self.cursor.saturating_add(1);
        if self.limits == Limits::DEFAULT {
            let mut fresh = build_fresh_state(&self.accepted_recipes, self.limits)?;
            let fresh_probes = ProbeKit::build(&mut fresh, self.events)?;
            verify_retained_caches_against_fresh(
                tc,
                env_ref,
                &self.probes,
                &self.caches,
                &mut fresh,
                &fresh_probes,
            )?;
            verify_selective_eviction_live(&mut fresh, &fresh_probes, policy)?;
        }
        tc.evict_caches(policy.to_kernel_policy());
        let (retained, _) = self.caches.split_eviction(policy);
        self.caches = retained;
        if self.limits == Limits::DEFAULT {
            assert_all_cached_zero_step(tc, &self.caches)?;
            *epoch_warmed = !self.caches.is_empty();
        }
        Ok(())
    }

    pub fn run_epoch(&mut self, persistent: &mut State) -> Result<EpochStop<'a>> {
        let env_ref = &persistent.env;
        let mut tc = TypeChecker::new(
            env_ref,
            &mut persistent.names,
            &mut persistent.levels,
            &mut persistent.exprs,
        );
        self.caches = SessionCaches::default();
        let mut epoch_warmed = false;
        while let Some(ev) = self.events.get(self.cursor) {
            match ev {
                StreamEvent::CheckDecl(recipe) => {
                    let decl = self
                        .built_decls
                        .get_mut(self.cursor)
                        .and_then(Option::take)
                        .ok_or("missing prebuilt declaration")?;
                    let decl_name = String::from(decl.name());
                    let before_counts = env_ref.counts();
                    let before_len = env_ref.len();
                    let before_digest = env_digest(env_ref)?;
                    let verdict = tc.check_decl(&decl);
                    assert_eq!(env_ref.counts(), before_counts, "checking {decl_name}");
                    assert_eq!(env_ref.len(), before_len, "checking {decl_name}");
                    assert_eq!(env_digest(env_ref)?, before_digest, "checking {decl_name}");
                    match verdict {
                        Ok(()) => {
                            if self.limits == Limits::DEFAULT {
                                probe_persistent_caches(
                                    &mut tc,
                                    env_ref,
                                    &self.probes,
                                    &mut self.caches,
                                )?;
                                assert_all_cached_zero_step(&mut tc, &self.caches)?;
                                probe_lctx_cache_invalidation(&mut tc, &self.probes)?;
                            }
                            let step_idx = self.cursor;
                            self.cursor = self.cursor.saturating_add(1);
                            return Ok(EpochStop::Insert(step_idx, recipe, decl));
                        }
                        Err(err) => {
                            assert_rejected_against_fresh(
                                env_ref,
                                &self.accepted_recipes,
                                recipe,
                                self.limits,
                                self.cursor,
                                &decl_name,
                                &err,
                            )?;
                            let step_exhausted = matches!(err, KernelError::StepLimitExceeded);
                            if self.limits == Limits::DEFAULT && !step_exhausted {
                                probe_persistent_caches(
                                    &mut tc,
                                    env_ref,
                                    &self.probes,
                                    &mut self.caches,
                                )?;
                                epoch_warmed = true;
                            }
                            self.verdicts.push(false);
                            self.cursor = self.cursor.saturating_add(1);
                            if step_exhausted {
                                return Ok(EpochStop::ResetBudget);
                            }
                        }
                    }
                }
                StreamEvent::Evict(policy) => {
                    self.handle_evict(&mut tc, env_ref, *policy, &mut epoch_warmed)?;
                }
            }
        }
        Ok(EpochStop::Done)
    }
}

pub fn run_stream_differential(events: &[StreamEvent], limits: Limits) -> Result<StreamOutcome> {
    let mut persistent = State::with_limits(limits);
    let probes = ProbeKit::build(&mut persistent, events)?;
    let built_decls = prebuild_decls(&mut persistent, events)?;
    let mut run = SessionRun {
        events,
        limits,
        probes,
        built_decls,
        verdicts: Vec::new(),
        evictions_applied: Vec::new(),
        accepted_recipes: Vec::new(),
        caches: SessionCaches::default(),
        cursor: 0,
    };

    loop {
        let before = persistent.snapshot();
        let stop = run.run_epoch(&mut persistent)?;
        persistent.assert_unchanged(&before, &format!("epoch before step {}", run.cursor));
        match stop {
            EpochStop::Done => break,
            EpochStop::ResetBudget => {}
            EpochStop::Insert(step_idx, recipe, decl) => {
                let ok = commit_pending_insert(
                    &mut persistent,
                    step_idx,
                    recipe,
                    decl,
                    &mut run.accepted_recipes,
                    limits,
                )?;
                run.verdicts.push(ok);
            }
        }
    }

    Ok(StreamOutcome {
        verdicts: run.verdicts,
        evictions_applied: run.evictions_applied,
    })
}
