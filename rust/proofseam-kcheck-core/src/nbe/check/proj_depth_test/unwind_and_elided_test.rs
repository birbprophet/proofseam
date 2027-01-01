use alloc::format;

use super::super::super::fail::{Code, Res};
use super::super::super::model::script::{Made, Script};
use super::super::super::state::{Core, Mode, Switches};
use super::super::super::term::{Node, TermId};
use super::super::super::value::Scope;
use super::{REC_SCRIPT, const_term, const_val, named, proj_term_chain, proj_val_chain, with_core};
use crate::limits::Limits;

#[test]
fn ordinary_proj_walk_preserves_nested_attempt_logical_depth() -> Made<()> {
    let text = format!(
        "{REC_SCRIPT}\
         (def g () (-> S Type) (\\ (x S) S))\n\
         (axiom k () (-> (g (f (f (f (f (f (f (f a)))))))) S))\n\
         (axiom w () (g (f (f (f (f (f (f (f b)))))))))\n"
    );
    let script = Script::parse(&text)?;
    let limits = Limits {
        max_depth: 16,
        max_steps: 1 << 16,
        max_nodes: 1 << 16,
    };
    let build = |core: &mut Core<'_>| -> Res<TermId> {
        let s_name = named(core, "S")?;
        let k_term = const_term(core, "k")?;
        let w_term = const_term(core, "w")?;
        let applied = core.make(Node::App(k_term, w_term))?;
        proj_term_chain(core, s_name, applied, 6)
    };
    let measure = |on: Switches| -> Made<(u64, u32, usize, usize)> {
        let mut out = (0_u64, 0_u32, 0_usize, 0_usize);
        with_core(&script, limits, on, |core| {
            let term = build(core)?;
            let before_steps = core.steps;
            let before_held: usize = core.caches.held().into_iter().sum();
            let _ = core.check(term, &Scope::empty(), true)?;
            let steps = core.steps.saturating_sub(before_steps);
            let held = core
                .caches
                .held()
                .into_iter()
                .sum::<usize>()
                .saturating_sub(before_held);
            let conv_cap = core.caches.conv.size();
            let base = Limits {
                max_depth: 16,
                max_steps: 1 << 16,
                max_nodes: 1 << 16,
            };
            let mut lo = 0_u32;
            let mut hi = 1_024_u32;
            while lo < hi {
                let mid = lo.midpoint(hi);
                let ok = with_core(&script, base, on, |probe| {
                    let probe_term = build(probe)?;
                    probe.limits.max_nodes = mid;
                    Ok(probe.check(probe_term, &Scope::empty(), true).is_ok())
                })
                .unwrap_or(false);
                if ok {
                    hi = mid;
                } else {
                    lo = mid.saturating_add(1);
                }
            }
            out = (steps, lo, held, conv_cap);
            Ok(())
        })?;
        Ok(out)
    };
    let all = measure(Switches::ALL)?;
    let none = measure(Switches::NONE)?;
    assert!(
        all.0 <= 1_070 && none.0 <= 1_079,
        "ALL={all:?} NONE={none:?}"
    );
    assert!(all.1 <= 31 && none.1 <= 32, "ALL={all:?} NONE={none:?}");
    assert!(
        all.0 <= none.0 && all.1 <= none.1,
        "ALL={all:?} NONE={none:?}"
    );
    assert!(all.2 <= 19, "ALL={all:?}");
    assert!(all.3 <= 64, "ALL={all:?}");
    Ok(())
}

#[test]
fn warm_cache_proj_unwind_charges_tick_at_exact_step_budget() -> Made<()> {
    let text = format!(
        "{REC_SCRIPT}\
         (def idS () (-> S S) (\\ (x S) x))\n"
    );
    let script = Script::parse(&text)?;
    let limits = Limits {
        max_depth: 64,
        max_steps: 1 << 16,
        max_nodes: 1 << 16,
    };
    with_core(&script, limits, Switches::ALL, |core| {
        let s_name = named(core, "S")?;
        let mk = const_val(core, "S.mk")?;
        let id_s = const_val(core, "idS")?;
        let a_val = const_val(core, "a")?;
        let app = core.heap.app(id_s, a_val)?;
        assert_eq!(core.whnf(app, Mode::Full)?, a_val);
        let wrapped = core.heap.app(mk, app)?;
        let chain2 = proj_val_chain(core, s_name, wrapped, 2)?;
        assert_eq!(core.attempt(2, |c| c.whnf(chain2, Mode::Full))?, None);
        assert_eq!(
            core.attempt(3, |c| c.whnf(chain2, Mode::Full))?,
            Some(chain2)
        );
        Ok(())
    })?;
    with_core(&script, limits, Switches::ALL, |core| {
        let s_name = named(core, "S")?;
        let mk = const_val(core, "S.mk")?;
        let id_s = const_val(core, "idS")?;
        let a_val = const_val(core, "a")?;
        let before_warm: usize = core.caches.held().into_iter().sum();
        let app = core.heap.app(id_s, a_val)?;
        assert_eq!(core.whnf(app, Mode::Full)?, a_val);
        let wrapped = core.heap.app(mk, app)?;
        let chain1024 = proj_val_chain(core, s_name, wrapped, 1_024)?;
        core.limits.max_depth = 2_048;
        assert_eq!(
            core.attempt(1_024, |c| c.whnf(chain1024, Mode::Full))?,
            None
        );
        let held_after = core
            .caches
            .held()
            .into_iter()
            .sum::<usize>()
            .saturating_sub(before_warm);
        assert_eq!(held_after, 1, "held_after={held_after}");
        assert_eq!(
            core.attempt(1_025, |c| c.whnf(chain1024, Mode::Full))?,
            Some(chain1024)
        );
        assert_eq!(core.whnf(chain1024, Mode::Full)?, chain1024);
        Ok(())
    })?;
    Ok(())
}

#[test]
fn elided_proj_depth_constrains_nested_attempt_end_to_end() -> Made<()> {
    let script = Script::parse(REC_SCRIPT)?;
    let limits = Limits {
        max_depth: 64,
        max_steps: 1 << 16,
        max_nodes: 1 << 16,
    };
    for switches in [Switches::ALL, Switches::NONE] {
        let mut inner_steps = 0_u64;
        let mut deep_steps = 0_u64;
        with_core(&script, limits, switches, |core| {
            let s_name = named(core, "S")?;
            let f_val = const_val(core, "f")?;
            let mut left = const_val(core, "a")?;
            let mut right = const_val(core, "b")?;
            for _ in 0..7 {
                left = core.heap.app(f_val, left)?;
                right = core.heap.app(f_val, right)?;
            }
            let lhs = proj_val_chain(core, s_name, left, 8)?;
            let rhs = proj_val_chain(core, s_name, right, 8)?;
            core.limits.max_depth = 10;
            let before = core.steps;
            assert!(!core.conv(lhs, rhs)?);
            deep_steps = core.steps.saturating_sub(before);
            Ok(())
        })?;
        with_core(&script, limits, switches, |core| {
            let s_name = named(core, "S")?;
            let f_val = const_val(core, "f")?;
            let mut left = const_val(core, "a")?;
            let mut right = const_val(core, "b")?;
            for _ in 0..7 {
                left = core.heap.app(f_val, left)?;
                right = core.heap.app(f_val, right)?;
            }
            let lhs = proj_val_chain(core, s_name, left, 8)?;
            let rhs = proj_val_chain(core, s_name, right, 8)?;
            core.limits.max_depth = 64;
            let before = core.steps;
            assert!(!core.conv(lhs, rhs)?);
            inner_steps = core.steps.saturating_sub(before);
            Ok(())
        })?;
        assert!(deep_steps > 0 && inner_steps > 0);
        with_core(&script, limits, switches, |core| {
            core.nested(|c, _| {
                c.elided_depth = 5;
                c.limits.max_depth = 7;
                assert_eq!(c.attempt(64, Core::enter)?, Some(()));
                c.limits.max_depth = 6;
                assert_eq!(c.attempt(64, Core::enter)?, None);
                c.elided_depth = 0;
                Ok(())
            })
        })?;
    }
    Ok(())
}

#[test]
fn speculative_and_pending_proj_hold_depth_through_projected_type() -> Made<()> {
    let text = format!(
        "{REC_SCRIPT}\
         (def SAlias () Type S)\n"
    );
    let script = Script::parse(&text)?;
    let limits = Limits {
        max_depth: 2,
        max_steps: 1 << 16,
        max_nodes: 1 << 16,
    };
    for switches in [Switches::ALL, Switches::NONE] {
        with_core(&script, limits, switches, |core| {
            let s_name = named(core, "S")?;
            let alias = const_val(core, "SAlias")?;
            let local = core.heap.local(0, alias)?;
            let local_term = core.local_term(local)?;
            let t_chain = proj_term_chain(core, s_name, local_term, 2)?;
            let v_chain = proj_val_chain(core, s_name, local, 2)?;
            assert_eq!(
                core.attempt(64, |c| c
                    .check(t_chain, &Scope::empty(), true)
                    .map(|t| t.ty)),
                Ok(None)
            );
            assert_eq!(core.attempt(64, |c| c.infer(v_chain)), Ok(None));
            core.caches.begin_pending();
            assert_eq!(core.infer(v_chain), Err(Code::DEPTH));
            core.caches.end_pending();
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn machine_proj_unwind_charges_depth_for_non_proj_applications() -> Made<()> {
    let text = format!(
        "{REC_SCRIPT}\
         (def idS () (-> S S) (\\ (x S) x))\n"
    );
    let script = Script::parse(&text)?;
    for switches in [Switches::ALL, Switches::NONE] {
        for max_depth in [2_u32, 4, 8] {
            let limits = Limits {
                max_depth: 64,
                max_steps: 1 << 16,
                max_nodes: 1 << 16,
            };
            with_core(&script, limits, switches, |core| {
                let s_name = named(core, "S")?;
                let mk = const_val(core, "S.mk")?;
                let id_s = const_val(core, "idS")?;
                let mut cur = const_val(core, "a")?;
                for _ in 0..10 {
                    let applied = core.heap.app(id_s, cur)?;
                    let wrapped = core.heap.app(mk, applied)?;
                    cur = proj_val_chain(core, s_name, wrapped, 2)?;
                }
                core.limits.max_depth = max_depth;
                assert_eq!(core.whnf(cur, Mode::Full), Err(Code::DEPTH));
                Ok(())
            })?;
        }
    }
    Ok(())
}
