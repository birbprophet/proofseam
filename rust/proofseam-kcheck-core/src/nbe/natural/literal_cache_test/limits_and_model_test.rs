use alloc::format;
use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail};
use super::super::super::model::script::{LIMITS, Made, Random, Script, Session};
use super::super::super::state::{Core, Mode, Side, Switches};
use super::super::super::term::TermId;
use super::super::super::value::Val;
use super::super::super::words::Word;
use super::{
    ARITHMETIC, CHAR_DECL, CHAR_OF_NAT, FAMILIES, STR_IND, TEXT, TOP, base_script, inside_ok,
    intern_lit, rec_app, session_with,
};
use crate::limits::Limits;

#[test]
fn adversarial_schemas_and_tight_budgets_fail_closed_monotonically() -> Made<()> {
    let valid_tape = [FAMILIES, ARITHMETIC, TEXT].concat();
    let missing_of_list = [
        FAMILIES,
        ARITHMETIC,
        CHAR_DECL,
        CHAR_OF_NAT,
        "(data String () 0 0 0 - Type ((String.mk 1 (-> ((@ List 0) Char) String)))
           ((String.rec (u) n 1 1 ((m (-> String (S u))) (f (! (l ((@ List 0) Char)) (m (String.mk l))))) (! (t String) (m t)) ((String.mk 1 (\\ (l ((@ List 0) Char)) (f l)))))))",
    ]
    .concat();
    let bad_of_nat = [
        FAMILIES,
        ARITHMETIC,
        CHAR_DECL,
        "(def Char.ofNat () (-> Nat Nat) (\\ (n Nat) n))",
        STR_IND,
    ]
    .concat();

    for (label, tape, expect_ok) in [
        ("positive_control", valid_tape, true),
        ("missing_of_list", missing_of_list, false),
        ("bad_of_nat", bad_of_nat, false),
    ] {
        let script = Script::parse(&tape)?;
        for switches in [Switches::ALL, Switches::NONE] {
            let mut session = session_with(&script, switches, LIMITS)?;
            let lit = intern_lit(&mut session, Word::Str, "abc")?;
            let own = &mut session.own.store;
            let mut outcome: Made<()> = Ok(());
            session
                .checker
                .inside(own, |core| {
                    outcome = (|| {
                        let lit_val = core.eval(lit, &TOP).map_err(|e| format!("{e:?}"))?;
                        let res = core.check(lit, &TOP, true);
                        if expect_ok {
                            assert!(res.is_ok(), "{label}: {res:?}");
                            let _ = core.literal_form(lit_val).map_err(|e| format!("{e:?}"))?;
                            assert_eq!(
                                core.caches.get(Side::Literal, lit_val) != Val::NONE,
                                switches == Switches::ALL
                            );
                        } else {
                            assert!(res.is_err(), "{label}: expected rejection");
                            if label == "missing_of_list" {
                                assert!(core.literal_form(lit_val).is_err());
                                assert_eq!(core.caches.get(Side::Literal, lit_val), Val::NONE);
                            }
                        }
                        Ok(())
                    })();
                })
                .map_err(|e| format!("{e:?}"))?;
            outcome?;
        }
    }

    check_tight_budgets()
}

fn check_tight_budgets() -> Made<()> {
    let script = base_script()?;
    let payload = "abcdefghij";
    let mut base_steps = 0_u64;
    let mut base_nodes = 0_usize;
    let mut base_depth = 0_u32;
    let mut head_steps = 0_u64;
    let mut head_nodes = 0_usize;
    let mut head_depth = 0_u32;
    for (switches, is_head) in [(Switches::NONE, false), (Switches::ALL, true)] {
        let limits = Limits {
            max_steps: 200_000,
            max_nodes: 200_000,
            max_depth: 256,
        };
        let mut session = session_with(&script, switches, limits)?;
        let lit = intern_lit(&mut session, Word::Str, payload)?;
        inside_ok(&mut session, |core| {
            let nodes_start = core.heap.size();
            let term = rec_app(core, Word::Str, lit)?;
            let lit_val = core.eval(lit, &TOP).map_err(|e| format!("{e:?}"))?;
            let checked = core.check(term, &TOP, true).map_err(|e| format!("{e:?}"))?;
            core.steps = 0;
            let mut max_depth = 0_u32;
            for _ in 0..8 {
                let _ = core.expose_literal(lit_val).map_err(|e| format!("{e:?}"))?;
                let _ = core
                    .nested(|c, base| c.run(checked.value, base, Mode::Full, None))
                    .map_err(|e| format!("{e:?}"))?;
                max_depth = max_depth.max(core.depth);
            }
            if is_head {
                head_steps = core.steps;
                head_nodes = core.heap.size().saturating_sub(nodes_start);
                head_depth = max_depth;
            } else {
                base_steps = core.steps;
                base_nodes = core.heap.size().saturating_sub(nodes_start);
                base_depth = max_depth;
            }
            Ok(())
        })?;
    }
    assert!(head_steps <= base_steps);
    assert!(head_steps <= 58);
    assert!(head_nodes <= base_nodes);
    assert!(head_depth <= base_depth);

    let mut head_tight = session_with(&script, Switches::ALL, LIMITS)?;
    let lit = intern_lit(&mut head_tight, Word::Str, payload)?;
    inside_ok(&mut head_tight, |core| {
        let lit_val = core.eval(lit, &TOP).map_err(|e| format!("{e:?}"))?;
        let tight_steps = Limits {
            max_steps: 2,
            ..LIMITS
        };
        core.limits = tight_steps;
        core.ceiling = 2;
        core.steps = 0;
        let fail = core.literal_form(lit_val);
        assert!(matches!(fail, Err(Code::STEPS)));
        assert_eq!(core.caches.get(Side::Literal, lit_val), Val::NONE);

        core.limits = Limits {
            max_steps: base_steps.saturating_sub(1).max(head_steps),
            max_nodes: LIMITS.max_nodes,
            max_depth: base_depth.saturating_add(1),
        };
        core.ceiling = core.limits.max_steps;
        core.steps = 0;
        let ok_form = core.literal_form(lit_val).map_err(|e| format!("{e:?}"))?;
        assert_eq!(core.caches.get(Side::Literal, lit_val), ok_form);
        for _ in 0..8 {
            let _ = core.expose_literal(lit_val).map_err(|e| format!("{e:?}"))?;
        }
        assert!(core.steps <= core.limits.max_steps);
        Ok(())
    })
}

fn try_with_nodes(
    core: &Core<'_>,
    lit: TermId,
    full: usize,
    max_nodes: u32,
    exact_steps: u64,
) -> Made<bool> {
    let mut trial = Core::new(
        core.tables,
        core.library,
        Limits {
            max_steps: exact_steps,
            max_nodes,
            max_depth: 1,
        },
        Switches::ALL,
        core.v320,
        None,
    );
    trial.look_back(full);
    let trial_lit = trial.eval(lit, &TOP).map_err(|e| format!("{e:?}"))?;
    trial.steps = 0;
    match trial.literal_form(trial_lit) {
        Ok(form) => {
            assert_eq!(trial.steps, exact_steps);
            assert_eq!(trial.caches.get(Side::Literal, trial_lit), form);
            Ok(true)
        }
        Err(err) => {
            assert_eq!(err.fail(trial.fault), Fail::Nodes);
            assert_eq!(trial.caches.get(Side::Literal, trial_lit), Val::NONE);
            Ok(false)
        }
    }
}

fn assert_node_limits(
    core: &Core<'_>,
    lit: TermId,
    full: usize,
    base_slots: usize,
    exact_steps: u64,
    exact_size_delta: usize,
) -> Made<()> {
    let ceiling = u32::try_from(base_slots.saturating_add(exact_size_delta))
        .map_err(|_| "node limit overflow")?;
    let start = u32::try_from(base_slots.saturating_add(1)).map_err(|_| "node limit overflow")?;
    let mut found_cliff = false;
    for max_nodes in start..=ceiling {
        let ok = try_with_nodes(core, lit, full, max_nodes, exact_steps)?;
        if ok {
            assert!(max_nodes > start);
            assert!(!try_with_nodes(
                core,
                lit,
                full,
                max_nodes.saturating_sub(1),
                exact_steps
            )?);
            found_cliff = true;
            break;
        }
    }
    assert!(found_cliff);
    Ok(())
}

fn assert_cold_exact(
    script: &Script,
    word: Word,
    payload: &str,
    exact_steps: u64,
    exact_size_delta: usize,
) -> Made<()> {
    let mut session = session_with(script, Switches::ALL, LIMITS)?;
    let lit = intern_lit(&mut session, word, payload)?;
    inside_ok(&mut session, |core| {
        let full = core.visible;
        let lit_val = core.eval(lit, &TOP).map_err(|e| format!("{e:?}"))?;
        core.limits.max_steps = exact_steps.saturating_sub(1);
        core.ceiling = core.limits.max_steps;
        core.steps = 0;
        assert!(matches!(core.literal_form(lit_val), Err(Code::STEPS)));
        assert_eq!(core.caches.get(Side::Literal, lit_val), Val::NONE);

        core.reset();
        core.limits = LIMITS;
        core.ceiling = LIMITS.max_steps;
        core.steps = 0;
        let lit_val = core.eval(lit, &TOP).map_err(|e| format!("{e:?}"))?;
        let base_slots = core.heap.size();
        core.limits.max_steps = exact_steps;
        core.ceiling = exact_steps;
        core.steps = 0;
        let form = core.literal_form(lit_val).map_err(|e| format!("{e:?}"))?;
        assert_eq!(core.steps, exact_steps);
        assert_eq!(
            core.heap.size().saturating_sub(base_slots),
            exact_size_delta
        );
        assert_eq!(core.caches.get(Side::Literal, lit_val), form);

        core.limits.max_steps = 0;
        core.ceiling = 0;
        core.steps = 0;
        let warm = core.literal_form(lit_val).map_err(|e| format!("{e:?}"))?;
        assert_eq!(warm, form);
        assert_eq!(core.steps, 0);
        assert_eq!(
            core.heap.size().saturating_sub(base_slots),
            exact_size_delta
        );

        core.reset();
        core.limits = LIMITS;
        core.ceiling = LIMITS.max_steps;
        core.steps = 0;
        let lit_val = core.eval(lit, &TOP).map_err(|e| format!("{e:?}"))?;
        core.limits.max_steps = exact_steps;
        core.ceiling = exact_steps;
        core.limits.max_depth = 0;
        core.steps = 0;
        let deep_fail = core.nested(|c, _| c.expose_literal(lit_val));
        assert!(matches!(deep_fail, Err(Code::DEPTH)));
        assert_eq!(core.caches.get(Side::Literal, lit_val), Val::NONE);

        core.limits.max_depth = 1;
        core.steps = 0;
        let deep_ok = core
            .nested(|c, _| c.expose_literal(lit_val))
            .map_err(|e| format!("{e:?}"))?;
        assert_eq!(core.caches.get(Side::Literal, lit_val), deep_ok);
        assert_eq!(core.steps, exact_steps);

        assert_node_limits(core, lit, full, base_slots, exact_steps, exact_size_delta)
    })
}

#[test]
fn exact_cold_budget_and_node_depth_limits_fail_closed() -> Made<()> {
    let script = base_script()?;
    assert_cold_exact(&script, Word::Str, "a", 1, 11)?;
    assert_cold_exact(&script, Word::Bytes, "41", 1, 14)?;
    assert_cold_exact(&script, Word::Str, "abcdefghij", 10, 52)?;
    Ok(())
}

#[test]
fn warm_literal_cache_rejects_bad_of_nat_schema_and_accepts_repaired() -> Made<()> {
    let bad_of_nat = [
        FAMILIES,
        ARITHMETIC,
        CHAR_DECL,
        "(def Char.ofNat () (-> Nat Nat) (\\ (n Nat) n))",
        STR_IND,
    ]
    .concat();
    let repaired = [FAMILIES, ARITHMETIC, CHAR_DECL, CHAR_OF_NAT, STR_IND].concat();

    for (label, tape, expect_ok) in [
        ("bad_of_nat", bad_of_nat, false),
        ("repaired", repaired, true),
    ] {
        let script = Script::parse(&tape)?;
        for switches in [Switches::ALL, Switches::NONE] {
            let mut session = session_with(&script, switches, LIMITS)?;
            let lit = intern_lit(&mut session, Word::Str, "abc")?;
            inside_ok(&mut session, |core| {
                let lit_val = core.eval(lit, &TOP).map_err(|e| format!("{e:?}"))?;
                let form = core.literal_form(lit_val).map_err(|e| format!("{e:?}"))?;
                assert_eq!(
                    core.caches.get(Side::Literal, lit_val),
                    if switches == Switches::ALL {
                        form
                    } else {
                        Val::NONE
                    }
                );
                let res = core.check(lit, &TOP, true);
                if expect_ok {
                    assert!(res.is_ok(), "{label} ({switches:?}): {res:?}");
                } else {
                    assert!(
                        matches!(res, Err(code) if matches!(code.fail(core.fault), Fail::Mismatch(_))),
                        "{label} ({switches:?}): expected Mismatch, got {res:?}"
                    );
                }
                Ok(())
            })?;
        }
    }
    Ok(())
}

#[test]
fn random_literal_cache_model_matches_uncached_oracle() -> Made<()> {
    let script = base_script()?;
    let mut fast = session_with(&script, Switches::ALL, LIMITS)?;
    let mut slow = session_with(&script, Switches::NONE, LIMITS)?;
    let mut rng = Random::new(0x81a5_370e_a5e1_u64);
    let mut full = 0_usize;
    let own = &mut fast.own.store;
    fast.checker
        .inside(own, |core| {
            full = core.visible;
        })
        .map_err(|e| format!("{e:?}"))?;

    let mut ops = Vec::new();
    for step in 0..160_u32 {
        let op = rng.below(5);
        let vis = rng.below(full.saturating_add(1));
        let (word, text) = if step.checked_rem(3) == Some(0) {
            (Word::Bytes, format!("{step:04x}"))
        } else {
            (Word::Str, format!("l{}", step.checked_rem(5).unwrap_or(0)))
        };
        let ft = intern_lit(&mut fast, word, &text)?;
        let st = intern_lit(&mut slow, word, &text)?;
        ops.push((op, vis, ft, st));
    }

    let run = |session: &mut Session, cached: bool| -> Made<Vec<Result<(), Fail>>> {
        let mut out = Vec::new();
        let own = &mut session.own.store;
        session
            .checker
            .inside(own, |core| {
                for &(op, vis, ft, st) in &ops {
                    let term = if cached { ft } else { st };
                    match op {
                        0..=1 => {
                            let res = core.eval(term, &TOP).and_then(|v| core.expose_literal(v));
                            out.push(res.map(|_| ()).map_err(|c| c.fail(core.fault)));
                            if !cached && let Ok(v) = core.eval(term, &TOP) {
                                assert_eq!(core.caches.get(Side::Literal, v), Val::NONE);
                            }
                        }
                        2 => {
                            core.look_back(vis);
                        }
                        3 => {
                            core.reset();
                            assert_eq!(core.caches.held().iter().sum::<usize>(), 0);
                        }
                        _ => {
                            core.caches.begin_pending();
                            let _ = core.eval(term, &TOP).and_then(|v| core.literal_form(v));
                            core.caches.end_pending();
                        }
                    }
                }
            })
            .map_err(|e| format!("{e:?}"))?;
        Ok(out)
    };
    let fast_out = run(&mut fast, true)?;
    let slow_out = run(&mut slow, false)?;
    assert_eq!(fast_out, slow_out);
    Ok(())
}
