use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail};
use super::super::super::model::script::{LIMITS, Made, Random};
use super::super::super::state::{Core, Switches};
use super::super::super::term::{Node, TermId};
use super::super::super::value::Val;
use super::super::super::words::Word;
use super::{base_script, check_term, intern_lit, literal_verified, session_with};
use crate::limits::Limits;

#[test]
fn schema_bits_stay_independent_and_clear_on_reset_pending_and_rollback() -> Made<()> {
    let script = base_script()?;
    let mut session = session_with(&script, Switches::ALL, LIMITS)?;
    let mut oracle = session_with(&script, Switches::NONE, LIMITS)?;

    let str_term = intern_lit(&mut session, Word::Str, "hello")?;
    let bytes_term = intern_lit(&mut session, Word::Bytes, "0aff")?;
    let warm_str = intern_lit(&mut session, Word::Str, "warm")?;
    let warm_bytes = intern_lit(&mut session, Word::Bytes, "dead")?;
    let probe_str = intern_lit(&mut session, Word::Str, "probe")?;
    let probe_bytes = intern_lit(&mut session, Word::Bytes, "beef")?;

    let ref_str = intern_lit(&mut oracle, Word::Str, "probe")?;
    let ref_bytes = intern_lit(&mut oracle, Word::Bytes, "beef")?;

    let mut full = 0_usize;
    let own = &mut session.own.store;
    session
        .checker
        .inside(own, |core| {
            full = core.visible;
            assert!(!literal_verified(core, Word::Str));
            assert!(!literal_verified(core, Word::Bytes));
            assert!(check_term(core, str_term).is_ok());
            assert!(literal_verified(core, Word::Str));
            assert!(!literal_verified(core, Word::Bytes));
            assert!(check_term(core, bytes_term).is_ok());
            assert!(literal_verified(core, Word::Str));
            assert!(literal_verified(core, Word::Bytes));

            core.reset();
            assert!(!literal_verified(core, Word::Str));
            assert!(!literal_verified(core, Word::Bytes));
            assert_eq!(core.caches.held().iter().sum::<usize>(), 0);

            assert!(check_term(core, bytes_term).is_ok());
            assert!(!literal_verified(core, Word::Str));
            assert!(literal_verified(core, Word::Bytes));

            core.caches.begin_pending();
            assert!(!literal_verified(core, Word::Str));
            assert!(!literal_verified(core, Word::Bytes));
            assert!(check_term(core, str_term).is_ok());
            assert!(check_term(core, bytes_term).is_ok());
            assert!(!literal_verified(core, Word::Str));
            assert!(!literal_verified(core, Word::Bytes));
            core.caches.end_pending();
            assert!(!literal_verified(core, Word::Str));
            assert!(!literal_verified(core, Word::Bytes));

            assert!(check_term(core, str_term).is_ok());
            assert!(check_term(core, bytes_term).is_ok());
            assert!(literal_verified(core, Word::Str));
            assert!(literal_verified(core, Word::Bytes));
        })
        .map_err(|e| format!("{e:?}"))?;

    let mut seen_bytes_rejected = false;
    let mut seen_str_rejected = false;
    for visible in (0..full).rev() {
        let mut s_res = Ok((Val::NONE, Val::NONE));
        let mut b_res = Ok((Val::NONE, Val::NONE));
        let mut s_fault = 0;
        let own = &mut session.own.store;
        session
            .checker
            .inside(own, |core| {
                core.look_back(full);
                assert!(check_term(core, warm_str).is_ok());
                assert!(check_term(core, warm_bytes).is_ok());
                assert!(literal_verified(core, Word::Str));
                assert!(literal_verified(core, Word::Bytes));
                core.look_back(visible);
                assert!(!literal_verified(core, Word::Str));
                assert!(!literal_verified(core, Word::Bytes));
                s_res = check_term(core, probe_str);
                b_res = check_term(core, probe_bytes);
                s_fault = core.fault;
                seen_str_rejected |= s_res.is_err();
                seen_bytes_rejected |= b_res.is_err();
            })
            .map_err(|e| format!("{e:?}"))?;

        let mut ref_s = Ok((Val::NONE, Val::NONE));
        let mut ref_b = Ok((Val::NONE, Val::NONE));
        let mut ref_fault = 0;
        let ref_own = &mut oracle.own.store;
        oracle
            .checker
            .inside(ref_own, |ref_core| {
                ref_core.look_back(visible);
                ref_s = check_term(ref_core, ref_str);
                ref_b = check_term(ref_core, ref_bytes);
                ref_fault = ref_core.fault;
            })
            .map_err(|e| format!("{e:?}"))?;

        assert_eq!(
            s_res.map(|_| ()).map_err(|c| c.fail(s_fault)),
            ref_s.map(|_| ()).map_err(|c| c.fail(ref_fault))
        );
        assert_eq!(
            b_res.map(|_| ()).map_err(|c| c.fail(s_fault)),
            ref_b.map(|_| ()).map_err(|c| c.fail(ref_fault))
        );
    }
    assert!(seen_str_rejected);
    assert!(seen_bytes_rejected);
    Ok(())
}

#[test]
fn existing_var_types_entries_stay_intact_across_literal_checks() -> Made<()> {
    let script = base_script()?;
    let mut session = session_with(&script, Switches::ALL, LIMITS)?;
    let str_terms: Vec<TermId> = (0..32_u32)
        .map(|i| intern_lit(&mut session, Word::Str, &format!("s{i}")))
        .collect::<Made<_>>()?;
    let bytes_terms: Vec<TermId> = (0..32_u32)
        .map(|i| intern_lit(&mut session, Word::Bytes, &format!("{i:04x}")))
        .collect::<Made<_>>()?;
    let mut outcome: Made<()> = Ok(());
    let own = &mut session.own.store;
    session
        .checker
        .inside(own, |core| {
            outcome = (|| {
                let nat_name = core.word(Word::Nat);
                let nat = core
                    .make(Node::Const {
                        name: nat_name,
                        levels: 0,
                    })
                    .map_err(|e| format!("{e:?}"))?;
                let first = core.var(nat).map_err(|e| format!("{e:?}"))?;
                let vars_before = core.heap.vars_len();
                let var_types_before = core.var_types.len();
                let level_before = core.fresh_level;
                for (&s, &b) in str_terms.iter().zip(&bytes_terms) {
                    assert!(check_term(core, s).is_ok());
                    assert!(check_term(core, b).is_ok());
                    assert_eq!(core.heap.vars_len(), vars_before);
                    assert_eq!(core.var_types.len(), var_types_before);
                    assert_eq!(core.fresh_level, level_before);
                    assert_eq!(core.var_type(first).map_err(|e| format!("{e:?}"))?, nat);
                }
                Ok(())
            })();
        })
        .map_err(|e| format!("{e:?}"))?;
    outcome
}

fn sweep_steps(
    core: &mut Core<'_>,
    word: Word,
    cold_term: TermId,
    warm_term: TermId,
    prime_term: TermId,
    sweep_term: TermId,
    hit_terms: &[TermId],
) -> (u64, u64) {
    core.steps = 0;
    core.ceiling = core.limits.max_steps;
    assert!(check_term(core, cold_term).is_ok());
    let fast_exact = core.steps;
    assert!(literal_verified(core, word));

    core.steps = 0;
    core.ceiling = core.limits.max_steps;
    assert!(check_term(core, warm_term).is_ok());
    let warm_exact = core.steps;
    assert!(warm_exact < fast_exact);

    for limit in 0..=fast_exact.saturating_add(1) {
        core.reset();
        let (vars_b, vt_b, lvl_b) = (core.heap.vars_len(), core.var_types.len(), core.fresh_level);
        core.limits.max_steps = limit;
        core.ceiling = limit;
        core.steps = 0;
        let res = check_term(core, sweep_term);
        assert_eq!(
            (core.heap.vars_len(), core.var_types.len(), core.fresh_level),
            (vars_b, vt_b, lvl_b)
        );
        if limit < fast_exact {
            assert!(matches!(res, Err(Code::STEPS)));
            assert!(!literal_verified(core, word));
        } else {
            assert!(res.is_ok());
            assert!(literal_verified(core, word));
        }
    }

    core.reset();
    core.limits.max_steps = 50_000;
    core.ceiling = 50_000;
    core.steps = 0;
    assert!(check_term(core, prime_term).is_ok());
    assert!(literal_verified(core, word));

    for (idx, &term) in hit_terms.iter().enumerate() {
        let limit = u64::try_from(idx).unwrap_or(u64::MAX);
        if limit > warm_exact.saturating_add(1) {
            break;
        }
        let (vars_b, vt_b, lvl_b) = (core.heap.vars_len(), core.var_types.len(), core.fresh_level);
        core.limits.max_steps = limit;
        core.ceiling = limit;
        core.steps = 0;
        let res = check_term(core, term);
        assert_eq!(
            (core.heap.vars_len(), core.var_types.len(), core.fresh_level),
            (vars_b, vt_b, lvl_b)
        );
        if limit < warm_exact {
            assert!(matches!(res, Err(Code::STEPS)));
        } else {
            assert!(res.is_ok());
        }
    }
    (fast_exact, warm_exact)
}

#[test]
fn tight_max_steps_boundaries_fail_closed_without_caching_or_leaking() -> Made<()> {
    let script = base_script()?;
    let cold_limits = Limits {
        max_steps: 50_000,
        ..LIMITS
    };
    for word in [Word::Str, Word::Bytes] {
        let mut fast = session_with(&script, Switches::ALL, cold_limits)?;
        let mut slow = session_with(&script, Switches::NONE, cold_limits)?;
        let (p1, p2, p3, p4) = if word == Word::Str {
            ("cold", "warm", "sweep", "prime")
        } else {
            ("0102", "0304", "abcd", "1122")
        };
        let t1 = intern_lit(&mut fast, word, p1)?;
        let t2 = intern_lit(&mut fast, word, p2)?;
        let t3 = intern_lit(&mut fast, word, p3)?;
        let t4 = intern_lit(&mut fast, word, p4)?;
        let hit_terms: Vec<TermId> = (0..64_u32)
            .map(|limit| {
                let text = if word == Word::Str {
                    format!("h{limit}")
                } else {
                    format!("{limit:04x}")
                };
                intern_lit(&mut fast, word, &text)
            })
            .collect::<Made<_>>()?;
        let slow_t1 = intern_lit(&mut slow, word, p1)?;

        let mut fast_exact = 0_u64;
        let mut warm_exact = 0_u64;
        let mut slow_exact = 0_u64;
        let own = &mut fast.own.store;
        fast.checker
            .inside(own, |core| {
                (fast_exact, warm_exact) = sweep_steps(core, word, t1, t2, t4, t3, &hit_terms);
            })
            .map_err(|e| format!("{e:?}"))?;
        let own = &mut slow.own.store;
        slow.checker
            .inside(own, |core| {
                core.steps = 0;
                core.ceiling = core.limits.max_steps;
                assert!(check_term(core, slow_t1).is_ok());
                slow_exact = core.steps;
                assert!(!literal_verified(core, word));
            })
            .map_err(|e| format!("{e:?}"))?;
        assert!(fast_exact <= slow_exact);
        assert!(warm_exact < fast_exact);
    }
    Ok(())
}

type Op = (usize, usize, TermId, TermId);

fn replay_ops(
    core: &mut Core<'_>,
    ops: &[Op],
    cached: bool,
) -> Vec<(Result<(), Fail>, bool, bool)> {
    let mut results = Vec::new();
    let (vars_b, vt_b, lvl_b) = (core.heap.vars_len(), core.var_types.len(), core.fresh_level);
    let mut prev_vis = core.visible;
    for &(op, vis, fast_term, slow_term) in ops {
        let term = if cached { fast_term } else { slow_term };
        match op {
            0..=2 => {
                let res = check_term(core, term)
                    .map(|_| ())
                    .map_err(|c| c.fail(core.fault));
                results.push((
                    res,
                    literal_verified(core, Word::Str),
                    literal_verified(core, Word::Bytes),
                ));
            }
            3 => {
                core.look_back(vis);
                if vis < prev_vis || !cached {
                    assert!(!literal_verified(core, Word::Str));
                    assert!(!literal_verified(core, Word::Bytes));
                }
                prev_vis = vis;
            }
            4 => {
                core.reset();
                assert!(!literal_verified(core, Word::Str));
                assert!(!literal_verified(core, Word::Bytes));
            }
            _ => {
                core.caches.begin_pending();
                assert!(!literal_verified(core, Word::Str));
                assert!(!literal_verified(core, Word::Bytes));
                let _ = check_term(core, term);
                assert!(!literal_verified(core, Word::Bytes));
                core.caches.end_pending();
                assert!(!literal_verified(core, Word::Str));
                assert!(!literal_verified(core, Word::Bytes));
            }
        }
        if !cached {
            assert!(!literal_verified(core, Word::Str));
            assert!(!literal_verified(core, Word::Bytes));
        }
        assert_eq!(
            (core.heap.vars_len(), core.var_types.len(), core.fresh_level),
            (vars_b, vt_b, lvl_b)
        );
    }
    results
}

#[test]
fn random_literal_visibility_model_matches_uncached_oracle() -> Made<()> {
    let script = base_script()?;
    let mut fast = session_with(&script, Switches::ALL, LIMITS)?;
    let mut slow = session_with(&script, Switches::NONE, LIMITS)?;
    let mut rng = Random::new(0x05ee_dc0d_e359_u64);
    let mut full = 0_usize;

    let own = &mut fast.own.store;
    fast.checker
        .inside(own, |core| {
            full = core.visible;
        })
        .map_err(|e| format!("{e:?}"))?;

    let mut ops: Vec<Op> = Vec::new();
    for step in 0..240_u32 {
        let op = rng.below(6);
        let vis = rng.below(full.saturating_add(1));
        let (word, payload) = if op == 2 {
            (Word::Bytes, String::from("0g"))
        } else if op == 0 {
            (Word::Str, format!("s{step}"))
        } else {
            (Word::Bytes, format!("{step:04x}"))
        };
        let fast_term = intern_lit(&mut fast, word, &payload)?;
        let slow_term = intern_lit(&mut slow, word, &payload)?;
        ops.push((op, vis, fast_term, slow_term));
    }

    let mut fast_results = Vec::new();
    let mut slow_results = Vec::new();
    let own = &mut fast.own.store;
    fast.checker
        .inside(own, |core| {
            fast_results = replay_ops(core, &ops, true);
        })
        .map_err(|e| format!("{e:?}"))?;
    let own = &mut slow.own.store;
    slow.checker
        .inside(own, |core| {
            slow_results = replay_ops(core, &ops, false);
        })
        .map_err(|e| format!("{e:?}"))?;

    assert_eq!(fast_results.len(), slow_results.len());
    for ((fast_res, str_bit, bytes_bit), (slow_res, _, _)) in
        fast_results.into_iter().zip(slow_results)
    {
        assert_eq!(fast_res, slow_res);
        if fast_res.is_ok() {
            assert!(str_bit || bytes_bit);
        }
    }
    Ok(())
}
