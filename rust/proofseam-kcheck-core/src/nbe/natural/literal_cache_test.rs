use alloc::format;
use alloc::vec::Vec;

use super::super::fail::{Code, Fail};
use super::super::model::script::{LIMITS, Made, Random, Script, Session, Setup};
use super::super::state::{Core, Mode, Side, Switches};
use super::super::term::{Node, TermId};
use super::super::value::{Cell, Scope, Val};
use super::super::words::Word;
use crate::expr::{ExportNode, Literal};
use crate::limits::Limits;

const ARITHMETIC: &str = include_str!("../model/arithmetic.tape");
const FAMILIES: &str = include_str!("../model/families.tape");
const TEXT: &str = include_str!("../model/text.tape");
const TOP: Scope = Scope::empty();

const CHAR_DECL: &str = "(data Char () 0 0 0 - Type ((Char.mk 1 (-> Nat Char)))
   ((Char.rec (u) n 1 1 ((m (-> Char (S u))) (f (! (n Nat) (m (Char.mk n))))) (! (t Char) (m t)) ((Char.mk 1 (\\ (n Nat) (f n)))))))";
const CHAR_OF_NAT: &str = "(def Char.ofNat () (-> Nat Char) Char.mk)";
const STR_IND: &str = "(data String () 0 0 0 - Type ((String.ofList 1 (-> ((@ List 0) Char) String)))
   ((String.rec (u) n 1 1 ((m (-> String (S u))) (f (! (l ((@ List 0) Char)) (m (String.ofList l))))) (! (t String) (m t)) ((String.ofList 1 (\\ (l ((@ List 0) Char)) (f l)))))))";

const ALL_SIDES: [Side; 10] = [
    Side::Type,
    Side::Cheap,
    Side::Core,
    Side::Full,
    Side::Unfold,
    Side::Method,
    Side::Unit,
    Side::Quote,
    Side::Body,
    Side::Literal,
];

fn without(bit: u32) -> Switches {
    Switches(Switches::ALL.0 & !(1_u32.wrapping_shl(bit)))
}

fn base_script() -> Made<Script> {
    Script::parse(&[FAMILIES, ARITHMETIC, TEXT].concat())
}

fn session_with(script: &Script, switches: Switches, limits: Limits) -> Made<Session> {
    let setup = Setup {
        switches,
        limits,
        ..Setup::PLAIN
    };
    let mut session = Session::open(script, setup).map_err(|e| format!("{e:?}"))?;
    session.run(script).map_err(|e| format!("{e:?}"))?;
    Ok(session)
}

fn intern_lit(session: &mut Session, word: Word, text: &str) -> Made<TermId> {
    let id = session
        .own
        .store
        .intern_text(text)
        .ok_or("intern_text failed")?;
    let lit = if word == Word::Str {
        Literal::Str(id)
    } else {
        Literal::Bytes(id)
    };
    let export = session
        .own
        .store
        .push_export(ExportNode::Lit(lit))
        .ok_or("push_export failed")?;
    let expr = session
        .own
        .store
        .resolve_export(export)
        .ok_or("resolve_export failed")?;
    Ok(TermId(expr.0))
}

fn inside_ok<T>(session: &mut Session, f: impl FnOnce(&mut Core<'_>) -> Made<T>) -> Made<T> {
    let mut out: Option<Made<T>> = None;
    let own = &mut session.own.store;
    session
        .checker
        .inside(own, |core| {
            out = Some(f(core));
        })
        .map_err(|e| format!("{e:?}"))?;
    out.ok_or("missing inside output")?
}

fn rec_app(core: &mut Core<'_>, word: Word, lit: TermId) -> Made<TermId> {
    let (rec_name, elem_word, wrap_name) = if word == Word::Str {
        ("String.rec", Word::Char, "List")
    } else {
        ("ByteArray.rec", Word::Byte, "Array")
    };
    let rec = core
        .names
        .lookup(rec_name)
        .ok_or_else(|| format!("missing {rec_name}"))?;
    let wrap = core
        .names
        .lookup(wrap_name)
        .ok_or_else(|| format!("missing {wrap_name}"))?;
    let zero_lvl = core.levels.zero();
    let one_lvl = core.levels.succ(zero_lvl).ok_or("levels.succ exhausted")?;
    let zero_list = core
        .heap
        .terms
        .level_list(&[zero_lvl])
        .map_err(|e| format!("{e:?}"))?;
    let one_list = core
        .heap
        .terms
        .level_list(&[one_lvl])
        .map_err(|e| format!("{e:?}"))?;
    let rec_term = core
        .make(Node::Const {
            name: rec,
            levels: one_list,
        })
        .map_err(|e| format!("{e:?}"))?;
    let target_ty = core.word_app(word, &[]).map_err(|e| format!("{e:?}"))?;
    let nat = core
        .word_app(Word::Nat, &[])
        .map_err(|e| format!("{e:?}"))?;
    let zero = core
        .word_app(Word::Zero, &[])
        .map_err(|e| format!("{e:?}"))?;
    let motive = core
        .make(Node::Lam(target_ty, nat))
        .map_err(|e| format!("{e:?}"))?;
    let elem = core
        .word_app(elem_word, &[])
        .map_err(|e| format!("{e:?}"))?;
    let wrap_const = core
        .make(Node::Const {
            name: wrap,
            levels: zero_list,
        })
        .map_err(|e| format!("{e:?}"))?;
    let field_ty = core.app(wrap_const, elem).map_err(|e| format!("{e:?}"))?;
    let minor = core
        .make(Node::Lam(field_ty, zero))
        .map_err(|e| format!("{e:?}"))?;
    core.apps(rec_term, &[motive, minor, lit])
        .map_err(|e| format!("{e:?}"))
}

fn repeat_elim_stats(
    script: &Script,
    switches: Switches,
    word: Word,
    payload: &str,
    repeats: usize,
) -> Made<(u64, usize, u64, u64, bool)> {
    let limits = Limits {
        max_steps: 20_000_000,
        max_nodes: 20_000_000,
        max_depth: 1024,
    };
    let mut session = session_with(script, switches, limits)?;
    let lit = intern_lit(&mut session, word, payload)?;
    inside_ok(&mut session, |core| {
        let term = rec_app(core, word, lit)?;
        let lit_val = core.eval(lit, &TOP).map_err(|e| format!("{e:?}"))?;
        let zero = core
            .word_app(Word::Zero, &[])
            .map_err(|e| format!("{e:?}"))?;
        let zero_val = core.eval(zero, &TOP).map_err(|e| format!("{e:?}"))?;
        let checked = core.check(term, &TOP, true).map_err(|e| format!("{e:?}"))?;
        let first = core
            .whnf(checked.value, Mode::Full)
            .map_err(|e| format!("{e:?}"))?;
        assert_eq!(first, zero_val);
        let lit_cached = core.caches.get(Side::Literal, lit_val) != Val::NONE;
        let expected_cached = switches.has(2);
        assert_eq!(lit_cached, expected_cached);

        core.steps = 0;
        let nodes_before = core.heap.size();
        let mut first_steps = 0_u64;
        let mut last_steps = 0_u64;
        for round in 0..repeats {
            let start = core.steps;
            let reduced = core
                .nested(|c, base| c.run(checked.value, base, Mode::Full, None))
                .map_err(|e| format!("{e:?}"))?
                .value();
            assert_eq!(reduced, zero_val);
            let delta = core.steps.saturating_sub(start);
            if round == 0 {
                first_steps = delta;
            }
            last_steps = delta;
        }
        let total_steps = core.steps;
        let nodes_added = core.heap.size().saturating_sub(nodes_before);
        Ok((
            total_steps,
            nodes_added,
            first_steps,
            last_steps,
            lit_cached,
        ))
    })
}

#[test]
fn repeated_string_and_bytes_rec_match_uncached_and_scale_linearly() -> Made<()> {
    let script = base_script()?;
    for (word, ch) in [(Word::Str, "a"), (Word::Bytes, "41")] {
        for len in [16_usize, 64, 256] {
            let payload = ch.repeat(len);
            let (all_steps, all_nodes, all_first, all_last, all_cached) =
                repeat_elim_stats(&script, Switches::ALL, word, &payload, len)?;
            let (none_steps, none_nodes, none_first, none_last, none_cached) =
                repeat_elim_stats(&script, Switches::NONE, word, &payload, len)?;
            let (no_bit2_steps, no_bit2_nodes, _, _, no_bit2_cached) =
                repeat_elim_stats(&script, without(2), word, &payload, len)?;

            assert!(all_cached);
            assert!(!none_cached);
            assert!(!no_bit2_cached);
            assert!(all_steps <= none_steps);
            assert!(all_nodes <= none_nodes);
            assert!(all_steps <= no_bit2_steps);
            assert!(all_nodes <= no_bit2_nodes);
            assert!(all_first <= none_first);
            assert!(all_last <= none_last);
            assert_eq!(all_nodes, 0);
            if len >= 64 {
                assert!(all_steps.saturating_mul(4) < none_steps);
            }
        }

        let small_payload = ch.repeat(400);
        let large_payload = ch.repeat(3200);
        let (small_steps, small_nodes, _, _, small_cached) =
            repeat_elim_stats(&script, Switches::ALL, word, &small_payload, 400)?;
        let (large_steps, large_nodes, _, _, large_cached) =
            repeat_elim_stats(&script, Switches::ALL, word, &large_payload, 3200)?;
        assert!(small_cached && large_cached);
        assert_eq!(small_nodes, 0);
        assert_eq!(large_nodes, 0);
        assert!(large_steps <= small_steps.saturating_mul(12));
    }
    Ok(())
}

fn check_text_equal_case(
    script: &Script,
    switches: Switches,
    lhs: &str,
    rhs: &str,
) -> Made<(bool, bool, u64, usize)> {
    let limits = Limits {
        max_steps: 5_000_000,
        max_nodes: 5_000_000,
        ..LIMITS
    };
    let mut session = session_with(script, switches, limits)?;
    let lhs_term = intern_lit(&mut session, Word::Str, lhs)?;
    let rhs_term = intern_lit(&mut session, Word::Str, rhs)?;
    inside_ok(&mut session, |core| {
        let lhs_val = core.eval(lhs_term, &TOP).map_err(|e| format!("{e:?}"))?;
        let rhs_val = core.eval(rhs_term, &TOP).map_err(|e| format!("{e:?}"))?;
        let rhs_form = core.literal_form(rhs_val).map_err(|e| format!("{e:?}"))?;
        core.steps = 0;
        let nodes_before = core.heap.size();
        let first = core.conv(lhs_val, rhs_form).map_err(|e| format!("{e:?}"))?;
        let cached = core.caches.get(Side::Literal, lhs_val) != Val::NONE;
        let steps_after_first = core.steps;
        let nodes_after_first = core.heap.size();
        let second = core.conv(lhs_val, rhs_form).map_err(|e| format!("{e:?}"))?;
        assert_eq!(first, second);
        if switches == Switches::ALL {
            assert_eq!(steps_after_first, core.steps);
            assert_eq!(nodes_after_first, core.heap.size());
        } else {
            assert!(steps_after_first <= core.steps);
            assert!(nodes_after_first <= core.heap.size());
        }
        Ok((
            first,
            cached,
            steps_after_first,
            nodes_after_first.saturating_sub(nodes_before),
        ))
    })
}

#[test]
fn text_equal_and_mismatched_literals_match_uncached_oracle() -> Made<()> {
    let script = base_script()?;
    let cases = [
        ("hello", "hello", true),
        ("", "", true),
        ("hello", "hellp", false),
        ("hello", "helloo", false),
        ("abcdefgh", "abcdefgi", false),
    ];
    for (lhs, rhs, expected) in cases {
        let (all_eq, all_cached, all_steps, all_nodes) =
            check_text_equal_case(&script, Switches::ALL, lhs, rhs)?;
        let (none_eq, none_cached, none_steps, none_nodes) =
            check_text_equal_case(&script, Switches::NONE, lhs, rhs)?;
        assert_eq!(all_eq, expected);
        assert_eq!(none_eq, expected);
        assert!(!none_cached);
        assert!(all_cached);
        assert!(all_steps <= none_steps);
        assert!(all_nodes <= none_nodes);
    }
    Ok(())
}

#[test]
fn side_literal_isolates_slots_and_clears_on_reset_pending_and_rollback() -> Made<()> {
    let script = base_script()?;
    let mut session = session_with(&script, Switches::ALL, LIMITS)?;
    let mut no_lit = session_with(&script, without(2), LIMITS)?;
    let str_term = intern_lit(&mut session, Word::Str, "isolation_check")?;
    let bytes_term = intern_lit(&mut session, Word::Bytes, "deadbeef")?;
    let nl_str = intern_lit(&mut no_lit, Word::Str, "isolation_check")?;
    let nl_bytes = intern_lit(&mut no_lit, Word::Bytes, "deadbeef")?;

    inside_ok(&mut session, |core| {
        let full = core.visible;
        let s_val = core.eval(str_term, &TOP).map_err(|e| format!("{e:?}"))?;
        let b_val = core.eval(bytes_term, &TOP).map_err(|e| format!("{e:?}"))?;
        assert!(matches!(core.heap.cell(s_val), Cell::Str(_)));
        assert!(matches!(core.heap.cell(b_val), Cell::Bytes(_)));

        let s_form = core.literal_form(s_val).map_err(|e| format!("{e:?}"))?;
        let b_form = core.literal_form(b_val).map_err(|e| format!("{e:?}"))?;
        assert_eq!(core.caches.get(Side::Literal, s_val), s_form);
        assert_eq!(core.caches.get(Side::Literal, b_val), b_form);
        for side in ALL_SIDES {
            if side != Side::Literal {
                assert_eq!(core.caches.get(side, s_val), Val::NONE);
                assert_eq!(core.caches.get(side, b_val), Val::NONE);
            }
        }

        let nodes_before = core.heap.size();
        let steps_before = core.steps;
        assert_eq!(
            core.literal_form(s_val).map_err(|e| format!("{e:?}"))?,
            s_form
        );
        assert_eq!(
            core.literal_form(b_val).map_err(|e| format!("{e:?}"))?,
            b_form
        );
        assert_eq!(core.heap.size(), nodes_before);
        assert_eq!(core.steps, steps_before);

        core.reset();
        assert_eq!(core.caches.held().iter().sum::<usize>(), 0);
        assert_eq!(core.caches.get(Side::Literal, s_val), Val::NONE);
        assert_eq!(core.caches.get(Side::Literal, b_val), Val::NONE);

        let s2 = core.eval(str_term, &TOP).map_err(|e| format!("{e:?}"))?;
        core.caches.begin_pending();
        let pending_form = core.literal_form(s2).map_err(|e| format!("{e:?}"))?;
        assert_eq!(core.caches.get(Side::Literal, s2), pending_form);
        core.caches.end_pending();
        assert_eq!(core.caches.get(Side::Literal, s2), Val::NONE);

        let kept_form = core.literal_form(s2).map_err(|e| format!("{e:?}"))?;
        assert_eq!(core.caches.get(Side::Literal, s2), kept_form);
        core.look_back(full.saturating_sub(1));
        assert_eq!(core.caches.get(Side::Literal, s2), Val::NONE);
        assert_eq!(core.caches.held().iter().sum::<usize>(), 0);
        Ok(())
    })?;

    inside_ok(&mut no_lit, |core| {
        let s_val = core.eval(nl_str, &TOP).map_err(|e| format!("{e:?}"))?;
        let b_val = core.eval(nl_bytes, &TOP).map_err(|e| format!("{e:?}"))?;
        let _ = core.literal_form(s_val).map_err(|e| format!("{e:?}"))?;
        let _ = core.literal_form(b_val).map_err(|e| format!("{e:?}"))?;
        assert_eq!(core.caches.get(Side::Literal, s_val), Val::NONE);
        assert_eq!(core.caches.get(Side::Literal, b_val), Val::NONE);
        Ok(())
    })
}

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
