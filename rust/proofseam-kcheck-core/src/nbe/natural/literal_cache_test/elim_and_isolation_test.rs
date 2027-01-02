use alloc::format;

use super::super::super::model::script::{LIMITS, Made, Script};
use super::super::super::state::{Mode, Side, Switches};
use super::super::super::value::{Cell, Val};
use super::super::super::words::Word;
use super::{TOP, base_script, inside_ok, intern_lit, rec_app, session_with, without};
use crate::limits::Limits;

const ALL_SIDES: [Side; 11] = [
    Side::Type,
    Side::Inferred,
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
