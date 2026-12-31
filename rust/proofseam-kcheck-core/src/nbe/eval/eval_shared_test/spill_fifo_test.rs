use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use super::super::super::fail::Code;
use super::super::super::library::Library;
use super::super::super::model::script::{LIMITS, Made};
use super::super::super::state::{Core, Switches};
use super::super::super::tables::Tables;
use super::super::super::term::TermId;
use super::super::super::value::{Cell, Scope};
use super::helpers_test::{target_far, target_far_mut, wrapped_dag, wrapped_scope};
use super::{make_core, push_node, setup_base, term_of, val_tree_eq};
use crate::expr::{ExportId, ExportNode};
use crate::limits::Limits;

fn alternating_dag(channels: u32, layers: u32) -> Made<(Tables, Library, TermId, TermId)> {
    let (mut tables, library, comb, _, prop) = setup_base(LIMITS)?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
    let body = push_node(&mut tables, ExportNode::BVar(0))?;
    let mut terms = (0..channels)
        .map(|i| push_node(&mut tables, ExportNode::BVar(511_u32.saturating_sub(i))))
        .collect::<Made<Vec<_>>>()?;
    for _ in 0..layers {
        let mut next = Vec::new();
        for (&left, &right) in terms.iter().zip(terms.iter().cycle().skip(1)) {
            let app = push_node(&mut tables, ExportNode::App(f, left))?;
            let value = push_node(&mut tables, ExportNode::App(app, right))?;
            next.push(push_node(&mut tables, ExportNode::Let(prop, value, body))?);
        }
        terms = next;
    }
    let mut root = *terms.first().ok_or("channels")?;
    for _ in 0..136 {
        let _ = push_node(&mut tables, ExportNode::App(f, root))?;
        root = push_node(&mut tables, ExportNode::Let(prop, root, body))?;
    }
    let _ = push_node(&mut tables, ExportNode::App(f, root))?;
    let term = term_of(&tables, root)?;
    let ty = term_of(&tables, prop)?;
    Ok((tables, library, term, ty))
}

#[test]
fn alternating_spills_match_uncached_values_and_survive_pending_rollback() -> Made<()> {
    for (channels, max_steps, max_nodes) in [(2, 270, 582), (4, 389, 644)] {
        let (tables, library, term, ty) = alternating_dag(channels, 10)?;
        let mut none = make_core(&tables, &library, LIMITS, Switches::NONE);
        let scope = wrapped_scope(&mut none, ty, 512)?;
        let expected = none.eval(term, &scope).map_err(|e| format!("{e:?}"))?;
        let mut all = make_core(&tables, &library, LIMITS, Switches::ALL);
        let scope = wrapped_scope(&mut all, ty, 512)?;
        for pending in [true, false] {
            if pending {
                all.caches.begin_pending();
                assert_eq!(all.attempt(165, |c| c.eval(term, &scope)), Ok(None));
                assert_eq!(all.caches.recall.soft_far.buf.len(), 0);
                assert_eq!(
                    (all.depth, all.outer_eval_frames, all.heap.vars_len()),
                    (0, 0, 512)
                );
            }
            let before = all.steps;
            let got = all.eval(term, &scope).map_err(|e| format!("{e:?}"))?;
            let steps = all.steps.saturating_sub(before);
            assert!(steps > 136 && steps < 300 && steps < none.steps);
            assert!(val_tree_eq(&all, got, &none, expected));
            let sf = &all.caches.recall.soft_far;
            assert_eq!(sf.buf.len(), 0);
            assert!(sf.buf.capacity() <= 488);
            if pending {
                assert!(sf.held_pending() > 0);
                all.caches.end_pending();
                assert_eq!(all.caches.recall.soft_far.held(), 0);
            }
        }
        let (tables, library, term, ty) = alternating_dag(channels, 23)?;
        let mut core = make_core(
            &tables,
            &library,
            Limits {
                max_steps,
                max_nodes,
                max_depth: 46,
            },
            Switches::ALL,
        );
        let scope = wrapped_scope(&mut core, ty, 512)?;
        core.eval(term, &scope).map_err(|e| format!("{e:?}"))?;
        assert_eq!(core.caches.recall.soft_far.buf.len(), 0);
        assert!(core.caches.recall.soft_far.buf.capacity() <= 488);
    }
    Ok(())
}

#[test]
fn spill_fifo_matches_exact_captures_across_eviction_errors_and_reset() -> Made<()> {
    use super::super::shared::ACTIVE_FRAME;
    let (mut tables, library, _, name, prop) = setup_base(LIMITS)?;
    let body = push_node(&mut tables, ExportNode::BVar(0))?;
    let far = push_node(&mut tables, ExportNode::BVar(511))?;
    let mut terms = Vec::new();
    for i in 0..65 {
        let mut term = push_node(&mut tables, ExportNode::Proj(name, i, far))?;
        for _ in 0..4 {
            term = push_node(&mut tables, ExportNode::Let(prop, term, body))?;
        }
        let _ = push_node(&mut tables, ExportNode::App(term, term))?;
        terms.push(term_of(&tables, term)?);
    }
    let mut core = make_core(&tables, &library, LIMITS, Switches::ALL);
    let ty = term_of(&tables, prop)?;
    let scope = wrapped_scope(&mut core, ty, 512)?;
    let live = 65_400;
    let header = ACTIVE_FRAME | live;
    core.caches.recall.soft_far.buf.push(header);
    let check = |core: &mut Core<'_>, i: usize, scope: &Scope, cost| -> Made<()> {
        let before = core.steps;
        let term = *terms.get(i).ok_or("channel")?;
        let got = core.eval(term, scope).map_err(|e| format!("{e:?}"))?;
        assert_eq!(core.steps.saturating_sub(before), cost);
        assert_eq!(
            core.heap.cell(got),
            Cell::Proj {
                name,
                idx: u32::try_from(i).map_err(|_| "index")?,
                value: core.heap.peek(scope, 511),
            }
        );
        let sf = &core.caches.recall.soft_far;
        assert_eq!(sf.buf.first(), Some(&header));
        assert!(sf.buf.capacity() <= 488);
        assert_eq!(sf.held(), 0);
        Ok(())
    };
    for i in 0..65 {
        check(&mut core, i, &scope, 5)?;
    }
    for i in 1..65 {
        check(&mut core, i, &scope, 1)?;
    }
    check(&mut core, 0, &scope, 5)?;
    let shifted = core
        .heap
        .bind(&scope, core.heap.peek(&scope, 0))
        .map_err(|e| format!("{e:?}"))?;
    for (s, cost) in [(&shifted, 5), (&scope, 1)] {
        check(&mut core, 0, s, cost)?;
    }
    let term = *terms.get(1).ok_or("evicted")?;
    assert_eq!(core.attempt(2, |c| c.eval(term, &scope)), Ok(None));
    assert_eq!(core.caches.recall.soft_far.buf, [header]);
    check(&mut core, 0, &scope, 5)?;
    check(&mut core, 1, &scope, 5)?;
    core.caches.recall.evictions = core.caches.recall.evictions.wrapping_add(1);
    check(&mut core, 0, &scope, 5)?;
    check(&mut core, 1, &scope, 5)?;
    let mut repeated = Scope::empty();
    for _ in 0..512 {
        repeated = core
            .heap
            .bind(&repeated, core.heap.peek(&scope, 0))
            .map_err(|e| format!("{e:?}"))?;
    }
    check(&mut core, 0, &repeated, 5)?;
    check(&mut core, 0, &repeated, 1)?;
    for word in [123, ACTIVE_FRAME | 1, ACTIVE_FRAME | 2] {
        core.caches.recall.soft_deep.buf = vec![word];
        check(&mut core, 0, &repeated, 1)?;
    }
    core.caches.recall.soft_deep.buf.clear();
    check(&mut core, 0, &scope, 5)?;
    check(&mut core, 0, &scope, 1)?;
    check(&mut core, 1, &scope, 5)?;
    let saved = core.caches.recall.soft_far.buf.clone();
    core.caches.recall.soft_deep.buf = vec![ACTIVE_FRAME | 2];
    check(&mut core, 0, &scope, 1)?;
    assert_eq!(core.caches.recall.soft_far.buf, saved);
    check(&mut core, 2, &scope, 5)?;
    core.caches.recall.soft_deep.buf = vec![123];
    check(&mut core, 2, &scope, 1)?;
    check(&mut core, 1, &scope, 5)?;
    core.reset();
    assert_eq!(core.caches.recall.soft_far.buf.len(), 0);
    let scope = wrapped_scope(&mut core, ty, 512)?;
    core.caches.recall.soft_far.buf.push(header);
    check(&mut core, 0, &scope, 5)?;
    Ok(())
}

#[test]
fn nested_far_keys_match_the_original_scope_and_rollback_pending_stores() -> Made<()> {
    for (range, deep) in [(512, false), (1024, true)] {
        for is_proj in [false, true] {
            let (tables, library, term, ty) = wrapped_dag(range, 200, is_proj)?;
            let mut core = make_core(&tables, &library, LIMITS, Switches::ALL);
            let scope = wrapped_scope(&mut core, ty, range)?;
            let mut key = vec![term.0, scope.root()];
            key.extend((31..range).map(|idx| core.heap.peek(&scope, idx).0));
            let sf = target_far_mut(&mut core.caches.recall, deep);
            sf.buf.resize(sf.buf_cap().saturating_sub(key.len()), 123);
            let prefix = sf.buf.clone();
            core.caches.begin_pending();
            assert_eq!(core.attempt(267, |host| host.eval(term, &scope)), Ok(None));
            core.caches.end_pending();
            let sf = target_far(&core.caches.recall, deep);
            assert_eq!(sf.buf, prefix);
            assert_eq!(sf.held(), 0);
            core.caches.begin_pending();
            let value = core.eval(term, &scope).map_err(|e| format!("{e:?}"))?;
            let sf = target_far(&core.caches.recall, deep);
            assert_eq!(sf.buf, prefix);
            assert!(sf.words.ends_with(&key));
            assert!(sf.held_pending() > 0);
            let before = core.steps;
            assert_eq!(core.eval(term, &scope), Ok(value));
            assert_eq!(core.steps, before.saturating_add(1));
            let generation = core.caches.recall.evictions;
            core.caches.end_pending();
            let sf = target_far(&core.caches.recall, deep);
            assert_eq!(sf.buf, prefix);
            assert_eq!(sf.held(), 0);
            assert_eq!(sf.words.len(), 0);
            assert_eq!(
                core.caches.recall.evictions,
                generation.wrapping_add(u64::from(!deep))
            );
            assert_eq!(core.eval(term, &scope), Ok(value));
            assert!(core.steps > before.saturating_add(2));
            assert_eq!(target_far(&core.caches.recall, deep).buf, prefix);
            core.reset();
            let sf = target_far(&core.caches.recall, deep);
            assert_eq!(sf.buf.len(), 0);
            assert_eq!(sf.held(), 0);
            let scope = wrapped_scope(&mut core, ty, range)?;
            let start = core.steps;
            assert_eq!(core.eval(term, &scope), Ok(value));
            assert!(core.steps > start.saturating_add(1));
        }
    }
    Ok(())
}

fn pressure_terms(tables: &mut Tables, prop: ExportId) -> Made<(ExportId, ExportId, ExportId)> {
    let body = push_node(tables, ExportNode::BVar(0))?;
    let hot = push_node(tables, ExportNode::BVar(511))?;
    let a = push_node(tables, ExportNode::BVar(510))?;
    let b = push_node(tables, ExportNode::BVar(509))?;
    let mut chain = |mut cur: ExportId, count: usize, padding: usize| -> Made<ExportId> {
        for _ in 0..padding {
            let _ = push_node(tables, ExportNode::App(cur, cur))?;
        }
        for _ in 0..count {
            cur = push_node(tables, ExportNode::Let(prop, cur, body))?;
            let _ = push_node(tables, ExportNode::App(cur, cur))?;
        }
        Ok(cur)
    };
    Ok((chain(hot, 40, 2)?, chain(a, 300, 7)?, chain(b, 300, 2)?))
}

#[test]
fn far_overflow_preserves_hot_entries_and_primary_admission_limits() -> Made<()> {
    let (mut tables, library, _, name, prop) = setup_base(LIMITS)?;
    let (hot, a, b) = pressure_terms(&mut tables, prop)?;
    let mut projected = hot;
    for _ in 0..270 {
        projected = push_node(&mut tables, ExportNode::Proj(name, 0, projected))?;
    }
    let run = |switches, limits, last| {
        let mut core = make_core(&tables, &library, limits, switches);
        let scope = wrapped_scope(&mut core, term_of(&tables, prop)?, 512)?;
        for (term, idx) in [(hot, 511), (a, 510), (b, 509)] {
            let expected = core.heap.peek(&scope, idx);
            assert_eq!(core.eval(term_of(&tables, term)?, &scope), Ok(expected));
        }
        assert_eq!(core.steps, 641);
        let result = core.eval(term_of(&tables, last)?, &scope);
        assert_eq!(core.caches.recall.soft_far.buf.len(), 0);
        Ok::<_, String>((core, result))
    };
    for (last, steps) in [(hot, 642), (projected, 912)] {
        let limits = Limits {
            max_steps: steps,
            max_depth: 300,
            ..LIMITS
        };
        let (all, val) = run(Switches::ALL, limits, last)?;
        assert_eq!(run(Switches::NONE, limits, last)?.1, Err(Code::STEPS));
        let (none, reference) = run(Switches::NONE, LIMITS, last)?;
        let (relaxed, cached) = run(Switches::ALL, LIMITS, last)?;
        assert_eq!((cached, relaxed.steps), (val, all.steps));
        assert!(relaxed.steps <= none.steps);
        let val = val.map_err(|e| format!("{e:?}"))?;
        assert_eq!(reference, Ok(val));
        assert!(val_tree_eq(&all, val, &none, val));
        assert_eq!(all.steps, steps);
        assert_eq!(none.steps, steps.saturating_add(39));
        let nodes = if last == hot { 514 } else { 784 };
        for (switches, max_steps) in [(Switches::ALL, steps), (Switches::NONE, none.steps)] {
            let tight = Limits {
                max_steps,
                max_depth: 1,
                max_nodes: nodes,
            };
            assert_eq!(run(switches, tight, last)?.1, Ok(val));
        }
        assert_eq!(all.caches.recall.evictions, 10);
        let sf = &all.caches.recall.soft_far;
        assert_eq!((sf.slots.capacity(), sf.words.capacity()), (512, 247_296));
        assert_eq!((sf.len, sf.words.len()), (301, 149_323));
        let bytes = sf
            .slots
            .capacity()
            .saturating_mul(size_of::<[u32; 4]>())
            .saturating_add(
                sf.words
                    .capacity()
                    .saturating_add(sf.buf.capacity())
                    .saturating_mul(size_of::<u32>()),
            );
        assert!(bytes <= 999_312);
        let tighter = Limits {
            max_steps: steps.saturating_sub(1),
            ..limits
        };
        assert_eq!(run(Switches::ALL, tighter, last)?.1, Err(Code::STEPS));
    }
    Ok(())
}
