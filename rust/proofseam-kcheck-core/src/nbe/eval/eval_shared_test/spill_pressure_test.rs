use alloc::format;
use alloc::string::String;
use alloc::vec;

use super::super::super::fail::Code;
use super::super::super::library::Library;
use super::super::super::model::script::{LIMITS, Made};
use super::super::super::state::{Core, Switches};
use super::super::super::tables::Tables;
use super::super::super::term::{Node, TermId};
use super::super::super::value::Scope;
use super::helpers_test::{
    fill_active_tables, fill_primary_to, target_far, target_far_mut, wrapped_scope,
};
use super::{build_let_dag, make_core, push_node, setup_base, term_of, val_tree_eq};
use crate::expr::{ExportId, ExportNode};
use crate::level::NameId;
use crate::limits::Limits;

fn mixed_size_pressure(tables: &mut Tables, prop: ExportId, name: NameId) -> Made<[ExportId; 5]> {
    let body = push_node(tables, ExportNode::BVar(0))?;
    let leaf = push_node(tables, ExportNode::BVar(249))?;
    let middle = push_node(tables, ExportNode::BVar(509))?;
    let outer = push_node(tables, ExportNode::BVar(511))?;
    let mut wrap = |mut cur: ExportId, tail, count| -> Made<ExportId> {
        for _ in 0..count {
            cur = push_node(tables, ExportNode::Let(prop, cur, tail))?;
            let _ = push_node(tables, ExportNode::App(cur, cur))?;
        }
        Ok(cur)
    };
    let child = wrap(leaf, body, 40)?;
    let parent = wrap(child, middle, 1)?;
    let warm = wrap(parent, body, 135)?;
    let pressure = wrap(parent, outer, 1)?;
    let pressure = wrap(pressure, body, 134)?;
    let mut projected = child;
    for _ in 0..270 {
        projected = push_node(tables, ExportNode::Proj(name, 0, projected))?;
    }
    Ok([child, parent, warm, pressure, projected])
}

#[test]
fn spilling_parent_preserves_smaller_descendant_admission_at_identical_limits() -> Made<()> {
    let (mut tables, library, _, name, prop) = setup_base(LIMITS)?;
    let [child, _, warm, pressure, projected] = mixed_size_pressure(&mut tables, prop, name)?;
    let child = term_of(&tables, child)?;
    let run = |switches, max_steps, max_depth| {
        let limits = Limits {
            max_steps,
            max_depth,
            max_nodes: 784,
        };
        let mut core = make_core(&tables, &library, limits, switches);
        let scope = wrapped_scope(&mut core, term_of(&tables, prop)?, 512)?;
        for (term, steps) in [(warm, 177), (pressure, 353)] {
            core.eval(term_of(&tables, term)?, &scope)
                .map_err(|e| format!("{e:?}"))?;
            assert_eq!(core.steps, steps);
        }
        if switches == Switches::ALL {
            let sf = &core.caches.recall.soft_far;
            assert_eq!(
                (sf.len, sf.words.len(), core.caches.recall.evictions),
                (266, 130_842, 7)
            );
            let mut key = vec![child.0, scope.root()];
            key.extend((31..250).map(|idx| core.heap.peek(&scope, idx).0));
            assert!(sf.words.windows(key.len()).any(|saved| saved == key));
        }
        let result = core.eval(term_of(&tables, projected)?, &scope);
        assert_eq!(core.caches.recall.soft_far.buf.len(), 0);
        Ok::<_, String>((core, result))
    };
    let (all, found) = run(Switches::ALL, 663, 310)?;
    let (none, expected) = run(Switches::NONE, 663, 310)?;
    let value = found.map_err(|e| format!("{e:?}"))?;
    assert_eq!(expected, Ok(value));
    assert!(val_tree_eq(&all, value, &none, value));
    assert_eq!((all.steps, none.steps), (624, 663));
    for (steps, depth, cached, uncached) in [
        (663, 300, Ok(value), Ok(value)),
        (663, 1, Ok(value), Ok(value)),
        (624, 300, Ok(value), Err(Code::STEPS)),
        (623, 300, Err(Code::STEPS), Err(Code::STEPS)),
    ] {
        assert_eq!(run(Switches::ALL, steps, depth)?.1, cached);
        assert_eq!(run(Switches::NONE, steps, depth)?.1, uncached);
    }
    Ok(())
}

fn latest_spill_dag(nested: bool) -> Made<(Tables, Library, TermId, TermId)> {
    let (mut tables, library, comb, _, prop) = setup_base(LIMITS)?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
    let var = push_node(&mut tables, ExportNode::BVar(0))?;
    let outer = push_node(&mut tables, ExportNode::BVar(16_157))?;
    let mut shared = push_node(&mut tables, ExportNode::BVar(512))?;
    if nested {
        for _ in 0..20 {
            shared = push_node(&mut tables, ExportNode::App(f, shared))?;
        }
    }
    for _ in 0..10 {
        shared = push_node(&mut tables, ExportNode::Let(prop, shared, var))?;
    }
    let first = push_node(&mut tables, ExportNode::Let(prop, var, shared))?;
    let _ = push_node(&mut tables, ExportNode::App(first, first))?;
    let mut wrapped = shared;
    if nested {
        for _ in 0..22 {
            wrapped = push_node(&mut tables, ExportNode::App(f, wrapped))?;
        }
    }
    let value = push_node(&mut tables, ExportNode::App(var, var))?;
    let second = push_node(&mut tables, ExportNode::Let(prop, value, wrapped))?;
    let left = push_node(&mut tables, ExportNode::App(f, second))?;
    let mut term = push_node(&mut tables, ExportNode::App(left, first))?;
    for _ in 0..67 {
        term = push_node(&mut tables, ExportNode::Let(prop, term, outer))?;
        let _ = push_node(&mut tables, ExportNode::App(term, term))?;
    }
    let term = term_of(&tables, term)?;
    let ty = term_of(&tables, prop)?;
    Ok((tables, library, term, ty))
}

fn latest_spill_scope(core: &mut Core<'_>, ty: TermId, literal: bool) -> Made<Scope> {
    if !literal {
        return wrapped_scope(core, ty, 16_158);
    }
    let mut scope = wrapped_scope(core, ty, 1)?;
    let value = core.heap.peek(&scope, 0);
    for _ in 1..16_158 {
        scope = core
            .heap
            .bind(&scope, value)
            .map_err(|e| format!("{e:?}"))?;
    }
    Ok(scope)
}

#[test]
fn newest_spill_preserves_single_slot_step_and_depth_limits_when_companion_changes() -> Made<()> {
    for (nested, steps) in [(false, 84_u64), (true, 126)] {
        let (tables, library, term, ty) = latest_spill_dag(nested)?;
        for literal in [false, true] {
            for (max_steps, max_depth, error) in [
                (steps, 25, None),
                (steps, 32, None),
                (steps, 42, None),
                (steps.saturating_sub(1), 42, Some(Code::STEPS)),
                (steps, 24, nested.then_some(Code::DEPTH)),
            ] {
                let mut core = make_core(
                    &tables,
                    &library,
                    Limits {
                        max_steps,
                        max_depth,
                        ..LIMITS
                    },
                    Switches::ALL,
                );
                let scope = latest_spill_scope(&mut core, ty, literal)?;
                let expected = core.heap.peek(&scope, 16_156);
                let result = core.eval(term, &scope);
                assert_eq!(
                    result,
                    error.map_or(Ok(expected), Err),
                    "{nested} {literal} {max_steps} {max_depth}"
                );
                if error.is_none() {
                    assert_eq!(core.steps, steps);
                }
                assert_eq!(core.caches.recall.soft_far.buf.len(), 0);
                assert_eq!(core.caches.recall.soft_deep.buf.len(), 0);
                assert_eq!(
                    (core.depth, core.outer_eval_frames, core.heap.vars_len()),
                    (0, 0, 16_158)
                );
            }
        }
    }
    Ok(())
}

fn cross_table_dag(deep: bool, wrap_parent: bool) -> Made<(Tables, Library, [TermId; 4])> {
    let (mut tables, library, comb, _, prop) = setup_base(LIMITS)?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
    let var = push_node(&mut tables, ExportNode::BVar(0))?;
    let outer = push_node(&mut tables, ExportNode::BVar(if deep { 1024 } else { 511 }))?;
    let mut inner = push_node(&mut tables, ExportNode::BVar(if deep { 511 } else { 512 }))?;
    for _ in 0..20 {
        inner = push_node(&mut tables, ExportNode::App(f, inner))?;
    }
    let descendant = push_node(&mut tables, ExportNode::Let(prop, inner, var))?;
    let nested = push_node(&mut tables, ExportNode::App(f, descendant))?;
    let first = if deep {
        push_node(&mut tables, ExportNode::Let(prop, nested, outer))?
    } else {
        push_node(&mut tables, ExportNode::Let(prop, var, nested))?
    };
    let mut second = outer;
    for _ in 0..4 {
        second = push_node(&mut tables, ExportNode::Let(prop, second, var))?;
    }
    for term in [first, second] {
        let _ = push_node(&mut tables, ExportNode::App(term, term))?;
    }
    let mut wrapped = if wrap_parent { first } else { descendant };
    for _ in 0..22 {
        wrapped = push_node(&mut tables, ExportNode::App(var, wrapped))?;
    }
    let terms = [prop, first, second, wrapped].map(|id| term_of(&tables, id));
    let [ty, a, b, last] = terms;
    Ok((tables, library, [ty?, a?, b?, last?]))
}

#[test]
fn repeated_spills_preserve_the_last_single_slot_hit_after_companion_release() -> Made<()> {
    for deep in [true, false] {
        let (tables, library, [ty, a, b, last]) = cross_table_dag(deep, true)?;
        for max_depth in [23, 32, 42] {
            let limits = Limits {
                max_depth,
                max_steps: 76,
                ..LIMITS
            };
            let mut core = make_core(&tables, &library, limits, Switches::ALL);
            let scope = wrapped_scope(&mut core, ty, 1025)?;
            fill_active_tables(&mut core)?;
            for term in [a, b, a, a] {
                core.eval(term, &scope).map_err(|e| format!("{e:?}"))?;
            }
            target_far_mut(&mut core.caches.recall, !deep).buf.clear();
            let before = core.steps;
            core.eval(last, &scope)
                .map_err(|e| format!("{deep} {max_depth} {e:?}"))?;
            assert_eq!(core.steps.saturating_sub(before), 23);
            assert_eq!(target_far(&core.caches.recall, !deep).held(), 0);
        }
    }
    Ok(())
}

#[test]
fn cross_table_spills_admit_descendants_when_companion_headroom_returns() -> Made<()> {
    for deep in [true, false] {
        let (tables, library, [ty, a, b, last]) = cross_table_dag(deep, false)?;
        for max_depth in [32, 42, 23, 22] {
            let mut core = make_core(
                &tables,
                &library,
                Limits {
                    max_depth,
                    ..LIMITS
                },
                Switches::ALL,
            );
            let scope = wrapped_scope(&mut core, ty, 1025)?;
            fill_active_tables(&mut core)?;
            let first = core.eval(a, &scope);
            if max_depth == 22 {
                assert_eq!(first, Err(Code::DEPTH));
                continue;
            }
            let value = first.map_err(|e| format!("first {deep} {max_depth} {e:?}"))?;
            core.eval(b, &scope).map_err(|e| format!("second {e:?}"))?;
            let companion = target_far_mut(&mut core.caches.recall, !deep);
            assert_eq!(companion.held(), 0);
            assert!(companion.buf.len() > 1);
            companion.buf.clear();
            assert_eq!(core.eval(a, &scope), Ok(value));
            let inner = if deep {
                scope
            } else {
                core.heap
                    .bind(&scope, core.heap.peek(&scope, 0))
                    .map_err(|e| format!("{e:?}"))?
            };
            let before = core.steps;
            core.eval(last, &inner)
                .map_err(|e| format!("wrapped {deep} {max_depth} {e:?}"))?;
            assert_eq!(core.steps.saturating_sub(before), 23);
            assert_eq!(target_far(&core.caches.recall, !deep).held(), 1);
        }
    }
    Ok(())
}

#[test]
fn spill_reuse_requires_unchanged_headroom_and_no_eviction_during_or_since_evaluation() -> Made<()>
{
    use super::super::shared::ACTIVE_FRAME;
    let active = |live| ACTIVE_FRAME | live;
    let (mut tables, library, _, name, prop) = setup_base(LIMITS)?;
    let [child, parent, ..] = mixed_size_pressure(&mut tables, prop, name)?;
    let child = term_of(&tables, child)?;
    let parent = term_of(&tables, parent)?;
    for remaining in [0_usize, 221] {
        let mut core = make_core(&tables, &library, LIMITS, Switches::ALL);
        let scope = wrapped_scope(&mut core, term_of(&tables, prop)?, 512)?;
        let expected = core.heap.peek(&scope, 508);
        let eval_parent = |core: &mut Core<'_>, cost| {
            let before = core.steps;
            assert_eq!(core.eval(parent, &scope), Ok(expected));
            assert_eq!(core.steps, before.saturating_add(cost));
        };
        let sf = &mut core.caches.recall.soft_far;
        fill_primary_to(sf, sf.words_cap().saturating_sub(remaining), expected)?;
        sf.buf.push(active(65_400));
        eval_parent(&mut core, 41);
        eval_parent(&mut core, 1);
        let generation = core.caches.recall.evictions;
        let sf = &mut core.caches.recall.soft_far;
        *sf.buf.first_mut().ok_or("active spill")? = active(65_205);
        eval_parent(&mut core, 41);
        if remaining == 0 {
            assert_eq!(core.caches.recall.evictions, generation.wrapping_add(1));
            assert_eq!(core.caches.recall.soft_far.buf.len(), 1);
            eval_parent(&mut core, 2);
        } else {
            assert_eq!(core.caches.recall.evictions, generation);
            eval_parent(&mut core, 1);
            let saved = core::mem::take(&mut core.caches.recall.soft_far.buf);
            let Node::Let(_, inner, _) = core.node(child) else {
                return Err(String::from("child let"));
            };
            core.eval(inner, &scope).map_err(|e| format!("{e:?}"))?;
            assert!(core.caches.recall.evictions > generation);
            core.caches.recall.soft_far.buf = saved;
            eval_parent(&mut core, 41);
        }
        eval_parent(&mut core, 1);
        core.reset();
        assert_eq!(core.caches.recall.soft_far.buf.len(), 0);
    }
    Ok(())
}

#[test]
fn deep_evictions_and_refused_pending_stores_invalidate_spills_without_bumping_recall() -> Made<()>
{
    use super::super::shared::ACTIVE_FRAME;
    let (mut tables, library, comb, name, prop) = setup_base(LIMITS)?;
    let [_, far, ..] = mixed_size_pressure(&mut tables, prop, name)?;
    let child = build_let_dag(&mut tables, comb, prop, 699, 3)?;
    let _ = push_node(&mut tables, ExportNode::App(child, child))?;
    let body = push_node(&mut tables, ExportNode::BVar(1024))?;
    let deep = push_node(&mut tables, ExportNode::Let(prop, child, body))?;
    let _ = push_node(&mut tables, ExportNode::App(deep, deep))?;
    for pending in [false, true] {
        let mut core = make_core(&tables, &library, LIMITS, Switches::ALL);
        let scope = wrapped_scope(&mut core, term_of(&tables, prop)?, 1024)?;
        let expected = core.heap.peek(&scope, 1023);
        let sf = &mut core.caches.recall.soft_deep;
        fill_primary_to(sf, sf.words_cap(), expected)?;
        let generation = core.caches.recall.evictions;
        if pending {
            core.caches.begin_pending();
        }
        let live = 65_400;
        core.caches.recall.soft_far.buf.push(ACTIVE_FRAME | live);
        core.eval(term_of(&tables, far)?, &scope)
            .map_err(|e| format!("{e:?}"))?;
        assert!(core.caches.recall.soft_far.buf.len() > 1);
        let sf = &mut core.caches.recall.soft_deep;
        let live = u32::try_from(sf.buf_cap().saturating_sub(800)).map_err(|_| "live")?;
        sf.buf.push(ACTIVE_FRAME | live);
        assert_eq!(core.eval(term_of(&tables, deep)?, &scope), Ok(expected));
        let recall = &core.caches.recall;
        assert_eq!(recall.evictions, generation);
        assert_eq!(recall.soft_far.buf.len(), 1);
        assert_eq!(recall.soft_deep.buf.len(), 1);
        assert_eq!(
            recall.soft_deep.words.len() == recall.soft_deep.words_cap(),
            pending
        );
        if pending {
            core.caches.end_pending();
        }
        core.reset();
        assert_eq!(core.caches.recall.held(), 0);
    }
    Ok(())
}
