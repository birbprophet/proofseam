use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail, Res};
use super::super::super::model::script::{LIMITS, Made};
use super::super::super::state::{Core, Switches};
use super::super::super::tables::Tables;
use super::super::super::value::{Cell, Scope, Val};
use super::helpers_test::{fill_active_tables, fill_primary_to, target_far, target_far_mut};
use super::{WideSpec, build_wide_let_dag, make_core, push_node, setup_base, term_of};
use crate::expr::{ExportId, ExportNode};
use crate::level::NameId;
use crate::limits::Limits;

fn repeated_chain(core: &mut Core<'_>, depth: u32, change: u32) -> Res<Scope> {
    let mut scope = Scope::empty();
    let val = core.sort(core.levels.zero())?;
    let other = core.heap.local(0, val)?;
    for i in (0..depth).rev() {
        scope = core
            .heap
            .deepen(&scope, if i == change { other } else { val })?;
    }
    Ok(scope)
}

fn shared_chain_projection(
    tables: &mut Tables,
    name: NameId,
    prop: ExportId,
    select: u32,
) -> Made<ExportId> {
    let far = push_node(tables, ExportNode::BVar(16_384))?;
    let body = push_node(tables, ExportNode::BVar(select))?;
    let mut seed = push_node(tables, ExportNode::Let(prop, far, body))?;
    let identity = push_node(tables, ExportNode::BVar(0))?;
    for _ in 0..3 {
        seed = push_node(tables, ExportNode::Let(prop, seed, identity))?;
    }
    let projected = push_node(tables, ExportNode::Proj(name, 0, seed))?;
    let _ = push_node(tables, ExportNode::App(projected, projected))?;
    Ok(projected)
}

#[test]
fn opened_chain_overrides_match_uncached_values_errors_and_costs() -> Made<()> {
    use super::super::super::value::Shape;
    let (mut tables, library, _, name, prop) = setup_base(LIMITS)?;
    let mut terms = Vec::new();
    for locals in 1..=31 {
        let projected = shared_chain_projection(&mut tables, name, prop, locals)?;
        terms.push((locals, term_of(&tables, projected)?));
    }
    let limits = Limits {
        max_depth: 1,
        ..LIMITS
    };
    let run = |switches| -> Res<_> {
        let mut core = make_core(&tables, &library, limits, switches);
        let val = core.sort(core.levels.zero())?;
        let other = core.heap.local(0, val)?;
        let mut full = Scope::empty();
        let mut missing = Scope::empty();
        for i in 0..16_385 {
            full = core
                .heap
                .deepen(&full, if i == 32 { Val::NONE } else { val })?;
        }
        for i in 0..16_385 {
            missing = core
                .heap
                .deepen(&missing, if i <= 31 { Val::NONE } else { val })?;
        }
        let base = core.heap.vars_len();
        let mut trace = Vec::new();
        for &(locals, term) in &terms {
            let good = core.heap.close(Shape::Thunk, term, &full)?;
            let bad = core.heap.close(Shape::Thunk, term, &missing)?;
            let opened = core.heap.opened(good)?;
            assert_eq!(
                core.heap.bind(&opened, Val(u32::MAX)).err(),
                Some(Fail::Invalid.into())
            );
            core.caches.recall.clear();
            if switches == Switches::ALL {
                assert!(super::super::shared::eligible(&core, term));
                core.caches.recall.soft_chain.entries.reserve_exact(64);
            }
            for (closure, shadow) in [(good, val), (bad, val), (good, Val::NONE), (good, other)] {
                let mut scope = core.heap.opened(closure)?;
                core.heap.extend(&mut scope, shadow)?;
                for _ in 1..locals {
                    core.heap.extend(&mut scope, val)?;
                }
                assert!(core.heap.capture_chain(&scope, 16_385).is_some());
                core.enter()?;
                assert_eq!(core.eval(term, &scope), Err(Code::DEPTH));
                assert_eq!(core.depth, 1);
                core.leave();
                let before = core.steps;
                let result = core.eval(term, &scope).map(|id| core.heap.cell(id));
                let expected = if closure == bad || shadow == Val::NONE {
                    Err(Fail::Loose.into())
                } else {
                    Ok(Cell::Proj {
                        name,
                        idx: 0,
                        value: shadow,
                    })
                };
                assert_eq!(result, expected);
                assert_eq!(
                    (core.depth, core.outer_eval_frames, core.heap.vars_len()),
                    (0, 0, base.saturating_add(super::super::index(locals)))
                );
                core.heap.truncate_vars(base);
                assert_eq!(core.steps, before.saturating_add(5));
                trace.push((result, core.steps, core.heap.size(), core.depth));
            }
        }
        Ok(trace)
    };
    let none = run(Switches::NONE).map_err(|e| format!("{e:?}"))?;
    let all = run(Switches::ALL).map_err(|e| format!("{e:?}"))?;
    assert_eq!(all, none);
    Ok(())
}

#[test]
fn opened_lambda_shared_projection_has_bounded_work_at_equal_steps() -> Made<()> {
    extern crate std;
    use super::super::super::value::Shape;
    let (mut tables, library, _, name, prop) = setup_base(LIMITS)?;
    let projected = shared_chain_projection(&mut tables, name, prop, 0)?;
    let lambda = push_node(&mut tables, ExportNode::Lam(prop, projected))?;
    let term = term_of(&tables, lambda)?;
    let projection = term_of(&tables, projected)?;
    let run = |switches| -> Res<_> {
        let mut core = make_core(&tables, &library, LIMITS, switches);
        let scope = repeated_chain(&mut core, 16_384, 16_383)?;
        let arg = core.heap.peek(&scope, 0);
        let expected = Cell::Proj {
            name,
            idx: 0,
            value: core.heap.peek(&scope, 16_383),
        };
        let closure = core.heap.close(Shape::Lam, term, &scope)?;
        assert_eq!(
            super::super::shared::eligible(&core, projection),
            switches == Switches::ALL
        );
        let nodes = core.heap.size();
        let mut best = core::time::Duration::MAX;
        for _ in 0..3 {
            let before = core.steps;
            let start = std::time::Instant::now();
            for _ in 0..200 {
                let result = core.body_with(closure, arg)?;
                assert_eq!(core.heap.cell(result), expected);
            }
            best = best.min(start.elapsed());
            assert_eq!(core.steps.saturating_sub(before), 1_000);
            assert_eq!(core.heap.size(), nodes.saturating_add(1));
            assert_eq!((core.depth, core.heap.vars_len()), (0, 16_384));
            assert_eq!(core.caches.recall.soft_chain.tables_size(), 0);
        }
        let opened = core.heap.opened(closure)?;
        let frame = core.heap.bind(&opened, Val::NONE)?;
        if switches == Switches::ALL {
            core.caches.recall.soft_chain.entries.reserve_exact(64);
        }
        let value = core.eval(projection, &frame)?;
        assert_eq!(core.heap.cell(value), expected);
        let before = core.steps;
        assert_eq!(core.eval(projection, &frame), Ok(value));
        let cost = if switches == Switches::ALL { 1 } else { 5 };
        assert_eq!(core.steps.saturating_sub(before), cost);
        core.heap.truncate_vars(16_384);
        assert_eq!(core.eval(projection, &frame), Err(Fail::Invalid.into()));
        Ok(best)
    };
    let none = run(Switches::NONE).map_err(|e| format!("{e:?}"))?;
    let all = run(Switches::ALL).map_err(|e| format!("{e:?}"))?;
    assert!(all <= none.saturating_mul(16), "ALL {all:?}, NONE {none:?}");
    Ok(())
}

#[test]
fn chain_hits_match_visible_capture_vectors_across_frames_and_epochs() -> Made<()> {
    use super::super::super::value::Shape;
    let (mut tables, library, comb, _, prop) = setup_base(LIMITS)?;
    let range = 16_385_u32;
    let dag = build_wide_let_dag(
        &mut tables,
        &WideSpec {
            comb,
            ty: prop,
            free_count: 32,
            far_var: Some(range.saturating_sub(1)),
            depth: 1,
            use_proj: None,
            share_inner_app: false,
        },
    )?;
    let _ = push_node(&mut tables, ExportNode::App(dag, dag))?;
    let term = term_of(&tables, dag)?;
    let mut core = make_core(&tables, &library, LIMITS, Switches::ALL);
    let mut run = || -> Res<()> {
        let depth = range.saturating_add(1);
        let original = repeated_chain(&mut core, depth, depth)?;
        let closure = core.heap.close(Shape::Thunk, term, &original)?;
        let opened = core.heap.opened(closure)?;
        assert!(core.heap.capture_chain(&opened, depth).is_none());
        let mut scopes = vec![opened];
        for change in [0, 30, 31, range.saturating_sub(1), range] {
            let scope = repeated_chain(&mut core, depth, change)?;
            assert_eq!(
                core.heap.capture_chain(&original, range) == core.heap.capture_chain(&scope, range),
                change < 31
            );
            scopes.push(scope);
        }
        let val = core.heap.peek(&original, 0);
        let other = core.heap.local(1, val)?;
        for locals in [1, 30, 31, 32, 33] {
            for change in [30, 31, 33] {
                let mut frame = opened;
                for i in (0..locals).rev() {
                    core.heap
                        .extend(&mut frame, if i == change { other } else { val })?;
                }
                assert_eq!(
                    core.heap.capture_chain(&frame, range).is_some(),
                    locals <= 31
                );
                scopes.push(frame);
            }
        }
        for scope in scopes {
            let same =
                (0..range).all(|i| core.heap.peek(&original, i) == core.heap.peek(&scope, i));
            for (a, b) in [(original, scope), (scope, original)] {
                core.caches.recall.clear();
                core.caches.recall.soft_chain.entries.reserve_exact(64);
                let first = core.eval(term, &a)?;
                let before = core.steps;
                let second = core.eval(term, &b)?;
                let linked = [a, b]
                    .iter()
                    .all(|s| core.heap.capture_chain(s, range).is_some());
                assert_eq!(core.steps == before.saturating_add(1), same && linked);
                assert_eq!(first == second, same);
            }
        }
        core.reset();
        assert_eq!(core.caches.recall.soft_chain.tables_size(), 0);
        assert!(core.heap.capture_chain(&original, range).is_none());
        assert_eq!(core.eval(term, &original), Err(Fail::Invalid.into()));
        Ok(())
    };
    run().map_err(|e| format!("{e:?}"))
}

#[test]
fn chain_pressure_preserves_literal_arenas_and_bypasses_pending_entries() -> Made<()> {
    let (mut tables, library, _, name, prop) = setup_base(LIMITS)?;
    let last = push_node(&mut tables, ExportNode::BVar(16_384))?;
    let body = push_node(&mut tables, ExportNode::BVar(0))?;
    let mut terms = Vec::new();
    for i in 0..80 {
        let mut term = push_node(&mut tables, ExportNode::Proj(name, i, last))?;
        for _ in 0..4 {
            term = push_node(&mut tables, ExportNode::Let(prop, term, body))?;
        }
        let _ = push_node(&mut tables, ExportNode::App(term, term))?;
        terms.push(term_of(&tables, term)?);
    }
    let mut core = make_core(&tables, &library, LIMITS, Switches::ALL);
    let scope = repeated_chain(&mut core, 16_385, 0).map_err(|e| format!("{e:?}"))?;
    let val = core.heap.peek(&scope, 16_384);
    for deep in [true, false] {
        let sf = target_far_mut(&mut core.caches.recall, deep);
        fill_primary_to(sf, sf.words_cap(), val)?;
    }
    fill_active_tables(&mut core)?;
    let snapshot = |core: &Core<'_>| {
        let recall = &core.caches.recall;
        (
            recall.evictions,
            [false, true].map(|deep| {
                let sf = target_far(recall, deep);
                (
                    sf.len,
                    sf.slots.clone(),
                    sf.words.clone(),
                    sf.buf.clone(),
                    sf.noted.clone(),
                    [
                        sf.slots.capacity(),
                        sf.words.capacity(),
                        sf.buf.capacity(),
                        sf.noted.capacity(),
                    ],
                )
            }),
        )
    };
    let baseline = snapshot(&core);
    let Some((&first, rest)) = terms.split_first() else {
        return Err(String::from("terms"));
    };
    core.caches.recall.soft_chain.entries.reserve_exact(64);
    let expected = core.eval(first, &scope).map_err(|e| format!("{e:?}"))?;
    for pending in [true, false] {
        if pending {
            core.caches.begin_pending();
            let before = core.steps;
            assert_eq!(core.eval(first, &scope), Ok(expected));
            assert_eq!(core.steps, before.saturating_add(5));
        }
        for &term in rest {
            let got = core.eval(term, &scope).map_err(|e| format!("{e:?}"))?;
            assert!(matches!(core.heap.cell(got), Cell::Proj { value, .. } if value == val));
        }
        let table = &core.caches.recall.soft_chain;
        assert_eq!(table.entries.len(), if pending { 1 } else { 64 });
        assert_eq!(table.tables_size(), 8_960);
        assert!(table.entries.iter().all(|e| e.tagged & (1 << 31) != 0));
        if pending {
            core.caches.end_pending();
            assert_eq!(core.caches.recall.soft_chain.entries.len(), 1);
            let before = core.steps;
            assert_eq!(core.eval(first, &scope), Ok(expected));
            assert_eq!(core.steps, before.saturating_add(1));
        }
        assert_eq!(snapshot(&core), baseline);
    }
    core.caches.recall.clear();
    assert_eq!(core.caches.recall.soft_chain.tables_size(), 0);
    Ok(())
}

#[test]
fn metered_chain_dags_preserve_rollback_steps_and_heap_at_each_depth() -> Made<()> {
    let (mut tables, library, _, name, prop) = setup_base(LIMITS)?;
    let far = push_node(&mut tables, ExportNode::BVar(16_384))?;
    let body = push_node(&mut tables, ExportNode::BVar(0))?;
    let mut seed = far;
    for _ in 0..4 {
        seed = push_node(&mut tables, ExportNode::Let(prop, seed, body))?;
    }
    let mut project = |mut value, count| -> Made<_> {
        for _ in 0..count {
            value = push_node(&mut tables, ExportNode::Proj(name, 0, value))?;
        }
        Ok(value)
    };
    let shared = project(seed, 10)?;
    let deeper = project(shared, 5)?;
    let last = project(far, 20)?;
    let head = push_node(&mut tables, ExportNode::App(last, deeper))?;
    let app = push_node(&mut tables, ExportNode::App(head, shared))?;
    let root = push_node(&mut tables, ExportNode::Proj(name, 0, app))?;
    let _ = push_node(&mut tables, ExportNode::App(root, root))?;
    let term = term_of(&tables, root)?;
    for max_depth in 16..=20 {
        let limits = Limits {
            max_depth,
            ..LIMITS
        };
        for pending in [true, false] {
            for switches in [Switches::NONE, Switches::ALL] {
                let mut core = make_core(&tables, &library, limits, switches);
                let scope = repeated_chain(&mut core, 16_385, 0).map_err(|e| format!("{e:?}"))?;
                if pending {
                    core.caches.begin_pending();
                }
                let (steps, nodes) = (core.steps, core.heap.size());
                let result = core.attempt(100, |c| c.eval(term, &scope));
                let used = (
                    core.steps.saturating_sub(steps),
                    core.heap.size().saturating_sub(nodes),
                );
                assert_eq!(result, Ok(None));
                assert_eq!(used, (u64::from(max_depth).saturating_add(15), 10));
                if pending {
                    core.caches.end_pending();
                }
                assert_eq!(
                    (core.depth, core.outer_eval_frames, core.args.len()),
                    (0, 0, 0)
                );
                assert_eq!(core.caches.recall.soft_chain.tables_size(), 0);
            }
        }
    }
    Ok(())
}
