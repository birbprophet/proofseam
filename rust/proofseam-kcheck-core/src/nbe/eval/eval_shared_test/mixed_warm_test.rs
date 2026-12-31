use alloc::format;
use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail, Res};
use super::super::super::library::Library;
use super::super::super::model::script::{LIMITS, Made};
use super::super::super::state::{Core, Switches};
use super::super::super::tables::Tables;
use super::super::super::term::{Node, TermId};
use super::super::super::value::{Scope, Val};
use super::{
    VALUE_ONLY, bind_locals, build_let_dag, build_proj_dag, make_core, min_limit, push_node,
    setup_base, term_of,
};
use crate::expr::{ExportId, ExportNode};
use crate::limits::Limits;

fn check_exact_cliff(
    tables: &Tables,
    library: &Library,
    term: TermId,
    ty_term: TermId,
    bind_count: u32,
    switches: Switches,
    (kind, cap): (u8, u64),
) -> bool {
    let cap32 = u32::try_from(cap).unwrap_or(u32::MAX);
    let limits = Limits {
        max_steps: if kind == 0 { cap } else { LIMITS.max_steps },
        max_depth: if kind == 1 { cap32 } else { LIMITS.max_depth },
        max_nodes: if kind == 2 { cap32 } else { LIMITS.max_nodes },
    };
    let mut core = make_core(tables, library, limits, switches);
    let Ok(ty) = core.eval(ty_term, &Scope::empty()) else {
        return false;
    };
    let Ok(scope) = bind_locals(&mut core, bind_count, ty) else {
        return false;
    };
    core.eval(term, &scope)
        .and_then(|_| core.eval(term, &scope))
        .is_ok()
}

fn build_mixed_range_fixture(
    is_proj: bool,
    cold_count: u32,
) -> Made<(Tables, Library, ExportId, ExportId, ExportId, Vec<ExportId>)> {
    let (mut tables, library, comb, struct_name, prop) = setup_base(LIMITS)?;
    let hot = if is_proj {
        build_proj_dag(&mut tables, comb, struct_name, 511, 6)?
    } else {
        build_let_dag(&mut tables, comb, prop, 511, 6)?
    };
    let mut deep_hot = hot;
    for _ in 0..6 {
        deep_hot = if is_proj {
            push_node(&mut tables, ExportNode::Proj(struct_name, 0, deep_hot))?
        } else {
            let bv0 = push_node(&mut tables, ExportNode::BVar(0))?;
            push_node(&mut tables, ExportNode::Let(prop, deep_hot, bv0))?
        };
    }
    let mut spine = push_node(&mut tables, ExportNode::App(prop, deep_hot))?;
    let mut colds = Vec::new();
    for idx in 0..cold_count {
        let bv = push_node(
            &mut tables,
            ExportNode::BVar(16_383_u32.saturating_sub(idx)),
        )?;
        let mut inner = prop;
        for _ in 0..5 {
            inner = push_node(&mut tables, ExportNode::App(inner, bv))?;
        }
        let cold = if is_proj {
            push_node(&mut tables, ExportNode::Proj(struct_name, 0, inner))?
        } else {
            let bv0 = push_node(&mut tables, ExportNode::BVar(0))?;
            push_node(&mut tables, ExportNode::Let(prop, inner, bv0))?
        };
        let _ = push_node(&mut tables, ExportNode::App(prop, cold))?;
        spine = push_node(&mut tables, ExportNode::App(spine, cold))?;
        colds.push(cold);
    }
    spine = push_node(&mut tables, ExportNode::App(spine, hot))?;
    Ok((tables, library, prop, hot, spine, colds))
}

fn verify_mixed_range_isolation(
    tables: &Tables,
    library: &Library,
    ty_term: TermId,
    hot: ExportId,
    colds: &[ExportId],
    bind_count: u32,
) -> Made<()> {
    let mut core = make_core(tables, library, LIMITS, Switches::ALL);
    let ty = core
        .eval(ty_term, &Scope::empty())
        .map_err(|e| format!("{e:?}"))?;
    let scope = bind_locals(&mut core, bind_count, ty).map_err(|e| format!("{e:?}"))?;
    let hot_term = term_of(tables, hot)?;
    let _ = core.eval(hot_term, &scope).map_err(|e| format!("{e:?}"))?;
    let far_before = (
        core.caches.recall.soft_far.slots.clone(),
        core.caches.recall.soft_far.words.clone(),
        core.caches.recall.soft_far.len,
        core.caches.recall.soft_far.buf.len(),
    );
    assert!(far_before.2 > 0);
    assert_eq!(core.caches.recall.soft_deep.held(), 0);

    let mut deep_wiped = false;
    let mut prev_deep_words = 0_usize;
    for &cold in colds {
        let cold_term = term_of(tables, cold)?;
        let _ = core.eval(cold_term, &scope).map_err(|e| format!("{e:?}"))?;
        let cur_words = core.caches.recall.soft_deep.words.len();
        if cur_words < prev_deep_words {
            deep_wiped = true;
        }
        prev_deep_words = cur_words;
    }
    assert!(
        deep_wiped,
        "expected soft_deep arena wipe during 65 cold deep keys"
    );
    assert_eq!(
        (
            core.caches.recall.soft_far.slots.as_slice(),
            core.caches.recall.soft_far.words.as_slice(),
            core.caches.recall.soft_far.len,
            core.caches.recall.soft_far.buf.len(),
        ),
        (
            far_before.0.as_slice(),
            far_before.1.as_slice(),
            far_before.2,
            far_before.3,
        )
    );
    Ok(())
}

#[test]
fn mixed_range_deep_overflow_and_collisions_never_regress_legacy_far_cliffs() -> Made<()> {
    let bind_count = 16_384_u32;
    let (tables, library, prop, hot, spine, colds) = build_mixed_range_fixture(true, 65)?;
    let term = term_of(&tables, spine)?;
    let ty_term = term_of(&tables, prop)?;

    let mut all_cliffs = [0_u64; 3];
    let mut none_cliffs = [0_u64; 3];
    for kind in 0_u8..3 {
        let none = min_limit(
            &tables,
            &library,
            term,
            ty_term,
            bind_count,
            Switches::NONE,
            kind,
        )?;
        let all = min_limit(
            &tables,
            &library,
            term,
            ty_term,
            bind_count,
            Switches::ALL,
            kind,
        )?;
        let value = min_limit(
            &tables, &library, term, ty_term, bind_count, VALUE_ONLY, kind,
        )?;
        assert!(
            all <= none && value <= none,
            "mixed proj kind={kind}: all={all} value={value} none={none}"
        );
        assert!(check_exact_cliff(
            &tables,
            &library,
            term,
            ty_term,
            bind_count,
            Switches::ALL,
            (kind, all),
        ));
        assert!(!check_exact_cliff(
            &tables,
            &library,
            term,
            ty_term,
            bind_count,
            Switches::ALL,
            (kind, all.saturating_sub(1)),
        ));
        if let Some(slot) = all_cliffs.get_mut(usize::from(kind)) {
            *slot = all;
        }
        if let Some(slot) = none_cliffs.get_mut(usize::from(kind)) {
            *slot = none;
        }
    }
    assert_eq!(all_cliffs, [313, 13, 16_539]);
    let [steps, depth, nodes] = none_cliffs;
    let [cached_steps, ..] = all_cliffs;
    assert!(steps > cached_steps);
    assert_eq!((depth, nodes), (13, 16_539));

    let (let_tables, let_library, let_prop, _, let_spine, _) =
        build_mixed_range_fixture(false, 65)?;
    let let_term = term_of(&let_tables, let_spine)?;
    let let_ty = term_of(&let_tables, let_prop)?;
    for kind in 0_u8..3 {
        let none = min_limit(
            &let_tables,
            &let_library,
            let_term,
            let_ty,
            bind_count,
            Switches::NONE,
            kind,
        )?;
        let all = min_limit(
            &let_tables,
            &let_library,
            let_term,
            let_ty,
            bind_count,
            Switches::ALL,
            kind,
        )?;
        let value = min_limit(
            &let_tables,
            &let_library,
            let_term,
            let_ty,
            bind_count,
            VALUE_ONLY,
            kind,
        )?;
        assert!(
            all <= none && value <= none,
            "mixed let kind={kind}: all={all} value={value} none={none}"
        );
    }

    verify_mixed_range_isolation(&tables, &library, ty_term, hot, &colds, bind_count)
}

fn open_warm_tail(core: &mut Core<'_>) -> Res<(TermId, Val)> {
    let zero = core.levels.zero();
    let prop = core.make(Node::Sort(zero))?;
    let mut tail = core.make(Node::BVar(6))?;
    for _ in 0..5 {
        tail = core.make(Node::Pi(prop, tail))?;
    }
    Ok((tail, core.eval(prop, &Scope::empty())?))
}

fn compare_warm_tail(
    core: &mut Core<'_>,
    tail: TermId,
    dom: Val,
    capture: Val,
    right: u32,
) -> Res<u64> {
    let mut scope = Scope::empty();
    for _ in 0..right {
        core.heap.extend(&mut scope, dom)?;
    }
    core.heap.extend(&mut scope, capture)?;
    let mut close = |index| {
        let var = core.make(Node::BVar(index))?;
        let pi = core.make(Node::Pi(var, tail))?;
        core.eval(pi, &scope)
    };
    let (a, b) = (close(1)?, close(right)?);
    assert_ne!(a, b);
    let start = core.steps;
    assert!(core.conv(a, b)?);
    Ok(core.steps.saturating_sub(start))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct WarmDeepTrace {
    total_steps: u64,
    first_a: u64,
    first_b: u64,
    recheck_a: u64,
    gen_before: u64,
    gen_after: u64,
    deep_wiped: bool,
}

fn run_warm_deep_trace(
    tables: &Tables,
    library: &Library,
    ty_term: TermId,
    colds: &[ExportId],
    limits: Limits,
    count: usize,
    pending_rollback: bool,
) -> Res<WarmDeepTrace> {
    let mut core = make_core(tables, library, limits, Switches::ALL);
    let ty = core.eval(ty_term, &Scope::empty())?;
    let scope = bind_locals(&mut core, 16_384, ty)?;
    let (tail, dom) = open_warm_tail(&mut core)?;
    let zero = core.levels.zero();
    let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
    let cap_a = core.sort(zero)?;
    let cap_b = core.sort(one)?;
    let first_a = compare_warm_tail(&mut core, tail, dom, cap_a, 2)?;
    let first_b = compare_warm_tail(&mut core, tail, dom, cap_b, 2)?;
    let gen_before = core.caches.recall.evictions;
    let mut deep_wiped = false;
    if pending_rollback {
        core.caches.begin_pending();
        for &cold in colds.iter().take(count) {
            let cold_term = tables
                .resolve_export(cold)
                .map(|expr| TermId(expr.0))
                .ok_or(Fail::Invalid)?;
            let _ = core.eval(cold_term, &scope)?;
        }
        assert_ne!(core.caches.recall.soft_deep.noted.len(), 0);
        core.caches.end_pending();
        assert_eq!(core.caches.recall.soft_deep.held_pending(), 0);
    } else {
        let mut prev_words = 0_usize;
        for &cold in colds.iter().take(count) {
            let cold_term = tables
                .resolve_export(cold)
                .map(|expr| TermId(expr.0))
                .ok_or(Fail::Invalid)?;
            let _ = core.eval(cold_term, &scope)?;
            let cur_words = core.caches.recall.soft_deep.words.len();
            if cur_words < prev_words {
                deep_wiped = true;
            }
            prev_words = cur_words;
        }
    }
    let gen_after = core.caches.recall.evictions;
    let recheck_a = compare_warm_tail(&mut core, tail, dom, cap_a, 3)?;
    Ok(WarmDeepTrace {
        total_steps: core.steps,
        first_a,
        first_b,
        recheck_a,
        gen_before,
        gen_after,
        deep_wiped,
    })
}

#[test]
fn warm_binders_survive_deep_arena_wipe_and_pending_rollback() -> Made<()> {
    let (tables, library, prop, _, _, colds) = build_mixed_range_fixture(true, 65)?;
    let ty_term = term_of(&tables, prop)?;
    for (count, pending_rollback, want_steps, want_wipe) in [
        (64_usize, false, 155_u64, false),
        (65, false, 157, true),
        (1, true, 29, false),
    ] {
        let full = run_warm_deep_trace(
            &tables,
            &library,
            ty_term,
            &colds,
            LIMITS,
            count,
            pending_rollback,
        )
        .map_err(|e| format!("{e:?}"))?;
        assert_eq!(
            (full.first_a, full.first_b, full.recheck_a, full.total_steps),
            (8, 8, 3, want_steps),
            "count={count} pending_rollback={pending_rollback}"
        );
        assert_eq!(
            full.gen_after, full.gen_before,
            "legacy generation advanced on deep-only event: count={count} pending_rollback={pending_rollback}"
        );
        assert_eq!(
            full.deep_wiped, want_wipe,
            "count={count} pending_rollback={pending_rollback}"
        );
        let at_cap = run_warm_deep_trace(
            &tables,
            &library,
            ty_term,
            &colds,
            Limits {
                max_steps: want_steps,
                ..LIMITS
            },
            count,
            pending_rollback,
        );
        assert_eq!(
            at_cap,
            Ok(full),
            "exact cap rejected: count={count} pending_rollback={pending_rollback}"
        );
        let below_cap = run_warm_deep_trace(
            &tables,
            &library,
            ty_term,
            &colds,
            Limits {
                max_steps: want_steps.saturating_sub(1),
                ..LIMITS
            },
            count,
            pending_rollback,
        );
        assert_eq!(
            below_cap,
            Err(Code::STEPS),
            "cap - 1 accepted: count={count} pending_rollback={pending_rollback}"
        );
    }
    Ok(())
}
