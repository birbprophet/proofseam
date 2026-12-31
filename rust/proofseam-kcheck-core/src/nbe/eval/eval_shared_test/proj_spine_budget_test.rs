use alloc::format;
use alloc::string::String;

use super::super::super::fail::Res;
use super::super::super::library::Library;
use super::super::super::model::script::{LIMITS, Made};
use super::super::super::state::{Core, Switches};
use super::super::super::tables::Tables;
use super::super::super::term::{SIZE_MAX, TermId};
use super::super::super::value::Val;
use super::helpers_test::{min_nodes_for, pure_proj_spine, wrapped_scope, wrapped_scope_res};
use super::{make_core, push_node, setup_base, term_of, val_tree_eq};
use crate::expr::{ExportId, ExportNode};
use crate::level::Level;
use crate::limits::Limits;

#[test]
fn proj_spine_increments_size_saturates_and_clears_flags() -> Made<()> {
    let depth = usize::try_from(SIZE_MAX)
        .map_err(|_| "size_max")?
        .saturating_add(64);
    let (mut tables, library, comb, struct_name, _) = setup_base(LIMITS)?;
    let u = tables.intern_name("u").ok_or("u")?;
    let pu = tables.push_level(Level::Param(u)).ok_or("pu")?;
    let levels = tables.intern_levels(&[pu]).ok_or("levels")?;
    let open_root = push_node(&mut tables, ExportNode::BVar(0))?;
    let poly_root = push_node(&mut tables, ExportNode::Const(comb, levels))?;
    let open_spine = pure_proj_spine(&mut tables, struct_name, open_root, depth)?;
    let poly_spine = pure_proj_spine(&mut tables, struct_name, poly_root, depth)?;
    let shared_child = push_node(&mut tables, ExportNode::Proj(struct_name, 0, open_root))?;
    let _ = push_node(&mut tables, ExportNode::App(shared_child, shared_child))?;
    let single_proj = push_node(&mut tables, ExportNode::Proj(struct_name, 0, shared_child))?;
    let core = make_core(&tables, &library, LIMITS, Switches::ALL);
    let base_params = core.heap.terms.get(term_of(&tables, poly_root)?).params();
    assert_ne!(base_params, 0);
    for (k, (&open_id, &poly_id)) in open_spine.iter().zip(&poly_spine).enumerate() {
        let expected_size = u32::try_from(k.saturating_add(1))
            .unwrap_or(SIZE_MAX)
            .min(SIZE_MAX);
        let open_info = core.heap.terms.get(term_of(&tables, open_id)?);
        let poly_info = core.heap.terms.get(term_of(&tables, poly_id)?);
        assert_eq!(open_info.size(), expected_size, "open k={k}");
        assert_eq!(open_info.params(), 0, "open k={k}");
        assert!(!open_info.closed(), "open k={k}");
        assert_eq!(poly_info.size(), expected_size, "poly k={k}");
        assert_eq!(poly_info.params(), base_params, "poly k={k}");
        assert!(poly_info.closed(), "poly k={k}");
    }
    let child_info = core.heap.terms.get(term_of(&tables, shared_child)?);
    let single_info = core.heap.terms.get(term_of(&tables, single_proj)?);
    assert!(child_info.shared());
    assert!(!single_info.shared());
    assert_eq!(single_info.size(), 3);
    assert_eq!(single_info.params(), 0);
    Ok(())
}

fn min_steps_for<F>(
    tables: &Tables,
    library: &Library,
    limits: Limits,
    switches: Switches,
    hi: u64,
    mut run: F,
) -> Made<u64>
where
    F: FnMut(&mut Core<'_>, &Tables) -> Res<Val>,
{
    let mut best = None;
    let mut lo = 0_u64;
    let mut hi = hi.max(1);
    while lo <= hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo).wrapping_shr(1));
        let mut probe = make_core(tables, library, limits, switches);
        if probe
            .attempt(mid, |c| run(c, tables))
            .is_ok_and(|v| v.is_some())
        {
            best = Some(mid);
            let Some(next) = mid.checked_sub(1) else {
                break;
            };
            hi = next;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    best.ok_or_else(|| String::from("min_steps"))
}

fn min_depth_for<F>(
    tables: &Tables,
    library: &Library,
    limits: Limits,
    switches: Switches,
    mut run: F,
) -> Made<u32>
where
    F: FnMut(&mut Core<'_>, &Tables) -> Res<Val>,
{
    let mut best = None;
    let mut lo = 0_u32;
    let mut hi = limits.max_depth;
    while lo <= hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo).wrapping_shr(1));
        let trial = Limits {
            max_depth: mid,
            ..limits
        };
        let mut probe = make_core(tables, library, trial, switches);
        if run(&mut probe, tables).is_ok() {
            best = Some(mid);
            let Some(next) = mid.checked_sub(1) else {
                break;
            };
            hi = next;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    best.ok_or_else(|| String::from("min_depth"))
}

fn measure_pure_proj_spine(
    tables: &Tables,
    library: &Library,
    prop: ExportId,
    root: TermId,
    limits: Limits,
    switches: Switches,
) -> Made<(u64, u64, u32, u32, Val)> {
    let prop_term = term_of(tables, prop)?;
    let mut core = make_core(tables, library, limits, switches);
    let scope = wrapped_scope(&mut core, prop_term, 1)?;
    let val = core
        .eval(root, &scope)
        .map_err(|e| format!("eval {switches:?}: {e:?}"))?;
    let eval_at = |c: &mut Core<'_>, _t: &Tables| {
        let pscope = wrapped_scope_res(c, prop_term, 1)?;
        c.eval(root, &pscope)
    };
    let min_steps = min_steps_for(tables, library, limits, switches, core.steps, eval_at)?;
    let min_depth = min_depth_for(tables, library, limits, switches, eval_at)?;
    let min_nodes = min_nodes_for(tables, library, limits, switches, eval_at)?;
    Ok((core.steps, min_steps, min_depth, min_nodes, val))
}

#[test]
fn deep_shared_proj_spine_memoizes_and_matches_none_and_rejects_tamper() -> Made<()> {
    let depth = 3_200_usize;
    let fanout = 16_usize;
    let limits = Limits {
        max_depth: 32_768,
        max_steps: 2_000_000,
        ..LIMITS
    };
    let (mut tables, library, comb, struct_name, prop) = setup_base(limits)?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
    let var = push_node(&mut tables, ExportNode::BVar(0))?;
    let spine_ids = pure_proj_spine(&mut tables, struct_name, var, depth)?;
    let &tip = spine_ids.last().ok_or("tip")?;
    let tip_term = term_of(&tables, tip)?;
    let mut root = tip;
    for _ in 0..fanout {
        let a = push_node(&mut tables, ExportNode::App(f, root))?;
        root = push_node(&mut tables, ExportNode::App(a, tip))?;
    }
    let root_term = term_of(&tables, root)?;
    let (steps_all, min_all, depth_all, nodes_all, val_all) =
        measure_pure_proj_spine(&tables, &library, prop, root_term, limits, Switches::ALL)?;
    let (steps_none, min_none, depth_none, nodes_none, val_none) =
        measure_pure_proj_spine(&tables, &library, prop, root_term, limits, Switches::NONE)?;
    let mut core_all = make_core(&tables, &library, limits, Switches::ALL);
    let mut core_none = make_core(&tables, &library, limits, Switches::NONE);
    let scope_all = wrapped_scope(&mut core_all, term_of(&tables, prop)?, 1)?;
    let scope_none = wrapped_scope(&mut core_none, term_of(&tables, prop)?, 1)?;
    let tip_info = core_all.heap.terms.get(tip_term);
    assert_eq!(tip_info.size(), SIZE_MAX);
    assert!(tip_info.shared());
    let eval_all = core_all
        .eval(root_term, &scope_all)
        .map_err(|e| format!("all: {e:?}"))?;
    let eval_none = core_none
        .eval(root_term, &scope_none)
        .map_err(|e| format!("none: {e:?}"))?;
    assert_eq!(eval_all, val_all);
    assert_eq!(eval_none, val_none);
    assert!(val_tree_eq(&core_all, eval_all, &core_none, eval_none));
    assert!(steps_all <= steps_none, "all={steps_all} none={steps_none}");
    assert!(min_all <= min_none, "min_all={min_all} min_none={min_none}");
    assert!(depth_all > 0 && depth_none > 0);
    assert!(
        depth_all <= depth_none,
        "depth_all={depth_all} depth_none={depth_none}"
    );
    assert!(nodes_all > 0 && nodes_none > 0);
    assert!(
        nodes_all <= nodes_none,
        "nodes_all={nodes_all} nodes_none={nodes_none}"
    );
    assert!(
        steps_all.saturating_mul(10) < steps_none,
        "expected >=10x step reduction: all={steps_all} none={steps_none}"
    );
    let alt_spine = {
        let mut cur = var;
        for step in 0..depth {
            let field = u32::from(step == depth.saturating_sub(1));
            cur = push_node(&mut tables, ExportNode::Proj(struct_name, field, cur))?;
        }
        cur
    };
    let mut tampered = tip;
    for step in 0..fanout {
        let a = push_node(&mut tables, ExportNode::App(f, tampered))?;
        let leaf = if step == fanout.saturating_sub(1) {
            alt_spine
        } else {
            tip
        };
        tampered = push_node(&mut tables, ExportNode::App(a, leaf))?;
    }
    let tampered_term = term_of(&tables, tampered)?;
    for switches in [Switches::ALL, Switches::NONE] {
        let mut core = make_core(&tables, &library, limits, switches);
        let scope = wrapped_scope(&mut core, term_of(&tables, prop)?, 1)?;
        let good_val = core
            .eval(root_term, &scope)
            .map_err(|e| format!("good {switches:?}: {e:?}"))?;
        let bad_val = core
            .eval(tampered_term, &scope)
            .map_err(|e| format!("bad {switches:?}: {e:?}"))?;
        assert_ne!(good_val, bad_val, "tamper aliased under {switches:?}");
        assert!(
            !val_tree_eq(&core, good_val, &core, bad_val),
            "tamper matched structurally under {switches:?}"
        );
    }
    Ok(())
}

#[test]
fn shared_far_app_with_proj_spine_does_not_raise_max_nodes_cliff() -> Made<()> {
    let (mut tables, library, comb, struct_name, prop) = setup_base(LIMITS)?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
    let v0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let v31 = push_node(&mut tables, ExportNode::BVar(31))?;
    let proj_spine = pure_proj_spine(&mut tables, struct_name, v31, 6)?;
    let &proj6 = proj_spine.last().ok_or("proj6")?;
    let shared_app = push_node(&mut tables, ExportNode::App(proj6, v0))?;
    let _ = push_node(&mut tables, ExportNode::App(f, shared_app))?;
    let _ = push_node(&mut tables, ExportNode::App(f, shared_app))?;
    let app_term = term_of(&tables, shared_app)?;
    let follow_up = push_node(&mut tables, ExportNode::App(f, shared_app))?;
    let follow_term = term_of(&tables, follow_up)?;
    let prop_term = term_of(&tables, prop)?;
    let eval_once = |c: &mut Core<'_>, _t: &Tables| {
        let scope = wrapped_scope_res(c, prop_term, 32)?;
        c.eval(app_term, &scope)
    };
    let eval_twice = |c: &mut Core<'_>, _t: &Tables| {
        let scope = wrapped_scope_res(c, prop_term, 32)?;
        let _ = c.eval(app_term, &scope)?;
        c.eval(follow_term, &scope)
    };
    let nodes_all = min_nodes_for(&tables, &library, LIMITS, Switches::ALL, eval_once)?;
    let nodes_none = min_nodes_for(&tables, &library, LIMITS, Switches::NONE, eval_once)?;
    assert!(
        nodes_all <= nodes_none,
        "single eval nodes_all={nodes_all} nodes_none={nodes_none}"
    );
    let follow_all = min_nodes_for(&tables, &library, LIMITS, Switches::ALL, eval_twice)?;
    let follow_none = min_nodes_for(&tables, &library, LIMITS, Switches::NONE, eval_twice)?;
    assert!(
        follow_all <= follow_none,
        "follow-up eval follow_all={follow_all} follow_none={follow_none}"
    );
    let mut core_all = make_core(&tables, &library, LIMITS, Switches::ALL);
    let mut core_none = make_core(&tables, &library, LIMITS, Switches::NONE);
    let scope_all = wrapped_scope(&mut core_all, prop_term, 32)?;
    let scope_none = wrapped_scope(&mut core_none, prop_term, 32)?;
    let info = core_all.heap.terms.get(app_term);
    assert_eq!(info.size(), 9);
    assert!(info.shared());
    assert!(info.uses_far());
    let slots_before_all = core_all.heap.size();
    let slots_before_none = core_none.heap.size();
    let val_all = core_all
        .eval(app_term, &scope_all)
        .map_err(|e| format!("all: {e:?}"))?;
    let val_none = core_none
        .eval(app_term, &scope_none)
        .map_err(|e| format!("none: {e:?}"))?;
    assert!(val_tree_eq(&core_all, val_all, &core_none, val_none));
    assert_eq!(
        core_all.heap.size().saturating_sub(slots_before_all),
        core_none.heap.size().saturating_sub(slots_before_none),
        "eval_shared_app materialized an extra heap slot under ALL"
    );
    let steps_before_hit = core_all.steps;
    let hit_val = core_all
        .eval(app_term, &scope_all)
        .map_err(|e| format!("all hit: {e:?}"))?;
    assert_eq!(hit_val, val_all);
    assert!(
        core_all.steps.saturating_sub(steps_before_hit) <= 1,
        "expected far-key memo hit on second eval"
    );
    Ok(())
}
