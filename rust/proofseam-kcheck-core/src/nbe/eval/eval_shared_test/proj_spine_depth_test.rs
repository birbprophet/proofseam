use alloc::format;
use alloc::vec::Vec;

use super::super::super::model::script::{LIMITS, Made};
use super::super::super::state::{Core, Switches};
use super::super::super::tables::Tables;
use super::helpers_test::{min_nodes_for, pure_proj_spine, wrapped_scope, wrapped_scope_res};
use super::{make_core, push_node, setup_base, term_of, val_tree_eq};
use crate::expr::ExportNode;
use crate::limits::Limits;

#[test]
fn nine_node_shared_far_app_preserves_max_nodes_parity() -> Made<()> {
    let (mut tables, library, comb, struct_name, prop) = setup_base(LIMITS)?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
    let v0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let v31 = push_node(&mut tables, ExportNode::BVar(31))?;
    let a1 = push_node(&mut tables, ExportNode::App(v31, v0))?;
    let a2 = push_node(&mut tables, ExportNode::App(a1, v0))?;
    let a3 = push_node(&mut tables, ExportNode::App(a2, v0))?;
    let proj_spine = pure_proj_spine(&mut tables, struct_name, a3, 6)?;
    let &proj6 = proj_spine.last().ok_or("proj6")?;
    let outer9 = push_node(&mut tables, ExportNode::App(proj6, v0))?;
    let _ = push_node(&mut tables, ExportNode::App(f, outer9))?;
    let _ = push_node(&mut tables, ExportNode::App(f, outer9))?;
    let term9 = term_of(&tables, outer9)?;

    let proj1 = push_node(&mut tables, ExportNode::Proj(struct_name, 0, a2))?;
    let outer8 = push_node(&mut tables, ExportNode::App(proj1, v0))?;
    let _ = push_node(&mut tables, ExportNode::App(f, outer8))?;
    let _ = push_node(&mut tables, ExportNode::App(f, outer8))?;
    let term8 = term_of(&tables, outer8)?;

    let prop_term = term_of(&tables, prop)?;
    for (label, target, want_size, want_far) in
        [("nine", term9, 15_u32, true), ("eight", term8, 8_u32, true)]
    {
        let eval_once = |c: &mut Core<'_>, _t: &Tables| {
            let scope = wrapped_scope_res(c, prop_term, 32)?;
            c.eval(target, &scope)
        };
        let nodes_all = min_nodes_for(&tables, &library, LIMITS, Switches::ALL, eval_once)?;
        let nodes_none = min_nodes_for(&tables, &library, LIMITS, Switches::NONE, eval_once)?;
        assert!(
            nodes_all <= nodes_none,
            "{label}: nodes_all={nodes_all} > nodes_none={nodes_none}"
        );
        let mut core_all = make_core(&tables, &library, LIMITS, Switches::ALL);
        let mut core_none = make_core(&tables, &library, LIMITS, Switches::NONE);
        let scope_all = wrapped_scope(&mut core_all, prop_term, 32)?;
        let scope_none = wrapped_scope(&mut core_none, prop_term, 32)?;
        let info = core_all.heap.terms.get(target);
        assert_eq!(info.size(), want_size, "{label} size");
        assert_eq!(info.uses_far(), want_far, "{label} uses_far");
        let slots_before_all = core_all.heap.size();
        let slots_before_none = core_none.heap.size();
        let val_all = core_all
            .eval(target, &scope_all)
            .map_err(|e| format!("{label} all: {e:?}"))?;
        let val_none = core_none
            .eval(target, &scope_none)
            .map_err(|e| format!("{label} none: {e:?}"))?;
        assert!(
            val_tree_eq(&core_all, val_all, &core_none, val_none),
            "{label} value mismatch"
        );
        assert_eq!(
            core_all.heap.size().saturating_sub(slots_before_all),
            core_none.heap.size().saturating_sub(slots_before_none),
            "{label} allocated extra heap slot under ALL"
        );
        let steps_before = core_all.steps;
        let hit_val = core_all
            .eval(target, &scope_all)
            .map_err(|e| format!("{label} hit: {e:?}"))?;
        assert_eq!(hit_val, val_all);
        if want_size > 8 {
            assert!(
                core_all.steps.saturating_sub(steps_before) <= 1,
                "{label} expected memo hit on second eval"
            );
        }
    }
    Ok(())
}

fn check_deep_far_var_proj_depth(depth: usize) -> Made<u64> {
    let (mut tables, library, comb, struct_name, prop) = setup_base(LIMITS)?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
    let v0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let v31 = push_node(&mut tables, ExportNode::BVar(31))?;
    let mut p_cur = v31;
    let mut apps = Vec::with_capacity(depth);
    for _ in 0..depth {
        p_cur = push_node(&mut tables, ExportNode::Proj(struct_name, 0, p_cur))?;
        let a_i = push_node(&mut tables, ExportNode::App(p_cur, v0))?;
        apps.push(a_i);
    }
    let mut chain = f;
    for &a_i in &apps {
        chain = push_node(&mut tables, ExportNode::App(chain, a_i))?;
    }
    for &a_i in apps.iter().rev() {
        chain = push_node(&mut tables, ExportNode::App(chain, a_i))?;
    }
    let root_term = term_of(&tables, chain)?;
    let tip_term = term_of(&tables, *apps.last().ok_or("tip")?)?;
    let prop_term = term_of(&tables, prop)?;
    let limits = Limits {
        max_steps: 20_000_000,
        max_depth: 8_000,
        max_nodes: 1 << 21,
    };
    let mut core_all = make_core(&tables, &library, limits, Switches::ALL);
    let mut core_none = make_core(&tables, &library, limits, Switches::NONE);
    let scope_all = wrapped_scope(&mut core_all, prop_term, 32)?;
    let scope_none = wrapped_scope(&mut core_none, prop_term, 32)?;
    let tip_info = core_all.heap.terms.get(tip_term);
    assert!(tip_info.shared());
    assert!(tip_info.uses_far());
    let val_all = core_all
        .eval(root_term, &scope_all)
        .map_err(|e| format!("d={depth} all: {e:?}"))?;
    let steps_all = core_all.steps;
    let tip_first = core_all
        .eval(tip_term, &scope_all)
        .map_err(|e| format!("d={depth} tip first: {e:?}"))?;
    let steps_before_hit = core_all.steps;
    let hit_val = core_all
        .eval(tip_term, &scope_all)
        .map_err(|e| format!("d={depth} hit: {e:?}"))?;
    let hit_steps = core_all.steps.saturating_sub(steps_before_hit);
    assert_eq!(hit_val, tip_first);
    assert!(
        hit_steps <= 1,
        "d={depth} expected memo hit on tip, took {hit_steps} steps"
    );
    let _ = core_all
        .eval(root_term, &scope_all)
        .map_err(|e| format!("d={depth} repeat: {e:?}"))?;
    let val_none = core_none
        .eval(root_term, &scope_none)
        .map_err(|e| format!("d={depth} none: {e:?}"))?;
    assert!(
        val_tree_eq(&core_all, val_all, &core_none, val_none),
        "d={depth} value mismatch"
    );
    assert!(
        steps_all <= core_none.steps,
        "d={depth} steps_all={steps_all} > steps_none={}",
        core_none.steps
    );
    let tip_none = core_none
        .eval(tip_term, &scope_none)
        .map_err(|e| format!("d={depth} tip none: {e:?}"))?;
    assert!(
        val_tree_eq(&core_all, hit_val, &core_none, tip_none),
        "d={depth} tip mismatch"
    );
    let nodes_eval = |c: &mut Core<'_>, _t: &Tables| {
        let scope = wrapped_scope_res(c, prop_term, 32)?;
        c.eval(root_term, &scope)
    };
    let nodes_all = min_nodes_for(&tables, &library, limits, Switches::ALL, nodes_eval)?;
    let nodes_none = min_nodes_for(&tables, &library, limits, Switches::NONE, nodes_eval)?;
    assert!(
        nodes_all <= nodes_none,
        "d={depth} nodes_all={nodes_all} > nodes_none={nodes_none}"
    );
    Ok(steps_all)
}

#[test]
fn deep_far_var_proj_spine_scales_linearly_and_preserves_parity() -> Made<()> {
    let s800 = check_deep_far_var_proj_depth(800)?;
    let s1600 = check_deep_far_var_proj_depth(1600)?;
    let s3200 = check_deep_far_var_proj_depth(3200)?;
    assert!(
        s1600 < s800.saturating_mul(3) && s3200 < s1600.saturating_mul(3),
        "expected linear scaling: s800={s800} s1600={s1600} s3200={s3200}"
    );
    Ok(())
}
