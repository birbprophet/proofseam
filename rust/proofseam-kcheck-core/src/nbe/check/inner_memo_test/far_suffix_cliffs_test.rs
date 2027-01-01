use alloc::vec::Vec;

use super::super::{Fail, Far, Res, Scope, TermId, Val};
use super::push_node;
use crate::expr::ExportNode;
use crate::level::Level;
use crate::limits::Limits;
use crate::nbe::library::Library;
use crate::nbe::state::{Core, Switches};
use crate::nbe::tables::Tables;

fn first_passing(mut lo: u64, mut hi: u64, mut check: impl FnMut(u64) -> bool) -> u64 {
    assert!(check(hi));
    while lo < hi {
        let mid = lo.saturating_add(hi.wrapping_sub(lo).wrapping_shr(1));
        if check(mid) {
            hi = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    lo
}

#[test]
fn stitch_d29e00d5_nine_hundred_shared_pi_suffix_cliff_matches_main() -> Res<()> {
    let base_limits = Limits {
        max_steps: 500_000,
        max_depth: 16_384,
        max_nodes: 1 << 20,
    };
    let lib = Library::new(Vec::new());
    let mut tables = Tables::new(base_limits, base_limits.max_nodes);
    let zero = tables.push_level(Level::Zero).ok_or(Fail::Nodes)?;
    let one = tables.push_level(Level::Succ(zero)).ok_or(Fail::Nodes)?;
    let two = tables.push_level(Level::Succ(one)).ok_or(Fail::Nodes)?;
    let prop = push_node(&mut tables, ExportNode::Sort(zero))?;
    let ty0 = push_node(&mut tables, ExportNode::Sort(one))?;
    let binders = 900_usize;
    let distinct = 450_usize;
    let binders_u32 = u32::try_from(binders).map_err(|_| Fail::Invalid)?;
    let leaf = push_node(&mut tables, ExportNode::BVar(binders_u32))?;
    let mut cur = push_node(&mut tables, ExportNode::Forall(leaf, prop))?;
    let mut prev_dom = prop;
    for i in 0..binders {
        let dom = if i < distinct {
            prev_dom = push_node(&mut tables, ExportNode::Forall(prop, prev_dom))?;
            prev_dom
        } else {
            prop
        };
        cur = push_node(&mut tables, ExportNode::Forall(dom, cur))?;
        let _ = push_node(&mut tables, ExportNode::Lam(prop, cur))?;
        let _ = push_node(&mut tables, ExportNode::Lam(ty0, cur))?;
    }
    let body = push_node(&mut tables, ExportNode::Forall(ty0, cur))?;
    let goal = push_node(&mut tables, ExportNode::Sort(two))?;
    let body_id = TermId(tables.resolve_export(body).ok_or(Fail::Invalid)?.0);
    let goal_id = TermId(tables.resolve_export(goal).ok_or(Fail::Invalid)?.0);
    let run = |switches: Switches, limits: Limits| -> (Res<Val>, u64, usize) {
        let mut core = Core::new(&tables, &lib, limits, switches, true, None);
        let expected = match core.eval(goal_id, &Scope::empty()) {
            Ok(v) => v,
            Err(e) => return (Err(e), core.steps, core.heap.size()),
        };
        let res = core.check_goal(body_id, &Scope::empty(), expected, false);
        (res, core.steps, core.heap.size())
    };
    let (res_all, steps_all, heap_all) = run(Switches::ALL, base_limits);
    let (res_none, _, _) = run(Switches::NONE, base_limits);
    assert!(res_all.is_ok());
    assert!(res_none.is_ok());
    let nodes = |s| {
        first_passing(1, u64::from(base_limits.max_nodes), |mid| {
            let max_nodes = u32::try_from(mid).unwrap_or(u32::MAX);
            run(
                s,
                Limits {
                    max_nodes,
                    ..base_limits
                },
            )
            .0
            .is_ok()
        })
    };
    let steps = |s| {
        first_passing(1, base_limits.max_steps, |max_steps| {
            run(
                s,
                Limits {
                    max_steps,
                    ..base_limits
                },
            )
            .0
            .is_ok()
        })
    };
    let depth = |s| {
        first_passing(1, u64::from(base_limits.max_depth), |mid| {
            let max_depth = u32::try_from(mid).unwrap_or(u32::MAX);
            run(
                s,
                Limits {
                    max_depth,
                    ..base_limits
                },
            )
            .0
            .is_ok()
        })
    };
    let nodes_all = nodes(Switches::ALL);
    let depth_all = depth(Switches::ALL);
    assert_eq!(nodes_all, 903);
    assert_eq!(steps_all, 1_359);
    assert_eq!(heap_all, 3_345);
    assert_eq!(depth_all, 2);
    assert!(nodes_all <= nodes(Switches::NONE));
    assert!(steps(Switches::ALL) <= steps(Switches::NONE));
    assert!(depth_all <= depth(Switches::NONE));
    Ok(())
}

#[test]
fn stitch_d29e00d5_all_vs_none_equivalence_and_tamper_rejection() -> Res<()> {
    let limits = Limits {
        max_steps: 2_000_000,
        max_depth: 16_384,
        max_nodes: 1 << 21,
    };
    let lib = Library::new(Vec::new());
    for tamper in [false, true] {
        let mut tables = Tables::new(limits, limits.max_nodes);
        let zero = tables.push_level(Level::Zero).ok_or(Fail::Nodes)?;
        let one = tables.push_level(Level::Succ(zero)).ok_or(Fail::Nodes)?;
        let prop = push_node(&mut tables, ExportNode::Sort(zero))?;
        let ty0 = push_node(&mut tables, ExportNode::Sort(one))?;
        let outer = 35_u32;
        let depth = 80_usize;
        let depth_u32 = u32::try_from(depth).map_err(|_| Fail::Invalid)?;
        let leaf_bv = push_node(
            &mut tables,
            ExportNode::BVar(outer.saturating_sub(1).saturating_add(depth_u32)),
        )?;
        let mut cur = push_node(&mut tables, ExportNode::Forall(leaf_bv, prop))?;
        for _ in 0..depth {
            cur = push_node(&mut tables, ExportNode::Forall(prop, cur))?;
        }
        let _ = push_node(&mut tables, ExportNode::Lam(ty0, cur))?;
        let _ = push_node(&mut tables, ExportNode::Lam(prop, cur))?;
        let mut val = cur;
        let mut goal = if tamper { prop } else { ty0 };
        for _ in 0..outer {
            val = push_node(&mut tables, ExportNode::Lam(ty0, val))?;
            goal = push_node(&mut tables, ExportNode::Forall(ty0, goal))?;
        }
        let val_id = TermId(tables.resolve_export(val).ok_or(Fail::Invalid)?.0);
        let goal_id = TermId(tables.resolve_export(goal).ok_or(Fail::Invalid)?.0);

        let run = |switches: Switches| -> (Res<Val>, u64, usize) {
            let mut core = Core::new(&tables, &lib, limits, switches, true, None);
            let expected = match core.eval(goal_id, &Scope::empty()) {
                Ok(v) => v,
                Err(e) => return (Err(e), core.steps, 0),
            };
            let res = core.check_goal(val_id, &Scope::empty(), expected, false);
            let far_size = core.caches.far.iter().flatten().map(Far::size).sum();
            (res, core.steps, far_size)
        };
        let (res_all, steps_all, _size_all) = run(Switches::ALL);
        let (res_none, steps_none, size_none) = run(Switches::NONE);
        assert_eq!(res_all.is_ok(), !tamper);
        assert_eq!(res_none.is_ok(), !tamper);
        assert_eq!(size_none, 0);
        assert!(steps_all <= steps_none);
        if tamper {
            assert_eq!(res_all.err(), res_none.err());
        }
    }
    Ok(())
}
