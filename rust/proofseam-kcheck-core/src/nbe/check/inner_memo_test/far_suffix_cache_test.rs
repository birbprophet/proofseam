use alloc::vec::Vec;

use super::super::{Fail, Far, Res, TermId};
use super::push_node;
use crate::expr::{ExportId, ExportNode};
use crate::level::Level;
use crate::limits::Limits;
use crate::nbe::library::Library;
use crate::nbe::state::{Core, Switches};
use crate::nbe::tables::Tables;

fn shared_far_suffix_terms(
    tables: &mut Tables,
    count: usize,
    suffix_depth: usize,
) -> Res<(Vec<TermId>, TermId)> {
    let zero = tables.push_level(Level::Zero).ok_or(Fail::Nodes)?;
    let one = tables.push_level(Level::Succ(zero)).ok_or(Fail::Nodes)?;
    let prop = push_node(tables, ExportNode::Sort(zero))?;
    let ty0 = push_node(tables, ExportNode::Sort(one))?;
    let outer = 35_u32;
    let depth_u32 = u32::try_from(suffix_depth).map_err(|_| Fail::Invalid)?;
    let mut suffixes = Vec::with_capacity(count);
    for i in 0..count {
        let shift = u32::try_from(i & 7).map_err(|_| Fail::Invalid)?;
        let bv = push_node(
            tables,
            ExportNode::BVar(
                outer
                    .saturating_sub(1)
                    .saturating_add(depth_u32)
                    .saturating_sub(shift),
            ),
        )?;
        let mut cur = push_node(tables, ExportNode::Forall(bv, prop))?;
        for _ in 0..suffix_depth {
            let dom = if i & 1 == 0 { prop } else { ty0 };
            cur = push_node(tables, ExportNode::Forall(dom, cur))?;
        }
        let _ = push_node(tables, ExportNode::Lam(prop, cur))?;
        let _ = push_node(tables, ExportNode::Lam(ty0, cur))?;
        suffixes.push(TermId(tables.resolve_export(cur).ok_or(Fail::Invalid)?.0));
    }
    let leaf_bv = push_node(tables, ExportNode::BVar(outer.saturating_add(1)))?;
    let mut used_term = push_node(tables, ExportNode::Forall(leaf_bv, prop))?;
    for k in 0..34_u32 {
        let dom = if k == 0 {
            push_node(tables, ExportNode::BVar(33))?
        } else {
            prop
        };
        used_term = push_node(tables, ExportNode::Forall(dom, used_term))?;
    }
    let _ = push_node(tables, ExportNode::Lam(prop, used_term))?;
    let _ = push_node(tables, ExportNode::Lam(ty0, used_term))?;
    let used_id = TermId(tables.resolve_export(used_term).ok_or(Fail::Invalid)?.0);
    Ok((suffixes, used_id))
}

#[test]
fn stitch_d29e00d5_shared_far_suffixes_cache_exact() -> Res<()> {
    let limits = Limits {
        max_steps: 2_000_000,
        max_depth: 16_384,
        max_nodes: 1 << 21,
    };
    let lib = Library::new(Vec::new());
    let mut tables = Tables::new(limits, limits.max_nodes);
    let (suffixes, used_term) = shared_far_suffix_terms(&mut tables, 8, 600)?;

    let mut core_all = Core::new(&tables, &lib, limits, Switches::ALL, true, None);
    let mut core_none = Core::new(&tables, &lib, limits, Switches::NONE, true, None);
    for (idx, &term) in suffixes.iter().enumerate() {
        assert!(!super::super::bound(&mut core_all, term, true, true));
        assert!(super::super::bound(&mut core_none, term, true, true));
        if idx < 2 {
            assert!(core_all.caches.far[0][1].local.is_none());
            assert_eq!(core_all.caches.far[0][1].size(), 0);
        } else {
            assert!(core_all.caches.far[0][1].local.is_some());
        }
    }
    assert!(core_none.caches.far[0][1].local.is_none());
    assert_eq!(core_none.caches.far[0][1].fast, [0, 0]);
    assert_eq!(core_none.caches.far[0][1].size(), 0);

    for _ in 0..50 {
        for &term in &suffixes {
            assert!(!super::super::bound(&mut core_all, term, true, true));
            assert_eq!(core_all.caches.far[0][1].local_get(term), Some(false));
        }
    }

    assert!(super::super::bound(&mut core_all, used_term, true, true));
    assert_eq!(core_all.caches.far[0][1].local_get(used_term), Some(true));
    for _ in 0..20 {
        assert!(super::super::bound(&mut core_all, used_term, true, true));
    }

    let mut fresh_tables = Tables::new(limits, limits.max_nodes);
    let (fresh_suffixes, _) = shared_far_suffix_terms(&mut fresh_tables, 2, 600)?;
    let uncached = *fresh_suffixes.first().ok_or(Fail::Invalid)?;
    let mut fresh_core = Core::new(&fresh_tables, &lib, limits, Switches::ALL, true, None);
    assert!(!super::super::bound(&mut fresh_core, uncached, true, true));
    assert_eq!(fresh_core.caches.far[0][1].local_get(uncached), Some(false));
    assert!(fresh_core.caches.far[0][1].local.is_none());

    fresh_core.reset();
    assert_eq!(fresh_core.caches.far[0][1].fast, [0, 0]);
    assert_eq!(fresh_core.caches.far[0][1].local_get(uncached), None);
    assert!(!super::super::bound(&mut fresh_core, uncached, true, true));
    Ok(())
}

#[test]
fn stitch_d29e00d5_depth_zero_short_circuit() -> Res<()> {
    let limits = Limits {
        max_steps: 2_000_000,
        max_depth: 16_384,
        max_nodes: 1 << 21,
    };
    let lib = Library::new(Vec::new());
    let mut tables = Tables::new(limits, limits.max_nodes);
    let zero = tables.push_level(Level::Zero).ok_or(Fail::Nodes)?;
    let one = tables.push_level(Level::Succ(zero)).ok_or(Fail::Nodes)?;
    let prop = push_node(&mut tables, ExportNode::Sort(zero))?;
    let ty0 = push_node(&mut tables, ExportNode::Sort(one))?;
    let outer = 35_u32;
    let depth = 600_u32;
    let bv = push_node(
        &mut tables,
        ExportNode::BVar(outer.saturating_sub(1).saturating_add(depth)),
    )?;
    let mut sub_unused_exp = push_node(&mut tables, ExportNode::Forall(bv, prop))?;
    for _ in 0..depth {
        sub_unused_exp = push_node(&mut tables, ExportNode::Forall(prop, sub_unused_exp))?;
    }
    let _ = push_node(&mut tables, ExportNode::Lam(prop, sub_unused_exp))?;
    let _ = push_node(&mut tables, ExportNode::Lam(ty0, sub_unused_exp))?;
    let sub_unused = TermId(
        tables
            .resolve_export(sub_unused_exp)
            .ok_or(Fail::Invalid)?
            .0,
    );
    let leaf_bv = push_node(&mut tables, ExportNode::BVar(outer.saturating_add(1)))?;
    let mut used_exp = push_node(&mut tables, ExportNode::Forall(leaf_bv, prop))?;
    for k in 0..34_u32 {
        let dom = if k == 0 {
            push_node(&mut tables, ExportNode::BVar(33))?
        } else {
            prop
        };
        used_exp = push_node(&mut tables, ExportNode::Forall(dom, used_exp))?;
    }
    let _ = push_node(&mut tables, ExportNode::Lam(prop, used_exp))?;
    let _ = push_node(&mut tables, ExportNode::Lam(ty0, used_exp))?;
    let used = TermId(tables.resolve_export(used_exp).ok_or(Fail::Invalid)?.0);
    let wrap_unused = push_node(&mut tables, ExportNode::Forall(sub_unused_exp, prop))?;
    let wrap_used = push_node(&mut tables, ExportNode::Forall(used_exp, prop))?;
    let wrap_unused_id = TermId(tables.resolve_export(wrap_unused).ok_or(Fail::Invalid)?.0);
    let wrap_used_id = TermId(tables.resolve_export(wrap_used).ok_or(Fail::Invalid)?.0);
    let core = Core::new(&tables, &lib, limits, Switches::ALL, true, None);
    let mut probe_far = Far::new();
    probe_far.local_insert(sub_unused, false);
    probe_far.local_insert(used, true);
    let reserve = |words: &mut Vec<u64>, n| words.try_reserve_exact(n).ok();
    assert_eq!(
        super::super::uses_local_cached(&core.heap, wrap_unused_id, Some(&probe_far), reserve),
        (false, true)
    );
    assert_eq!(
        super::super::uses_local_cached(&core.heap, wrap_used_id, Some(&probe_far), reserve),
        (true, true)
    );
    assert_eq!(
        super::super::uses_local_cached(&core.heap, wrap_unused_id, None, reserve),
        (false, true)
    );
    assert_eq!(
        super::super::uses_local_cached(&core.heap, wrap_used_id, None, reserve),
        (true, true)
    );
    Ok(())
}

#[test]
fn stitch_d29e00d5_limit_exhaustion_is_not_cached() -> Res<()> {
    let limits = Limits {
        max_steps: 2_000_000,
        max_depth: 65_536,
        max_nodes: 1 << 21,
    };
    let lib = Library::new(Vec::new());
    let mut tables = Tables::new(limits, limits.max_nodes);
    let zero = tables.push_level(Level::Zero).ok_or(Fail::Nodes)?;
    let one = tables.push_level(Level::Succ(zero)).ok_or(Fail::Nodes)?;
    let prop = push_node(&mut tables, ExportNode::Sort(zero))?;
    let ty0 = push_node(&mut tables, ExportNode::Sort(one))?;
    let outer = 35_u32;
    let depth = 33_000_u32;
    let make_branch = |tables: &mut Tables, dom: ExportId| -> Res<(ExportId, TermId)> {
        let bv = push_node(
            tables,
            ExportNode::BVar(outer.saturating_sub(1).saturating_add(depth)),
        )?;
        let mut cur = push_node(tables, ExportNode::Forall(bv, prop))?;
        for _ in 0..depth {
            cur = push_node(tables, ExportNode::Forall(dom, cur))?;
        }
        let _ = push_node(tables, ExportNode::Lam(prop, cur))?;
        let _ = push_node(tables, ExportNode::Lam(ty0, cur))?;
        let id = TermId(tables.resolve_export(cur).ok_or(Fail::Invalid)?.0);
        Ok((cur, id))
    };
    let (left_exp, left) = make_branch(&mut tables, prop)?;
    let (right_exp, right) = make_branch(&mut tables, ty0)?;
    let root_exp = push_node(&mut tables, ExportNode::App(left_exp, right_exp))?;
    let _ = push_node(&mut tables, ExportNode::Lam(prop, root_exp))?;
    let _ = push_node(&mut tables, ExportNode::Lam(ty0, root_exp))?;
    let root = TermId(tables.resolve_export(root_exp).ok_or(Fail::Invalid)?.0);
    let parent_exp = push_node(&mut tables, ExportNode::Forall(root_exp, prop))?;
    let _ = push_node(&mut tables, ExportNode::Lam(prop, parent_exp))?;
    let _ = push_node(&mut tables, ExportNode::Lam(ty0, parent_exp))?;
    let parent = TermId(tables.resolve_export(parent_exp).ok_or(Fail::Invalid)?.0);

    let mut core = Core::new(&tables, &lib, limits, Switches::ALL, true, None);
    let reserve = |words: &mut Vec<u64>, n| words.try_reserve_exact(n).ok();
    assert!(super::super::bound(&mut core, root, true, true));
    assert_eq!(core.caches.far[0][1].local_get(root), None);

    assert!(!super::super::bound(&mut core, left, true, true));
    assert_eq!(core.caches.far[0][1].local_get(left), Some(false));
    assert!(!super::super::bound(&mut core, right, true, true));
    assert_eq!(core.caches.far[0][1].local_get(right), Some(false));

    assert_eq!(
        super::super::uses_local_cached(&core.heap, root, Some(&core.caches.far[0][1]), reserve),
        (false, true)
    );
    assert!(!super::super::bound(&mut core, root, true, true));
    assert_eq!(core.caches.far[0][1].local_get(root), Some(false));

    assert_eq!(
        super::super::uses_local_cached(&core.heap, parent, Some(&core.caches.far[0][1]), reserve),
        (false, true)
    );
    Ok(())
}
