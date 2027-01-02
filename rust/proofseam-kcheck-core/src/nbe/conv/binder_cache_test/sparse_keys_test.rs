use alloc::vec::Vec;

use super::super::super::super::fail::{Fail, Res};
use super::super::super::super::library::Library;
use super::super::super::super::state::{Core, Switches};
use super::super::super::super::tables::Tables;
use super::super::super::super::term::{Node, TermId};
use super::super::super::super::value::Val;
use super::super::WARM_WORDS;
use super::{
    BIG, PairSpec, build_live_far_tail, build_none_far_tail, build_sticky_far_tail, close_with,
    measure_conv, wrap_pair,
};
use crate::expr::ExportNode;
use crate::level::Level;

#[derive(Clone, Copy)]
enum Kind {
    None,
    Live,
    Sticky,
}

fn build_kind(core: &mut Core<'_>, kind: Kind, depth: u32, lam: bool) -> Res<(TermId, TermId)> {
    match kind {
        Kind::None => build_none_far_tail(core, depth, lam),
        Kind::Live => build_live_far_tail(core, depth, lam),
        Kind::Sticky => build_sticky_far_tail(core, depth, lam),
    }
}

#[test]
fn deep_open_tails_hit_with_sparse_exact_keys_and_beat_reference() -> Res<()> {
    let tables = Tables::new(BIG, BIG.max_nodes);
    let library = Library::new(Vec::new());
    for lam in [false, true] {
        for kind in [Kind::None, Kind::Live, Kind::Sticky] {
            for depth in [256_u32, 512, 4096] {
                if matches!(kind, Kind::Live) && depth > 512 {
                    continue;
                }
                let mut warm = Core::new(&tables, &library, BIG, Switches::ALL, true, None);
                let mut none = Core::new(&tables, &library, BIG, Switches::NONE, true, None);
                let (prop_w, tail_w) = build_kind(&mut warm, kind, depth, lam)?;
                let (prop_n, tail_n) = build_kind(&mut none, kind, depth, lam)?;
                let zero_w = warm.levels.zero();
                let zero_n = none.levels.zero();
                let dom_w = warm.sort(zero_w)?;
                let dom_n = none.sort(zero_n)?;
                let one_w = warm.levels.succ(zero_w).ok_or(Fail::Nodes)?;
                let one_n = none.levels.succ(zero_n).ok_or(Fail::Nodes)?;
                let cap_w = warm.sort(one_w)?;
                let cap_n = none.sort(one_n)?;
                let filler_w = if matches!(kind, Kind::Live) {
                    dom_w
                } else {
                    Val::NONE
                };
                let filler_n = if matches!(kind, Kind::Live) {
                    dom_n
                } else {
                    Val::NONE
                };
                let mut warm_total = 0_u64;
                let mut none_total = 0_u64;
                for round in 0..4_u32 {
                    let (a_w, b_w) = wrap_pair(
                        &mut warm,
                        PairSpec {
                            root: 0,
                            tail: tail_w,
                            prop: prop_w,
                            tag: round,
                            step0: dom_w,
                            filler: filler_w,
                            left_cap: cap_w,
                            right_cap: cap_w,
                            depth,
                            lam,
                        },
                    )?;
                    let (a_n, b_n) = wrap_pair(
                        &mut none,
                        PairSpec {
                            root: 0,
                            tail: tail_n,
                            prop: prop_n,
                            tag: round,
                            step0: dom_n,
                            filler: filler_n,
                            left_cap: cap_n,
                            right_cap: cap_n,
                            depth,
                            lam,
                        },
                    )?;
                    let (eq_w, steps_w, nodes_w) = measure_conv(&mut warm, a_w, b_w)?;
                    let (eq_n, steps_n, _nodes_n) = measure_conv(&mut none, a_n, b_n)?;
                    assert!(eq_w && eq_n);
                    assert!(steps_w <= steps_n);
                    if round > 0 {
                        assert_eq!((steps_w, nodes_w), (4, 0));
                    }
                    warm_total = warm_total.saturating_add(steps_w);
                    none_total = none_total.saturating_add(steps_n);
                }
                assert!(warm_total < none_total);
                assert!(warm.heap.warm_binders.words.len() <= WARM_WORDS);
            }
        }
    }
    Ok(())
}

#[test]
fn tampered_and_missing_live_binders_past_256_fail_closed() -> Res<()> {
    let tables = Tables::new(BIG, BIG.max_nodes);
    let library = Library::new(Vec::new());
    for lam in [false, true] {
        for depth in [256_u32, 300, 1024, 4096] {
            for switches in [Switches::ALL, Switches::NONE] {
                let mut core = Core::new(&tables, &library, BIG, switches, true, None);
                let (prop, tail) = build_none_far_tail(&mut core, depth, lam)?;
                let zero = core.levels.zero();
                let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
                let dom = core.sort(zero)?;
                let other = core.sort(one)?;
                let base = |tag: u32, left_cap: Val, right_cap: Val| PairSpec {
                    root: 0,
                    tail,
                    prop,
                    tag,
                    step0: dom,
                    filler: Val::NONE,
                    left_cap,
                    right_cap,
                    depth,
                    lam,
                };
                let (a, b) = wrap_pair(&mut core, base(0, dom, dom))?;
                assert!(core.conv(a, b)?);
                let (ta, tb) = wrap_pair(&mut core, base(1, dom, other))?;
                let (eq, steps, _) = measure_conv(&mut core, ta, tb)?;
                assert!(!eq && steps > 0);
                let (ma, mb) = wrap_pair(&mut core, base(2, Val::NONE, Val::NONE))?;
                assert_eq!(core.conv(ma, mb), Err(Fail::Loose.into()));
                let (sa, sb) = wrap_pair(&mut core, base(3, other, other))?;
                let (swap_eq, swap_steps, _) = measure_conv(&mut core, sa, sb)?;
                assert!(swap_eq && swap_steps > 12);
                let (ra, rb) = wrap_pair(&mut core, base(4, other, other))?;
                let (req, rsteps, rnodes) = measure_conv(&mut core, ra, rb)?;
                assert!(req);
                if switches == Switches::ALL {
                    assert_eq!((rsteps, rnodes), (4, 0));
                }
            }
        }
    }
    Ok(())
}

#[test]
fn pending_rollback_evictions_rollover_level_and_root_isolate_deep_far_entries() -> Res<()> {
    let tables = Tables::new(BIG, BIG.max_nodes);
    let library = Library::new(Vec::new());
    let depth = 300_u32;
    let mut core = Core::new(&tables, &library, BIG, Switches::ALL, true, None);
    let (prop, tail) = build_none_far_tail(&mut core, depth, false)?;
    let zero = core.levels.zero();
    let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
    let two = core.levels.succ(one).ok_or(Fail::Nodes)?;
    let dom = core.sort(zero)?;
    let other = core.sort(one)?;
    let third = core.sort(two)?;
    let spec = |tag: u32, left_cap: Val, right_cap: Val| PairSpec {
        root: 0,
        tail,
        prop,
        tag,
        step0: dom,
        filler: Val::NONE,
        left_cap,
        right_cap,
        depth,
        lam: false,
    };
    let (a, b) = wrap_pair(&mut core, spec(0, dom, dom))?;
    assert!(core.conv(a, b)?);
    let snap = core.heap.warm_binders.clone();
    assert_ne!(snap.slots.len(), 0);
    core.caches.begin_pending();
    let (ha, hb) = wrap_pair(&mut core, spec(1, dom, dom))?;
    let (heq, hsteps, hnodes) = measure_conv(&mut core, ha, hb)?;
    assert!(heq && (hsteps, hnodes) == (4, 0));
    let (pa, pb) = wrap_pair(&mut core, spec(2, other, other))?;
    assert!(core.conv(pa, pb)?);
    core.caches.end_pending();
    assert_eq!(core.heap.warm_binders, snap);
    let (ma, mb) = wrap_pair(&mut core, spec(3, other, other))?;
    let (meq, msteps, _) = measure_conv(&mut core, ma, mb)?;
    assert!(meq && msteps > 12);
    core.caches.recall.clear();
    let (oa, ob) = wrap_pair(&mut core, spec(4, other, other))?;
    let (oeq, osteps, onodes) = measure_conv(&mut core, oa, ob)?;
    assert!(oeq && (osteps, onodes) == (4, 0));
    let (da, db) = wrap_pair(&mut core, spec(5, dom, dom))?;
    let (deq, dsteps, _) = measure_conv(&mut core, da, db)?;
    assert!(deq && dsteps > 12);
    let high = core.heap.local(10, dom)?;
    let (la, lb) = wrap_pair(&mut core, spec(6, high, high))?;
    let (leq, lsteps, _) = measure_conv(&mut core, la, lb)?;
    assert!(leq && lsteps > 12);
    core.heap.warm_binders.evictions = core.caches.recall.evictions;
    core.heap
        .warm_binders
        .words
        .resize(WARM_WORDS.saturating_sub(1), 0);
    let (ia, ib) = wrap_pair(&mut core, spec(7, third, dom))?;
    assert!(!core.conv(ia, ib)?);
    assert_eq!(
        core.heap.warm_binders.words.len(),
        WARM_WORDS.saturating_sub(1)
    );
    let (va, vb) = wrap_pair(&mut core, spec(8, third, third))?;
    assert!(core.conv(va, vb)?);
    assert_eq!(core.heap.warm_binders.words.len(), 1188);
    assert_eq!(core.heap.warm_binders.words.first(), Some(&u32::MAX));
    assert_eq!(core.heap.warm_binders.words.get(1), Some(&1));
    assert_eq!(core.heap.warm_binders.last_outer, Some(0));
    core.caches.recall.clear();
    let (ra, rb) = wrap_pair(&mut core, spec(9, third, third))?;
    let (req, rsteps, rnodes) = measure_conv(&mut core, ra, rb)?;
    assert!(req && rnodes == 0 && rsteps <= 12);
    Ok(())
}

#[test]
fn universe_root_mismatch_misses_deep_far_entries() -> Res<()> {
    let mut tables = Tables::new(BIG, BIG.max_nodes);
    let u_name = tables.intern_name("u").ok_or(Fail::Nodes)?;
    let mut library = Library::new(Vec::new());
    let params = library.note_params(&[u_name])?;
    let zero = tables.push_level(Level::Zero).ok_or(Fail::Nodes)?;
    let one = tables.push_level(Level::Succ(zero)).ok_or(Fail::Nodes)?;
    let param = tables.push_level(Level::Param(u_name)).ok_or(Fail::Nodes)?;
    let prop_idx = tables
        .push_export(ExportNode::Sort(zero))
        .ok_or(Fail::Nodes)?;
    let sort_u_idx = tables
        .push_export(ExportNode::Sort(param))
        .ok_or(Fail::Nodes)?;
    let depth = 300_u32;
    let cap_at_dom0 = depth.saturating_add(2);
    let mut tail_idx = tables
        .push_export(ExportNode::BVar(cap_at_dom0.saturating_add(depth)))
        .ok_or(Fail::Nodes)?;
    let mut step = 0_u32;
    while step.saturating_add(1) < depth {
        tail_idx = tables
            .push_export(ExportNode::Forall(sort_u_idx, tail_idx))
            .ok_or(Fail::Nodes)?;
        step = step.saturating_add(1);
    }
    let far_idx = tables
        .push_export(ExportNode::BVar(cap_at_dom0))
        .ok_or(Fail::Nodes)?;
    let tail_idx = tables
        .push_export(ExportNode::Forall(far_idx, tail_idx))
        .ok_or(Fail::Nodes)?;
    let mut core = Core::new(&tables, &library, BIG, Switches::ALL, true, None);
    let prop = tables
        .resolve_export(prop_idx)
        .map(|expr| TermId(expr.0))
        .ok_or(Fail::Nodes)?;
    let tail = tables
        .resolve_export(tail_idx)
        .map(|expr| TermId(expr.0))
        .ok_or(Fail::Nodes)?;
    let dom = core.sort(zero)?;
    let l0 = core.heap.terms.level_list(&[zero])?;
    let l1 = core.heap.terms.level_list(&[one])?;
    let r0 = core.heap.root(params, l0)?;
    let r1 = core.heap.root(params, l1)?;
    let spec = |root: u32, tag: u32| PairSpec {
        root,
        tail,
        prop,
        tag,
        step0: dom,
        filler: Val::NONE,
        left_cap: dom,
        right_cap: dom,
        depth,
        lam: false,
    };
    let (a0, b0) = wrap_pair(&mut core, spec(r0, 0))?;
    assert!(core.conv(a0, b0)?);
    let (a1, b1) = wrap_pair(&mut core, spec(r1, 1))?;
    let (eq1, steps1, _) = measure_conv(&mut core, a1, b1)?;
    assert!(eq1 && steps1 > 12);
    let lt = core.make(Node::pi(prop, tail))?;
    let zero_var = core.make(Node::BVar(0))?;
    let rt = core.make(Node::pi(zero_var, tail))?;
    let m0 = close_with(&mut core, r0, lt, dom, Val::NONE, dom, depth)?;
    let m1 = close_with(&mut core, r1, rt, dom, Val::NONE, dom, depth)?;
    assert!(!core.conv(m0, m1)?);
    let (a0b, b0b) = wrap_pair(&mut core, spec(r0, 2))?;
    let (eq0b, steps0b, nodes0b) = measure_conv(&mut core, a0b, b0b)?;
    assert!(eq0b && (steps0b, nodes0b) == (4, 0));
    Ok(())
}
