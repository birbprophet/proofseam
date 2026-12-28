use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail, Res};
use super::super::super::library::Library;
use super::super::super::recall::WarmBinders;
use super::super::super::state::{Core, Switches};
use super::super::super::tables::Tables;
use super::super::super::term::{Node, TermId};
use super::super::super::value::{Scope, Val};
use super::{SPARSE_CAP, WARM_WORDS};
use crate::expr::ExportNode;
use crate::level::Level;
use crate::limits::Limits;

const BIG: Limits = Limits {
    max_depth: 1 << 15,
    max_steps: 1 << 24,
    max_nodes: 1 << 20,
};

struct Rng(u64);

impl Rng {
    const fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }

    fn below(&mut self, bound: u32) -> u32 {
        let lim = u64::from(bound.max(1));
        u32::try_from(self.next().checked_rem(lim).unwrap_or(0)).unwrap_or(0)
    }
}

fn build_none_far_tail(core: &mut Core<'_>, depth: u32, lam: bool) -> Res<(TermId, TermId)> {
    let zero = core.levels.zero();
    let prop = core.make(Node::Sort(zero))?;
    let binder = if lam { Node::Lam } else { Node::Pi };
    let cap_at_dom0 = depth.saturating_add(2);
    let cap_at_leaf = cap_at_dom0.saturating_add(depth);
    let mut tail = core.make(Node::BVar(cap_at_leaf))?;
    let mut step = 0_u32;
    while step.saturating_add(1) < depth {
        tail = core.make(binder(prop, tail))?;
        step = step.saturating_add(1);
    }
    let far = core.make(Node::BVar(cap_at_dom0))?;
    let tail = core.make(binder(far, tail))?;
    Ok((prop, tail))
}

fn build_live_far_tail(core: &mut Core<'_>, depth: u32, lam: bool) -> Res<(TermId, TermId)> {
    let zero = core.levels.zero();
    let prop = core.make(Node::Sort(zero))?;
    let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
    let ty = core.make(Node::Sort(one))?;
    let binder = if lam { Node::Lam } else { Node::Pi };
    let b1 = core.make(Node::BVar(1))?;
    let inner_k = core.make(Node::Lam(ty, b1))?;
    let k = core.make(Node::Lam(prop, inner_k))?;
    let prev = core.make(Node::BVar(0))?;
    let cap_at_dom0 = depth.saturating_add(2);
    let mut tail = core.make(Node::BVar(cap_at_dom0.saturating_add(depth)))?;
    let mut step = depth.saturating_sub(1);
    while step > 0 {
        let far = core.make(Node::BVar(cap_at_dom0.saturating_add(step)))?;
        let app = core.make(Node::App(k, far))?;
        let dom = core.make(Node::App(app, prev))?;
        tail = core.make(binder(dom, tail))?;
        step = step.saturating_sub(1);
    }
    let first = core.make(Node::BVar(cap_at_dom0))?;
    let tail = core.make(binder(first, tail))?;
    Ok((prop, tail))
}

fn build_sticky_far_tail(core: &mut Core<'_>, depth: u32, lam: bool) -> Res<(TermId, TermId)> {
    let zero = core.levels.zero();
    let prop = core.make(Node::Sort(zero))?;
    let binder = if lam { Node::Lam } else { Node::Pi };
    let mut tail = prop;
    let mut step = 0_u32;
    while step.saturating_add(1) < depth {
        tail = core.make(binder(prop, tail))?;
        step = step.saturating_add(1);
    }
    let far = core.make(Node::BVar(depth.saturating_add(2)))?;
    let tail = core.make(binder(far, tail))?;
    Ok((prop, tail))
}

fn close_with(
    core: &mut Core<'_>,
    root: u32,
    term: TermId,
    step0: Val,
    filler: Val,
    captured: Val,
    depth: u32,
) -> Res<Val> {
    let mut scope = core.heap.scope(root)?;
    core.heap.extend(&mut scope, captured)?;
    for _ in 0..depth {
        core.heap.extend(&mut scope, filler)?;
    }
    core.heap.extend(&mut scope, step0)?;
    core.eval(term, &scope)
}

fn distinct_outer_dom(core: &mut Core<'_>, prop: TermId, tag: u32) -> Res<TermId> {
    if tag == 0 {
        return core.make(Node::BVar(0));
    }
    let zero = core.levels.zero();
    let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
    let ty = core.make(Node::Sort(one))?;
    let mut cur = prop;
    for _ in 0..tag {
        cur = core.make(Node::Let(ty, prop, cur))?;
    }
    Ok(cur)
}

#[derive(Clone, Copy)]
struct PairSpec {
    root: u32,
    tail: TermId,
    prop: TermId,
    tag: u32,
    step0: Val,
    filler: Val,
    left_cap: Val,
    right_cap: Val,
    depth: u32,
    lam: bool,
}

fn wrap_pair(core: &mut Core<'_>, spec: PairSpec) -> Res<(Val, Val)> {
    let binder = if spec.lam { Node::Lam } else { Node::Pi };
    let left_term = core.make(binder(spec.prop, spec.tail))?;
    let right_dom = distinct_outer_dom(core, spec.prop, spec.tag)?;
    let right_term = core.make(binder(right_dom, spec.tail))?;
    let a = close_with(
        core,
        spec.root,
        left_term,
        spec.step0,
        spec.filler,
        spec.left_cap,
        spec.depth,
    )?;
    let b = close_with(
        core,
        spec.root,
        right_term,
        spec.step0,
        spec.filler,
        spec.right_cap,
        spec.depth,
    )?;
    Ok((a, b))
}

fn measure_conv(core: &mut Core<'_>, a: Val, b: Val) -> Res<(bool, u64, usize)> {
    let vars = core.heap.vars_len();
    let size = core.heap.size();
    let steps = core.steps;
    let eq = core.conv(a, b)?;
    assert_eq!(core.heap.vars_len(), vars);
    Ok((
        eq,
        core.steps.saturating_sub(steps),
        core.heap.size().saturating_sub(size),
    ))
}

fn least_limit(high: u64, mut passes: impl FnMut(u64) -> bool) -> u64 {
    let (mut low, mut high) = (0_u64, high);
    assert!(passes(high));
    while low < high {
        let mid = low.midpoint(high);
        if passes(mid) {
            high = mid;
        } else {
            low = mid.saturating_add(1);
        }
    }
    for probe in high.saturating_sub(3)..=high.saturating_add(3) {
        assert_eq!(passes(probe), probe >= high);
    }
    assert!(passes(high.saturating_mul(2)));
    high
}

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
    let lt = core.make(Node::Pi(prop, tail))?;
    let zero_var = core.make(Node::BVar(0))?;
    let rt = core.make(Node::Pi(zero_var, tail))?;
    let m0 = close_with(&mut core, r0, lt, dom, Val::NONE, dom, depth)?;
    let m1 = close_with(&mut core, r1, rt, dom, Val::NONE, dom, depth)?;
    assert!(!core.conv(m0, m1)?);
    let (a0b, b0b) = wrap_pair(&mut core, spec(r0, 2))?;
    let (eq0b, steps0b, nodes0b) = measure_conv(&mut core, a0b, b0b)?;
    assert!(eq0b && (steps0b, nodes0b) == (4, 0));
    Ok(())
}

#[test]
fn deep_open_tail_budget_cliffs_are_monotone_against_none_reference() {
    let tables = Tables::new(BIG, BIG.max_nodes);
    let library = Library::new(Vec::new());
    for lam in [false, true] {
        for depth in [256_u32, 320] {
            let run = |switches: Switches, limits: Limits| -> Res<bool> {
                let mut core = Core::new(&tables, &library, limits, switches, true, None);
                let (prop, tail) = build_none_far_tail(&mut core, depth, lam)?;
                let zero = core.levels.zero();
                let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
                let dom = core.sort(zero)?;
                let cap = core.sort(one)?;
                for round in 0..3_u32 {
                    let (a, b) = wrap_pair(
                        &mut core,
                        PairSpec {
                            root: 0,
                            tail,
                            prop,
                            tag: round,
                            step0: dom,
                            filler: Val::NONE,
                            left_cap: cap,
                            right_cap: cap,
                            depth,
                            lam,
                        },
                    )?;
                    if !core.conv(a, b)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            };
            let steps_all = least_limit(1 << 20, |max_steps| {
                run(Switches::ALL, Limits { max_steps, ..BIG }) == Ok(true)
            });
            let steps_none = least_limit(1 << 20, |max_steps| {
                run(Switches::NONE, Limits { max_steps, ..BIG }) == Ok(true)
            });
            let nodes_all = least_limit(1 << 20, |max_nodes| {
                let Ok(max_nodes) = u32::try_from(max_nodes) else {
                    return false;
                };
                run(Switches::ALL, Limits { max_nodes, ..BIG }) == Ok(true)
            });
            let nodes_none = least_limit(1 << 20, |max_nodes| {
                let Ok(max_nodes) = u32::try_from(max_nodes) else {
                    return false;
                };
                run(Switches::NONE, Limits { max_nodes, ..BIG }) == Ok(true)
            });
            let depth_all = least_limit(1 << 10, |max_depth| {
                let Ok(max_depth) = u32::try_from(max_depth) else {
                    return false;
                };
                run(Switches::ALL, Limits { max_depth, ..BIG }) == Ok(true)
            });
            let depth_none = least_limit(1 << 10, |max_depth| {
                let Ok(max_depth) = u32::try_from(max_depth) else {
                    return false;
                };
                run(Switches::NONE, Limits { max_depth, ..BIG }) == Ok(true)
            });
            assert!(steps_all < steps_none);
            assert!(nodes_all <= nodes_none);
            assert!(depth_all <= depth_none);
        }
    }
}

#[test]
fn over_sparse_cap_far_run_skips_safely_without_rollover_or_corruption() -> Res<()> {
    let tables = Tables::new(BIG, BIG.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, BIG, Switches::ALL, true, None);
    let mut none = Core::new(&tables, &library, BIG, Switches::NONE, true, None);
    let count = u32::try_from(SPARSE_CAP.saturating_add(16)).unwrap_or(200);
    let build = |c: &mut Core<'_>| -> Res<(Val, Val)> {
        let zero = c.levels.zero();
        let prop = c.make(Node::Sort(zero))?;
        let mut leaf = prop;
        for idx in 0..count {
            let v = c.make(Node::BVar(idx.saturating_add(40)))?;
            leaf = c.make(Node::App(leaf, v))?;
        }
        let mut tail = leaf;
        for _ in 0..16_u32 {
            tail = c.make(Node::Pi(prop, tail))?;
        }
        let mut scope = Scope::empty();
        for _ in 0..count.saturating_add(64) {
            let dom = c.sort(zero)?;
            c.heap.extend(&mut scope, dom)?;
        }
        let left = c.make(Node::Pi(prop, tail))?;
        let b0 = c.make(Node::BVar(0))?;
        let right = c.make(Node::Pi(b0, tail))?;
        Ok((c.eval(left, &scope)?, c.eval(right, &scope)?))
    };
    let (a_w, b_w) = build(&mut core)?;
    let (a_n, b_n) = build(&mut none)?;
    core.heap.warm_binders.evictions = core.caches.recall.evictions;
    core.heap
        .warm_binders
        .words
        .resize(WARM_WORDS.saturating_sub(1), 0);
    assert_eq!(core.conv(a_w, b_w)?, none.conv(a_n, b_n)?);
    assert_eq!(
        core.heap.warm_binders.words.len(),
        WARM_WORDS.saturating_sub(1)
    );
    Ok(())
}

#[test]
fn randomized_deep_open_dags_match_uncached_reference() -> Res<()> {
    let tables = Tables::new(BIG, BIG.max_nodes);
    let library = Library::new(Vec::new());
    let mut rng = Rng(0x0051_C7C0_DE55_EE01);
    for case in 0..24_u32 {
        let mut warm = Core::new(&tables, &library, BIG, Switches::ALL, true, None);
        let mut none = Core::new(&tables, &library, BIG, Switches::NONE, true, None);
        let build = |c: &mut Core<'_>, seed: u64| -> Res<(Val, Val)> {
            let mut r = Rng(seed);
            let zero = c.levels.zero();
            let one = c.levels.succ(zero).ok_or(Fail::Nodes)?;
            let prop = c.make(Node::Sort(zero))?;
            let depth = 64_u32.saturating_add(r.below(192));
            let lam = r.below(2) == 0;
            let binder = if lam { Node::Lam } else { Node::Pi };
            let mut pool = Vec::new();
            pool.push(prop);
            for _ in 0..8 {
                let idx = r.below(depth.saturating_add(16));
                pool.push(c.make(Node::BVar(idx))?);
            }
            let mut tail = pool
                .get(usize::try_from(r.below(u32::try_from(pool.len()).unwrap_or(1))).unwrap_or(0))
                .copied()
                .unwrap_or(prop);
            for _ in 0..24 {
                let pick = r.below(4);
                let dom = match pick {
                    0 => prop,
                    1 => {
                        let idx = r.below(depth.saturating_add(4));
                        c.make(Node::BVar(idx))?
                    }
                    2 => {
                        let ty = c.make(Node::Sort(one))?;
                        let body = c.make(Node::BVar(0))?;
                        c.make(Node::Let(ty, prop, body))?
                    }
                    _ => {
                        let idx = depth.saturating_add(1);
                        c.make(Node::BVar(idx))?
                    }
                };
                tail = c.make(binder(dom, tail))?;
            }
            let dom_val = c.sort(zero)?;
            let mut scope = Scope::empty();
            for i in 0..depth.saturating_add(40) {
                let v = if r.below(3) == 0 && i < depth {
                    Val::NONE
                } else if r.below(2) == 0 {
                    c.sort(zero)?
                } else {
                    c.sort(one)?
                };
                c.heap.extend(&mut scope, v)?;
            }
            let left = c.make(binder(prop, tail))?;
            let right_dom = if r.below(2) == 0 {
                let slot = c.make(Node::BVar(0))?;
                c.heap.extend(&mut scope, dom_val)?;
                slot
            } else {
                let sort_one = c.sort(one)?;
                c.heap.extend(&mut scope, sort_one)?;
                c.make(Node::BVar(0))?
            };
            let right = c.make(binder(right_dom, tail))?;
            let a = c.eval(left, &scope)?;
            let b = c.eval(right, &scope)?;
            Ok((a, b))
        };
        let seed = rng.next();
        let (a_w, b_w) = build(&mut warm, seed)?;
        let (a_n, b_n) = build(&mut none, seed)?;
        let rw = warm.conv(a_w, b_w);
        let rn = none.conv(a_n, b_n);
        assert_eq!(rw.is_ok(), rn.is_ok(), "case {case}");
        if let (Ok(ew), Ok(en)) = (rw, rn) {
            assert_eq!(ew, en, "case {case}");
        } else {
            assert_eq!(rw, Err(Code::from(Fail::Loose)).or(rn), "case {case}");
        }
        assert!(warm.heap.warm_binders.words.len() <= WARM_WORDS);
    }
    Ok(())
}

#[test]
fn reset_clears_warm_binders_and_matches_fresh_core() -> Res<()> {
    let tables = Tables::new(BIG, BIG.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, BIG, Switches::ALL, true, None);
    let (prop, tail) = build_none_far_tail(&mut core, 512, false)?;
    let zero = core.levels.zero();
    let dom = core.sort(zero)?;
    let (a, b) = wrap_pair(
        &mut core,
        PairSpec {
            root: 0,
            tail,
            prop,
            tag: 0,
            step0: dom,
            filler: Val::NONE,
            left_cap: dom,
            right_cap: dom,
            depth: 512,
            lam: false,
        },
    )?;
    assert!(core.conv(a, b)?);
    assert_ne!(core.heap.warm_binders.slots.len(), 0);
    core.reset();
    assert_eq!(core.heap.warm_binders, WarmBinders::default());
    let (prop2, tail2) = build_none_far_tail(&mut core, 512, false)?;
    let dom2 = core.sort(zero)?;
    let (a2, b2) = wrap_pair(
        &mut core,
        PairSpec {
            root: 0,
            tail: tail2,
            prop: prop2,
            tag: 0,
            step0: dom2,
            filler: Val::NONE,
            left_cap: dom2,
            right_cap: dom2,
            depth: 512,
            lam: false,
        },
    )?;
    let (_, steps_after, _) = measure_conv(&mut core, a2, b2)?;
    let mut fresh = Core::new(&tables, &library, BIG, Switches::ALL, true, None);
    let (prop_f, tail_f) = build_none_far_tail(&mut fresh, 512, false)?;
    let dom_f = fresh.sort(zero)?;
    let (af, bf) = wrap_pair(
        &mut fresh,
        PairSpec {
            root: 0,
            tail: tail_f,
            prop: prop_f,
            tag: 0,
            step0: dom_f,
            filler: Val::NONE,
            left_cap: dom_f,
            right_cap: dom_f,
            depth: 512,
            lam: false,
        },
    )?;
    let (_, steps_fresh, _) = measure_conv(&mut fresh, af, bf)?;
    assert_eq!(steps_after, steps_fresh);
    Ok(())
}
