use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail, Res};
use super::super::super::library::Library;
use super::super::super::recall::WarmBinders;
use super::super::super::state::{Core, Switches};
use super::super::super::tables::Tables;
use super::super::super::term::{Node, TermId};
use super::super::super::value::{Scope, Val};
use super::{
    FarRun, FvWork, Recorder, SMALL_CAP, SPARSE_CAP, TAG_SPARSE, WARM_WORDS, finish,
    try_box_far_run, try_box_far_run_with,
};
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

fn build_dense_capture_tail(
    core: &mut Core<'_>,
    captures: u32,
    offset: u32,
) -> Res<(TermId, TermId)> {
    let zero = core.levels.zero();
    let prop = core.make(Node::Sort(zero))?;
    let mut tail = prop;
    for i in (0..captures).rev() {
        let idx = i.saturating_mul(2).saturating_add(offset);
        let v = core.make(Node::BVar(idx))?;
        tail = core.make(Node::Pi(v, tail))?;
    }
    Ok((prop, tail))
}

fn check_dense_fallback_tamper(
    warm: &mut Core<'_>,
    prop_w: TermId,
    tail_w: TermId,
    captures: u32,
    offset: u32,
    depth: u32,
) -> Res<()> {
    assert_ne!(warm.heap.warm_binders.words.first(), Some(&TAG_SPARSE));
    let zero_w = warm.levels.zero();
    let one_w = warm.levels.succ(zero_w).ok_or(Fail::Nodes)?;
    let dom_w = warm.sort(zero_w)?;
    let other_w = warm.sort(one_w)?;
    let left_term = warm.make(Node::Pi(prop_w, tail_w))?;
    let right_dom = distinct_outer_dom(warm, prop_w, 5)?;
    let right_term = warm.make(Node::Pi(right_dom, tail_w))?;
    let mut lscope = Scope::empty();
    let mut rscope = Scope::empty();
    let target = captures.saturating_sub(1).saturating_add(offset);
    let total = depth.saturating_add(2);
    for pos in 0..total {
        let bvar_in_tail = total.saturating_sub(pos);
        let rv = if bvar_in_tail == target {
            other_w
        } else {
            dom_w
        };
        warm.heap.extend(&mut lscope, dom_w)?;
        warm.heap.extend(&mut rscope, rv)?;
    }
    let la = warm.eval(left_term, &lscope)?;
    let rb = warm.eval(right_term, &rscope)?;
    assert!(!warm.conv(la, rb)?);
    let mut mscope = Scope::empty();
    for pos in 0..total {
        let bvar_in_tail = total.saturating_sub(pos);
        let mv = if bvar_in_tail == target {
            Val::NONE
        } else {
            dom_w
        };
        warm.heap.extend(&mut mscope, mv)?;
    }
    let ma = warm.eval(left_term, &mscope)?;
    let mb = warm.eval(right_term, &mscope)?;
    assert_eq!(warm.conv(ma, mb), Err(Fail::Loose.into()));
    Ok(())
}

#[test]
fn dense_fallback_preserves_legacy_range_256_budgets_and_soundness() -> Res<()> {
    let tables = Tables::new(BIG, BIG.max_nodes);
    let library = Library::new(Vec::new());
    let depth = 300_u32;
    let cases = [
        (128_u32, 1_u32, 152_u64),
        (129, 1, 153),
        (144, 1, 168),
        (255, 1, 279),
        (256, 0, 280),
    ];
    for (captures, offset, main_steps) in cases {
        let mut warm = Core::new(&tables, &library, BIG, Switches::ALL, true, None);
        let mut none = Core::new(&tables, &library, BIG, Switches::NONE, true, None);
        let (prop_w, tail_w) = build_dense_capture_tail(&mut warm, captures, offset)?;
        let (prop_n, tail_n) = build_dense_capture_tail(&mut none, captures, offset)?;
        let zero_w = warm.levels.zero();
        let zero_n = none.levels.zero();
        let dom_w = warm.sort(zero_w)?;
        let dom_n = none.sort(zero_n)?;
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
                    filler: dom_w,
                    left_cap: dom_w,
                    right_cap: dom_w,
                    depth,
                    lam: false,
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
                    filler: dom_n,
                    left_cap: dom_n,
                    right_cap: dom_n,
                    depth,
                    lam: false,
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
        assert!(warm_total <= main_steps);
        assert!(warm_total < none_total);
        assert!(warm.heap.warm_binders.words.len() <= WARM_WORDS);
        if usize::try_from(captures).unwrap_or(usize::MAX) > SMALL_CAP {
            check_dense_fallback_tamper(&mut warm, prop_w, tail_w, captures, offset, depth)?;
        }
    }
    Ok(())
}

fn build_three_slot_scope(
    core: &mut Core<'_>,
    outer_len: u32,
    slots: [(u32, Val); 3],
    step0: Val,
) -> Res<Scope> {
    let mut scope = Scope::empty();
    for pos in 0..outer_len {
        let idx_in_tail = outer_len.saturating_sub(pos);
        let val = slots
            .iter()
            .find_map(|&(slot_idx, slot_val)| (idx_in_tail == slot_idx).then_some(slot_val))
            .unwrap_or_else(|| {
                if pos.saturating_add(1) == outer_len {
                    step0
                } else {
                    Val::NONE
                }
            });
        core.heap.extend(&mut scope, val)?;
    }
    Ok(scope)
}

fn check_far_to_near_exit_seeding(
    core: &mut Core<'_>,
    prop: TermId,
    pi2: TermId,
    b70: TermId,
    sort0: Val,
    sort1: Val,
) -> Res<()> {
    let zero = core.levels.zero();
    let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
    let ty = core.make(Node::Sort(one))?;
    let b0_var = core.make(Node::BVar(0))?;
    let leaf_let = core.make(Node::Let(ty, pi2, b0_var))?;
    let mut exit_tail = leaf_let;
    for _ in 0..10_u32 {
        exit_tail = core.make(Node::Pi(prop, exit_tail))?;
    }
    let exit_far = core.make(Node::Pi(b70, exit_tail))?;
    let lhs_term = core.make(Node::Pi(prop, exit_far))?;
    let rdom = distinct_outer_dom(core, prop, 4)?;
    let rhs_term = core.make(Node::Pi(rdom, exit_far))?;
    core.heap.warm_binders.words.clear();
    core.heap.warm_binders.slots.clear();
    core.heap.warm_binders.last_outer = None;
    let scope =
        build_three_slot_scope(core, 72, [(18, Val::NONE), (19, sort0), (70, sort1)], sort0)?;
    let a0 = core.eval(lhs_term, &scope)?;
    let b0 = core.eval(rhs_term, &scope)?;
    assert!(core.conv(a0, b0)?);
    assert_eq!(
        core.heap.warm_binders.words.get(..6),
        Some([TAG_SPARSE, 2, 19, sort0.0, 70, sort1.0].as_slice())
    );
    let rdom2 = distinct_outer_dom(core, prop, 5)?;
    let rhs_term2 = core.make(Node::Pi(rdom2, exit_far))?;
    let a1 = core.eval(lhs_term, &scope)?;
    let b1 = core.eval(rhs_term2, &scope)?;
    let (eq, steps, nodes) = measure_conv(core, a1, b1)?;
    assert!(eq && (steps, nodes) == (4, 0));
    Ok(())
}

#[test]
fn far_to_near_shift_collects_exact_sparse_indices_without_phantom_bits() -> Res<()> {
    let tables = Tables::new(BIG, BIG.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, BIG, Switches::ALL, true, None);
    let zero = core.levels.zero();
    let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
    let two = core.levels.succ(one).ok_or(Fail::Nodes)?;
    let prop = core.make(Node::Sort(zero))?;
    let sort0 = core.sort(zero)?;
    let sort1 = core.sort(one)?;
    let sort2 = core.sort(two)?;

    let b32 = core.make(Node::BVar(32))?;
    let pi1 = core.make(Node::Pi(prop, b32))?;
    let pi2 = core.make(Node::Pi(prop, pi1))?;
    let pi2_info = core.heap.terms.get(pi2);
    assert!(!pi2_info.uses_far());
    assert_ne!(pi2_info.mask & 1_u32.wrapping_shl(29), 0);
    let b70 = core.make(Node::BVar(70))?;
    let app = core.make(Node::App(pi2, b70))?;

    let mut work = FvWork::new();
    assert!(work.collect(&core.heap.terms, app, 0));
    assert!(work.active.iter().copied().eq([30, 70]));

    let pi3 = core.make(Node::Pi(prop, pi2))?;
    let app3 = core.make(Node::App(pi3, b70))?;
    let mut work3 = FvWork::new();
    assert!(work3.collect(&core.heap.terms, app3, 0));
    assert!(work3.active.iter().copied().eq([29, 70]));

    let b34 = core.make(Node::BVar(34))?;
    let mut pi5 = b34;
    for _ in 0..5_u32 {
        pi5 = core.make(Node::Pi(prop, pi5))?;
    }
    let app5 = core.make(Node::App(pi5, b70))?;
    let mut work5 = FvWork::new();
    assert!(work5.collect(&core.heap.terms, app5, 0));
    assert!(work5.active.iter().copied().eq([29, 70]));

    let mut pi33 = b32;
    for _ in 0..33_u32 {
        pi33 = core.make(Node::Pi(prop, pi33))?;
    }
    let app33 = core.make(Node::App(pi33, b70))?;
    let mut work33 = FvWork::new();
    assert!(work33.collect(&core.heap.terms, app33, 0));
    assert!(work33.active.iter().copied().eq([70]));

    let mut inner = prop;
    for _ in 0..10_u32 {
        inner = core.make(Node::Pi(prop, inner))?;
    }
    let b71 = core.make(Node::BVar(71))?;
    let body = core.make(Node::Pi(b71, inner))?;
    let tail = core.make(Node::Pi(pi2, body))?;
    let left_term = core.make(Node::Pi(prop, tail))?;

    let s0 = build_three_slot_scope(
        &mut core,
        72,
        [(29, Val::NONE), (30, sort0), (70, sort1)],
        sort0,
    )?;
    let rdom0 = distinct_outer_dom(&mut core, prop, 0)?;
    let rterm0 = core.make(Node::Pi(rdom0, tail))?;
    let a0 = core.eval(left_term, &s0)?;
    let b0 = core.eval(rterm0, &s0)?;
    assert!(core.conv(a0, b0)?);
    assert_eq!(
        core.heap.warm_binders.words.get(..6),
        Some([TAG_SPARSE, 2, 30, sort0.0, 70, sort1.0].as_slice())
    );

    for (tag, v29) in [(1_u32, Val::NONE), (2, sort2)] {
        let scope =
            build_three_slot_scope(&mut core, 72, [(29, v29), (30, sort0), (70, sort1)], sort0)?;
        let rdom = distinct_outer_dom(&mut core, prop, tag)?;
        let rterm = core.make(Node::Pi(rdom, tail))?;
        let a = core.eval(left_term, &scope)?;
        let b = core.eval(rterm, &scope)?;
        let (eq, steps, nodes) = measure_conv(&mut core, a, b)?;
        assert!(eq && (steps, nodes) == (4, 0));
    }

    for (tag, r30, r70) in [(3_u32, sort1, sort1), (4, sort0, sort0)] {
        let s_r = build_three_slot_scope(
            &mut core,
            72,
            [(29, Val::NONE), (30, r30), (70, r70)],
            sort0,
        )?;
        let rdom = distinct_outer_dom(&mut core, prop, tag)?;
        let rterm = core.make(Node::Pi(rdom, tail))?;
        let a = core.eval(left_term, &s0)?;
        let b = core.eval(rterm, &s_r)?;
        assert!(!core.conv(a, b)?);
    }

    check_far_to_near_exit_seeding(&mut core, prop, pi2, b70, sort0, sort1)
}

#[test]
fn over_sparse_cap_far_run_skips_safely_without_rollover_or_corruption() -> Res<()> {
    let tables = Tables::new(BIG, BIG.max_nodes);
    let library = Library::new(Vec::new());
    let sparse_plus = u32::try_from(SPARSE_CAP.saturating_add(16)).map_err(|_| Fail::Nodes)?;
    let dense_plus = u32::try_from(SPARSE_CAP.saturating_add(1)).map_err(|_| Fail::Nodes)?;
    for (count, base_offset) in [(sparse_plus, 200_u32), (dense_plus, 16_u32)] {
        let mut core = Core::new(&tables, &library, BIG, Switches::ALL, true, None);
        let mut none = Core::new(&tables, &library, BIG, Switches::NONE, true, None);
        let build = |c: &mut Core<'_>| -> Res<(Val, Val)> {
            let zero = c.levels.zero();
            let prop = c.make(Node::Sort(zero))?;
            let mut leaf = prop;
            for idx in 0..count {
                let v = c.make(Node::BVar(idx.saturating_add(base_offset)))?;
                leaf = c.make(Node::App(leaf, v))?;
            }
            let mut tail = leaf;
            for _ in 0..16_u32 {
                tail = c.make(Node::Pi(prop, tail))?;
            }
            let mut scope = Scope::empty();
            let env_len = count.saturating_add(base_offset).saturating_add(64);
            for _ in 0..env_len {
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
    }
    Ok(())
}

fn build_dense_capture_pair(
    core: &mut Core<'_>,
    captures: u32,
    offset: u32,
    replace_at: u32,
) -> Res<(TermId, TermId, TermId)> {
    let zero = core.levels.zero();
    let prop = core.make(Node::Sort(zero))?;
    let mut suffix = prop;
    for i in (replace_at.saturating_add(1)..captures).rev() {
        let idx = i.saturating_mul(2).saturating_add(offset);
        let v = core.make(Node::BVar(idx))?;
        suffix = core.make(Node::Pi(v, suffix))?;
    }
    let orig_dom = core.make(Node::BVar(
        replace_at.saturating_mul(2).saturating_add(offset),
    ))?;
    let mut orig = core.make(Node::Pi(orig_dom, suffix))?;
    let mut changed = core.make(Node::Pi(prop, suffix))?;
    for i in (0..replace_at).rev() {
        let idx = i.saturating_mul(2).saturating_add(offset);
        let v = core.make(Node::BVar(idx))?;
        orig = core.make(Node::Pi(v, orig))?;
        changed = core.make(Node::Pi(v, changed))?;
    }
    Ok((prop, orig, changed))
}

#[test]
fn wide_capture_boundaries_match_uncached_and_keep_shared_suffixes() -> Res<()> {
    let tables = Tables::new(BIG, BIG.max_nodes);
    let library = Library::new(Vec::new());
    for count in [128_u32, 129, 144, 256, 512, 1024, 2047, 2048] {
        for switches in [Switches::ALL, Switches::NONE] {
            let mut core = Core::new(&tables, &library, BIG, switches, true, None);
            let (prop, tail, changed) = build_dense_capture_pair(&mut core, count, 301, 0)?;
            let zero = core.levels.zero();
            let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
            let dom = core.sort(zero)?;
            let other = core.sort(one)?;
            let spec = |tag, tail, right_cap| PairSpec {
                root: 0,
                tail,
                prop,
                tag,
                step0: dom,
                filler: dom,
                left_cap: dom,
                right_cap,
                depth: count.saturating_add(298),
                lam: false,
            };
            let (a, b) = wrap_pair(&mut core, spec(0, tail, dom))?;
            assert!(core.conv(a, b)?);
            let admitted = switches == Switches::ALL && count <= 2047;
            let warm = &core.heap.warm_binders;
            let protected = warm.last_outer;
            let words = &warm.words;
            assert!(words.len() <= super::WARM_RUN.saturating_mul(2));
            if admitted {
                let start = if count > 128 {
                    let &[term, _, _, at, len] = warm.split_wide().1.ok_or(Fail::Invalid)?;
                    assert_eq!(term, tail.0);
                    assert_eq!(len, count.saturating_mul(2).saturating_add(2));
                    assert_ne!(protected, Some(at));
                    usize::try_from(at).map_err(|_| Fail::Nodes)?
                } else {
                    0
                };
                let words = words.get(start..).ok_or(Fail::Invalid)?;
                assert_eq!(words.get(..2), Some([TAG_SPARSE, count].as_slice()));
                let end = usize::try_from(count.saturating_mul(2).saturating_add(2))
                    .map_err(|_| Fail::Nodes)?;
                let pairs = words.get(2..end).ok_or(Fail::Invalid)?;
                assert!(
                    pairs
                        .as_chunks::<2>()
                        .0
                        .iter()
                        .zip(301_u32..)
                        .all(|(&pair, idx)| pair == [idx, dom.0])
                );
            }
            let (a, b) = wrap_pair(&mut core, spec(1, tail, dom))?;
            let (eq, steps, nodes) = measure_conv(&mut core, a, b)?;
            assert!(eq);
            assert_eq!((steps, nodes) == (4, 0), admitted);
            if admitted {
                assert_eq!(core.heap.warm_binders.last_outer, protected);
            }
            let (a, b) = wrap_pair(&mut core, spec(2, changed, dom))?;
            let (eq, steps, _) = measure_conv(&mut core, a, b)?;
            assert!(eq);
            if count == 129 && switches == Switches::ALL {
                assert!(steps <= 8);
            }
            let saved = core.heap.warm_binders.clone();
            core.caches.begin_pending();
            let (a, b) = wrap_pair(&mut core, spec(3, tail, other))?;
            assert!(!core.conv(a, b)?);
            core.caches.end_pending();
            assert_eq!(core.heap.warm_binders, saved);
            let (a, b) = wrap_pair(&mut core, spec(4, tail, Val::NONE))?;
            assert_eq!(core.conv(a, b), Err(Fail::Loose.into()));
            core.reset();
            assert_eq!(core.heap.warm_binders, WarmBinders::default());
        }
    }
    Ok(())
}

fn cleared_suffix_run(
    core: &mut Core<'_>,
    count: u32,
    switches: Switches,
    fill: (usize, usize),
) -> Res<()> {
    let (prop, original, changed) = build_dense_capture_pair(core, count, 301, 0)?;
    let dom = core.sort(core.levels.zero())?;
    if fill != (0, 0) {
        let warm = &mut core.heap.warm_binders;
        warm.evictions = core.caches.recall.evictions;
        warm.words.resize(fill.0, 0);
        warm.slots.resize(fill.1, [0; 5]);
    }
    for (tag, tail) in [(0, original), (1, changed)] {
        let (a, b) = wrap_pair(
            core,
            PairSpec {
                root: 0,
                tail,
                prop,
                tag,
                step0: dom,
                filler: dom,
                left_cap: dom,
                right_cap: dom,
                depth: count.saturating_add(298),
                lam: false,
            },
        )?;
        assert!(core.conv(a, b)?);
        if tag == 0 {
            let warm = &core.heap.warm_binders;
            if switches == Switches::ALL {
                let start = usize::try_from(warm.last_outer.ok_or(Fail::Invalid)?)
                    .map_err(|_| Fail::Nodes)?;
                assert_eq!(
                    warm.words.get(start..start.saturating_add(2)),
                    Some([TAG_SPARSE, 128].as_slice())
                );
                assert_eq!(warm.split_wide().1.is_some(), fill == (0, 0));
                assert_eq!(warm.evictions, core.caches.recall.evictions);
            } else {
                assert_eq!(warm, &WarmBinders::default());
            }
            core.caches.recall.clear();
        }
    }
    Ok(())
}

#[test]
fn cleared_wide_prefix_preserves_shared_suffix_at_exact_limits() -> Res<()> {
    let tables = Tables::new(BIG, BIG.max_nodes);
    let library = Library::new(Vec::new());
    for (count, all, none, nodes) in [(129_u32, 142_u64, 279_u64, 430_u32), (144, 172, 309, 445)] {
        for (switches, steps) in [(Switches::ALL, all), (Switches::NONE, none)] {
            let run = |limits: Limits, fill| {
                let mut core = Core::new(&tables, &library, limits, switches, true, None);
                cleared_suffix_run(&mut core, count, switches, fill)
            };
            let exact = Limits {
                max_steps: steps,
                max_nodes: nodes,
                max_depth: 2,
            };
            let empty = (0, 0);
            run(exact, empty)?;
            if switches == Switches::ALL {
                run(exact, (WARM_WORDS.saturating_sub(super::WARM_RUN), 0))?;
                run(exact, (0, super::WARM_SLOTS))?;
            }
            let mut low = exact;
            low.max_steps = steps.saturating_sub(1);
            assert_eq!(run(low, empty), Err(Fail::Steps.into()));
            low = exact;
            low.max_nodes = nodes.saturating_sub(1);
            assert_eq!(run(low, empty), Err(Fail::Nodes.into()));
            low = exact;
            low.max_depth = 1;
            assert_eq!(run(low, empty), Err(Fail::Depth.into()));
        }
    }
    Ok(())
}

#[test]
fn shifted_wide_domains_match_shadowing_model_and_visit_limit() -> Res<()> {
    let tables = Tables::new(BIG, BIG.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, BIG, Switches::ALL, true, None);
    let prop = core.make(Node::Sort(core.levels.zero()))?;
    for count in [128_u32, 129, 2047, 2048] {
        let mut body = core.make(Node::BVar(0))?;
        for idx in (1..=count).rev() {
            let var = core.make(Node::BVar(idx))?;
            body = core.make(Node::App(body, var))?;
        }
        let root = core.make(Node::Lam(prop, body))?;
        let mut work = FvWork::new();
        assert_eq!(work.collect(&core.heap.terms, root, 31), count <= 2047);
        if count > 2047 {
            assert!(work.dom_spans.is_empty());
            continue;
        }
        let visits = work.visits;
        assert!(work.collect(&core.heap.terms, root, 31));
        assert_eq!(work.visits, visits);
        assert!(
            work.active
                .iter()
                .copied()
                .eq(31..31_u32.saturating_add(count))
        );
        work.active.remove_bound(31);
        assert!(
            work.active
                .iter()
                .copied()
                .eq(32..31_u32.saturating_add(count))
        );
        let mut limited = FvWork::new();
        limited.visits = super::FV_VISIT_CAP.saturating_sub(visits).saturating_add(1);
        assert!(!limited.collect(&core.heap.terms, root, 31));
        assert_eq!(limited.visits, super::FV_VISIT_CAP);
        assert!(limited.dom_spans.is_empty());
        assert_eq!(limited.active.len(), 0);
    }
    Ok(())
}

fn check_sparse_chosen_when_strictly_shorter(tables: &Tables, library: &Library) -> Res<()> {
    let mut small_count = Core::new(tables, library, BIG, Switches::ALL, true, None);
    let zero = small_count.levels.zero();
    let prop = small_count.make(Node::Sort(zero))?;
    let dom = small_count.sort(zero)?;
    let mut tail = prop;
    for _ in 0..15_u32 {
        tail = small_count.make(Node::Pi(prop, tail))?;
    }
    let far = small_count.make(Node::BVar(200))?;
    let tail = small_count.make(Node::Pi(far, tail))?;
    let (a0, b0) = wrap_pair(
        &mut small_count,
        PairSpec {
            root: 0,
            tail,
            prop,
            tag: 0,
            step0: dom,
            filler: dom,
            left_cap: dom,
            right_cap: dom,
            depth: 220,
            lam: false,
        },
    )?;
    assert!(small_count.conv(a0, b0)?);
    assert_eq!(
        small_count.heap.warm_binders.words.first(),
        Some(&TAG_SPARSE)
    );
    let (a1, b1) = wrap_pair(
        &mut small_count,
        PairSpec {
            root: 0,
            tail,
            prop,
            tag: 1,
            step0: dom,
            filler: dom,
            left_cap: dom,
            right_cap: dom,
            depth: 220,
            lam: false,
        },
    )?;
    let (eq1, steps1, nodes1) = measure_conv(&mut small_count, a1, b1)?;
    assert!(eq1 && (steps1, nodes1) == (4, 0));

    let mut none_in_range = Core::new(tables, library, BIG, Switches::ALL, true, None);
    let zero_n = none_in_range.levels.zero();
    let prop_n = none_in_range.make(Node::Sort(zero_n))?;
    let dom_n = none_in_range.sort(zero_n)?;
    let mut gap_tail = prop_n;
    for _ in 0..6_u32 {
        gap_tail = none_in_range.make(Node::Pi(prop_n, gap_tail))?;
    }
    for i in (0..10_u32).rev() {
        let v = none_in_range.make(Node::BVar(32_u32.saturating_add(i.saturating_mul(2))))?;
        gap_tail = none_in_range.make(Node::Pi(v, gap_tail))?;
    }
    let mut scope = Scope::empty();
    for pos in 0..43_u32 {
        let idx_in_tail = 43_u32.saturating_sub(pos);
        let val = if idx_in_tail == 31 { Val::NONE } else { dom_n };
        none_in_range.heap.extend(&mut scope, val)?;
    }
    let left_t = none_in_range.make(Node::Pi(prop_n, gap_tail))?;
    let rdom0 = distinct_outer_dom(&mut none_in_range, prop_n, 0)?;
    let right_t0 = none_in_range.make(Node::Pi(rdom0, gap_tail))?;
    let ga0 = none_in_range.eval(left_t, &scope)?;
    let gb0 = none_in_range.eval(right_t0, &scope)?;
    assert!(none_in_range.conv(ga0, gb0)?);
    assert_eq!(
        none_in_range.heap.warm_binders.words.first(),
        Some(&TAG_SPARSE)
    );
    let rdom1 = distinct_outer_dom(&mut none_in_range, prop_n, 1)?;
    let right_t1 = none_in_range.make(Node::Pi(rdom1, gap_tail))?;
    let ga1 = none_in_range.eval(left_t, &scope)?;
    let gb1 = none_in_range.eval(right_t1, &scope)?;
    let (geq1, gsteps1, gnodes1) = measure_conv(&mut none_in_range, ga1, gb1)?;
    assert!(geq1 && (gsteps1, gnodes1) == (4, 0));
    Ok(())
}

#[test]
fn changed_prefix_shared_suffix_prefers_shorter_dense_and_preserves_budget() -> Res<()> {
    let tables = Tables::new(BIG, BIG.max_nodes);
    let library = Library::new(Vec::new());
    let depth = 300_u32;
    let cases = [
        (128_u32, 1_u32, 19_u32, 172_u64),
        (129, 1, 19, 173),
        (144, 1, 24, 193),
    ];
    for (captures, offset, replace_at, main_steps) in cases {
        let mut warm = Core::new(&tables, &library, BIG, Switches::ALL, true, None);
        let mut none = Core::new(&tables, &library, BIG, Switches::NONE, true, None);
        let (prop_w, orig_w, changed_w) =
            build_dense_capture_pair(&mut warm, captures, offset, replace_at)?;
        let (prop_n, orig_n, changed_n) =
            build_dense_capture_pair(&mut none, captures, offset, replace_at)?;
        let zero_w = warm.levels.zero();
        let zero_n = none.levels.zero();
        let dom_w = warm.sort(zero_w)?;
        let dom_n = none.sort(zero_n)?;
        let (a0_w, b0_w) = wrap_pair(
            &mut warm,
            PairSpec {
                root: 0,
                tail: orig_w,
                prop: prop_w,
                tag: 0,
                step0: dom_w,
                filler: dom_w,
                left_cap: dom_w,
                right_cap: dom_w,
                depth,
                lam: false,
            },
        )?;
        let (a0_n, b0_n) = wrap_pair(
            &mut none,
            PairSpec {
                root: 0,
                tail: orig_n,
                prop: prop_n,
                tag: 0,
                step0: dom_n,
                filler: dom_n,
                left_cap: dom_n,
                right_cap: dom_n,
                depth,
                lam: false,
            },
        )?;
        let (eq0_w, steps0_w, _) = measure_conv(&mut warm, a0_w, b0_w)?;
        let (eq0_n, steps0_n, _) = measure_conv(&mut none, a0_n, b0_n)?;
        assert!(eq0_w && eq0_n);
        assert_ne!(warm.heap.warm_binders.words.first(), Some(&TAG_SPARSE));

        let (a1_w, b1_w) = wrap_pair(
            &mut warm,
            PairSpec {
                root: 0,
                tail: changed_w,
                prop: prop_w,
                tag: 1,
                step0: dom_w,
                filler: dom_w,
                left_cap: dom_w,
                right_cap: dom_w,
                depth,
                lam: false,
            },
        )?;
        let (a1_n, b1_n) = wrap_pair(
            &mut none,
            PairSpec {
                root: 0,
                tail: changed_n,
                prop: prop_n,
                tag: 1,
                step0: dom_n,
                filler: dom_n,
                left_cap: dom_n,
                right_cap: dom_n,
                depth,
                lam: false,
            },
        )?;
        let (eq1_w, steps1_w, _) = measure_conv(&mut warm, a1_w, b1_w)?;
        let (eq1_n, steps1_n, _) = measure_conv(&mut none, a1_n, b1_n)?;
        assert!(eq1_w && eq1_n);
        assert!(steps1_w < steps0_w);
        let warm_total = steps0_w.saturating_add(steps1_w);
        let none_total = steps0_n.saturating_add(steps1_n);
        assert!(warm_total <= main_steps);
        assert!(warm_total <= none_total);
        assert!(warm.heap.warm_binders.words.len() <= WARM_WORDS);
    }
    check_sparse_chosen_when_strictly_shorter(&tables, &library)
}

fn build_shared_dag_domain_tail(
    core: &mut Core<'_>,
    binders: u32,
    dag_levels: u32,
    outer_capture: u32,
) -> Res<(TermId, TermId)> {
    let zero = core.levels.zero();
    let prop = core.make(Node::Sort(zero))?;
    let mut dag = core.make(Node::BVar(0))?;
    for _ in 0..dag_levels {
        dag = core.make(Node::App(dag, dag))?;
    }
    let dom = core.make(Node::Let(dag, prop, prop))?;
    let mut tail = core.make(Node::BVar(outer_capture.saturating_add(binders)))?;
    for _ in 0..binders {
        tail = core.make(Node::Pi(dom, tail))?;
    }
    Ok((prop, tail))
}

#[test]
fn shared_deep_dag_domains_memoize_exact_fv_across_thousand_binders() -> Res<()> {
    let tables = Tables::new(BIG, BIG.max_nodes);
    let library = Library::new(Vec::new());
    let binders = 1_000_u32;
    let dag_levels = 140_u32;
    let outer_capture = 300_u32;
    let depth = outer_capture.saturating_sub(2);
    let mut warm = Core::new(&tables, &library, BIG, Switches::ALL, true, None);
    let mut none = Core::new(&tables, &library, BIG, Switches::NONE, true, None);
    let (prop_w, tail_w) =
        build_shared_dag_domain_tail(&mut warm, binders, dag_levels, outer_capture)?;
    let (prop_n, tail_n) =
        build_shared_dag_domain_tail(&mut none, binders, dag_levels, outer_capture)?;
    let zero_w = warm.levels.zero();
    let zero_n = none.levels.zero();
    let one_w = warm.levels.succ(zero_w).ok_or(Fail::Nodes)?;
    let one_n = none.levels.succ(zero_n).ok_or(Fail::Nodes)?;
    let dom_w = warm.sort(zero_w)?;
    let dom_n = none.sort(zero_n)?;
    let cap_w = warm.sort(one_w)?;
    let cap_n = none.sort(one_n)?;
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
                filler: Val::NONE,
                left_cap: cap_w,
                right_cap: cap_w,
                depth,
                lam: false,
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
                filler: Val::NONE,
                left_cap: cap_n,
                right_cap: cap_n,
                depth,
                lam: false,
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
    assert!(warm_total <= 3_020);
    assert!(warm_total < none_total);
    let (ta, tb) = wrap_pair(
        &mut warm,
        PairSpec {
            root: 0,
            tail: tail_w,
            prop: prop_w,
            tag: 4,
            step0: dom_w,
            filler: Val::NONE,
            left_cap: cap_w,
            right_cap: dom_w,
            depth,
            lam: false,
        },
    )?;
    assert!(!warm.conv(ta, tb)?);
    Ok(())
}

struct RandomDagCase {
    triples: [(Val, Val); 3],
    missing: (Val, Val),
}

fn build_random_tail(
    c: &mut Core<'_>,
    r: &mut Rng,
    prop: TermId,
    lam: bool,
    env_len: u32,
) -> Res<(TermId, Vec<bool>, usize)> {
    let zero = c.levels.zero();
    let one = c.levels.succ(zero).ok_or(Fail::Nodes)?;
    let binder = if lam { Node::Lam } else { Node::Pi };
    let env_len_usize = usize::try_from(env_len).unwrap_or(0);
    let mut captured = alloc::vec![false; env_len_usize];
    let known_pos_u32 = r.below(32.min(env_len));
    let known_pos = usize::try_from(known_pos_u32).unwrap_or(0);
    let known_j = r.below(24);
    let bvar_of = |pos: u32, j: u32| -> u32 {
        env_len
            .saturating_sub(pos)
            .saturating_add(1)
            .saturating_add(j)
    };
    let mut mark_captured = |pos_u32: u32| {
        if let Some(slot) = usize::try_from(pos_u32)
            .ok()
            .and_then(|idx| captured.get_mut(idx))
        {
            *slot = true;
        }
    };
    let mut tail = match r.below(3) {
        0 => prop,
        1 => {
            let pos = r.below(env_len);
            mark_captured(pos);
            c.make(Node::BVar(bvar_of(pos, 24)))?
        }
        _ => c.make(Node::BVar(r.below(24)))?,
    };
    for j in (0..24_u32).rev() {
        let dom = if j == known_j {
            mark_captured(known_pos_u32);
            c.make(Node::BVar(bvar_of(known_pos_u32, j)))?
        } else {
            match r.below(4) {
                0 => prop,
                1 => {
                    let pos = r.below(env_len);
                    mark_captured(pos);
                    c.make(Node::BVar(bvar_of(pos, j)))?
                }
                2 => {
                    let ty = c.make(Node::Sort(one))?;
                    let body = c.make(Node::BVar(0))?;
                    c.make(Node::Let(ty, prop, body))?
                }
                _ => c.make(Node::BVar(r.below(j.saturating_add(1))))?,
            }
        };
        tail = c.make(binder(dom, tail))?;
    }
    Ok((tail, captured, known_pos))
}

fn build_random_open_dag_case(c: &mut Core<'_>, seed: u64) -> Res<RandomDagCase> {
    let mut r = Rng(seed);
    let zero = c.levels.zero();
    let one = c.levels.succ(zero).ok_or(Fail::Nodes)?;
    let prop = c.make(Node::Sort(zero))?;
    let depth = 64_u32.saturating_add(r.below(320));
    let lam = r.below(2) == 0;
    let binder = if lam { Node::Lam } else { Node::Pi };
    let env_len = depth.saturating_add(40);
    let (tail, captured, known_pos) = build_random_tail(c, &mut r, prop, lam, env_len)?;
    let dom_val = c.sort(zero)?;
    let sort_one = c.sort(one)?;
    let mut vals = Vec::with_capacity(captured.len());
    for &is_cap in &captured {
        let v = if !is_cap && r.below(3) == 0 {
            Val::NONE
        } else if r.below(2) == 0 {
            dom_val
        } else {
            sort_one
        };
        vals.push(v);
    }
    let mut base_scope = Scope::empty();
    let mut diff_scope = Scope::empty();
    let mut missing_scope = Scope::empty();
    for (pos, &v) in vals.iter().enumerate() {
        let flipped = if pos == known_pos {
            if v == dom_val { sort_one } else { dom_val }
        } else {
            v
        };
        let missing = if pos == known_pos { Val::NONE } else { v };
        c.heap.extend(&mut base_scope, v)?;
        c.heap.extend(&mut diff_scope, flipped)?;
        c.heap.extend(&mut missing_scope, missing)?;
    }
    c.heap.extend(&mut base_scope, dom_val)?;
    c.heap.extend(&mut diff_scope, dom_val)?;
    c.heap.extend(&mut missing_scope, dom_val)?;
    let left = c.make(binder(prop, tail))?;
    let b0 = c.make(Node::BVar(0))?;
    let right_cold = c.make(binder(b0, tail))?;
    let a0 = c.eval(left, &base_scope)?;
    let b0_val = c.eval(right_cold, &base_scope)?;

    let rdom_hit = distinct_outer_dom(c, prop, 1)?;
    let right_hit = c.make(binder(rdom_hit, tail))?;
    let a1 = c.eval(left, &base_scope)?;
    let b1 = c.eval(right_hit, &base_scope)?;

    let rdom_diff = distinct_outer_dom(c, prop, 2)?;
    let right_diff = c.make(binder(rdom_diff, tail))?;
    let a2 = c.eval(left, &base_scope)?;
    let b2 = c.eval(right_diff, &diff_scope)?;

    let rdom_miss = distinct_outer_dom(c, prop, 3)?;
    let right_miss = c.make(binder(rdom_miss, tail))?;
    let miss_lhs = c.eval(left, &missing_scope)?;
    let miss_rhs = c.eval(right_miss, &missing_scope)?;
    Ok(RandomDagCase {
        triples: [(a0, b0_val), (a1, b1), (a2, b2)],
        missing: (miss_lhs, miss_rhs),
    })
}

#[test]
fn randomized_deep_open_dags_match_uncached_reference() -> Res<()> {
    let tables = Tables::new(BIG, BIG.max_nodes);
    let library = Library::new(Vec::new());
    let mut rng = Rng(0x0051_C7C0_DE55_EE01);
    let mut warmed_cases = 0_u32;
    let mut warm_hits = 0_u32;
    let mut mismatch_rejections = 0_u32;
    let mut seeds = Vec::with_capacity(24);
    for case in 0..24_u32 {
        let mut warm = Core::new(&tables, &library, BIG, Switches::ALL, true, None);
        let mut none = Core::new(&tables, &library, BIG, Switches::NONE, true, None);
        let seed = rng.next();
        seeds.push(seed);
        let case_w = build_random_open_dag_case(&mut warm, seed)?;
        let case_n = build_random_open_dag_case(&mut none, seed)?;
        let mut steps_cold = 0_u64;
        for (round, (&(a_w, b_w), &(a_n, b_n))) in
            case_w.triples.iter().zip(case_n.triples.iter()).enumerate()
        {
            let (ew, steps_w, _) = measure_conv(&mut warm, a_w, b_w)?;
            let (en, steps_n, _) = measure_conv(&mut none, a_n, b_n)?;
            assert_eq!(ew, en, "case {case} round {round}");
            match round {
                0 => {
                    assert!(ew, "case {case} cold");
                    steps_cold = steps_w;
                    warmed_cases = warmed_cases.saturating_add(1);
                }
                1 => {
                    assert!(ew, "case {case} warm");
                    assert!(steps_w < steps_cold, "case {case} warm vs cold");
                    assert!(steps_w < steps_n, "case {case} warm vs none");
                    warm_hits = warm_hits.saturating_add(1);
                }
                _ => {
                    assert!(!ew, "case {case} mismatch");
                    mismatch_rejections = mismatch_rejections.saturating_add(1);
                }
            }
        }
        assert!(warm.heap.warm_binders.words.len() <= WARM_WORDS);
    }
    assert_eq!(warmed_cases, 24);
    assert_eq!(warm_hits, 24);
    assert_eq!(mismatch_rejections, 24);

    for (case, &seed) in seeds.iter().enumerate() {
        let mut warm = Core::new(&tables, &library, BIG, Switches::ALL, true, None);
        let mut none = Core::new(&tables, &library, BIG, Switches::NONE, true, None);
        let case_w = build_random_open_dag_case(&mut warm, seed)?;
        let case_n = build_random_open_dag_case(&mut none, seed)?;
        let [(a0_w, b0_w), ..] = case_w.triples;
        assert!(warm.conv(a0_w, b0_w)?, "missing-loop warm case {case}");
        assert_eq!(
            warm.conv(case_w.missing.0, case_w.missing.1),
            Err(Code::from(Fail::Loose)),
            "missing-loop all case {case}"
        );
        assert_eq!(
            none.conv(case_n.missing.0, case_n.missing.1),
            Err(Code::from(Fail::Loose)),
            "missing-loop none case {case}"
        );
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

fn make_far_run(step: usize, scope: Scope, frame: Scope) -> FarRun {
    FarRun {
        start_step: step,
        base_scope: scope,
        base_frame: frame,
        doms: Vec::new(),
        locals: Vec::new(),
    }
}

fn check_far_conv_matches_uncached(
    tables: &Tables,
    library: &Library,
    mismatch: bool,
) -> Res<bool> {
    let mut cached = Core::new(tables, library, BIG, Switches::ALL, true, None);
    let mut reference = Core::new(tables, library, BIG, Switches::NONE, true, None);
    let (prop_c, tail_c) = build_none_far_tail(&mut cached, 512, false)?;
    let (prop_r, tail_r) = build_none_far_tail(&mut reference, 512, false)?;
    let zero_c = cached.levels.zero();
    let one_c = cached.levels.succ(zero_c).ok_or(Fail::Nodes)?;
    let zero_r = reference.levels.zero();
    let one_r = reference.levels.succ(zero_r).ok_or(Fail::Nodes)?;
    let dom_c = cached.sort(zero_c)?;
    let dom_r = reference.sort(zero_r)?;
    let right_c = if mismatch { cached.sort(one_c)? } else { dom_c };
    let right_r = if mismatch {
        reference.sort(one_r)?
    } else {
        dom_r
    };
    let (lhs_c, rhs_c) = wrap_pair(
        &mut cached,
        PairSpec {
            root: 0,
            tail: tail_c,
            prop: prop_c,
            tag: u32::from(mismatch),
            step0: dom_c,
            filler: Val::NONE,
            left_cap: dom_c,
            right_cap: right_c,
            depth: 512,
            lam: false,
        },
    )?;
    let (lhs_r, rhs_r) = wrap_pair(
        &mut reference,
        PairSpec {
            root: 0,
            tail: tail_r,
            prop: prop_r,
            tag: u32::from(mismatch),
            step0: dom_r,
            filler: Val::NONE,
            left_cap: dom_r,
            right_cap: right_r,
            depth: 512,
            lam: false,
        },
    )?;
    let got = cached.conv(lhs_c, rhs_c)?;
    let expected = reference.conv(lhs_r, rhs_r)?;
    assert_eq!(got, expected);
    Ok(got)
}

#[test]
fn far_run_reservation_failure_abandons_cleanly_without_corrupting_state() -> Res<()> {
    assert_eq!(
        core::mem::size_of::<Recorder>(),
        core::mem::size_of::<usize>().saturating_mul(5)
    );
    let tables = Tables::new(BIG, BIG.max_nodes);
    let library = Library::new(Vec::new());
    let mut core = Core::new(&tables, &library, BIG, Switches::ALL, true, None);
    let (prop, far_tail) = build_none_far_tail(&mut core, 512, false)?;
    let mut near_open = core.make(Node::BVar(10))?;
    for _ in 0..10_u32 {
        near_open = core.make(Node::Pi(prop, near_open))?;
    }
    let zero = core.levels.zero();
    let dom = core.sort(zero)?;
    let mut scope = Scope::empty();
    core.heap.extend(&mut scope, dom)?;
    let mut recorder_empty = Recorder::new();
    let mut calls = 0_usize;
    assert!(try_box_far_run_with(make_far_run(1, scope, scope), |_| None).is_none());
    assert!(try_box_far_run_with(make_far_run(1, scope, scope), |_| Some(())).is_none());
    assert!(try_box_far_run(make_far_run(1, scope, scope)).is_some());
    recorder_empty.stage_with(
        &core.heap.terms,
        far_tail,
        (&scope, &scope),
        (1, 1),
        |run| {
            calls = calls.saturating_add(1);
            try_box_far_run_with(run, |_| None)
        },
    );
    assert_eq!(calls, 1);
    assert!(recorder_empty.far_run.is_none());
    assert!(recorder_empty.far_aborted);
    assert!(recorder_empty.staged.is_empty());
    recorder_empty.track_step(prop, dom);
    recorder_empty.stage_with(
        &core.heap.terms,
        far_tail,
        (&scope, &scope),
        (1, 2),
        |run| {
            calls = calls.saturating_add(1);
            try_box_far_run(run)
        },
    );
    assert_eq!(calls, 1);
    assert!(recorder_empty.staged.is_empty());
    finish(&mut core.heap, &recorder_empty, prop, None, 0, 0);
    assert_eq!(core.heap.warm_binders, WarmBinders::default());

    let mut recorder_mixed = Recorder::new();
    recorder_mixed.stage(&core.heap.terms, near_open, &scope, &scope, 1, 1);
    assert_eq!(recorder_mixed.staged.len(), 1);
    recorder_mixed.stage_with(
        &core.heap.terms,
        far_tail,
        (&scope, &scope),
        (1, 2),
        |run| try_box_far_run_with(run, |_| Some(())),
    );
    assert_eq!(recorder_mixed.staged.len(), 1);
    assert!(recorder_mixed.far_run.is_none());
    assert!(recorder_mixed.far_aborted);
    recorder_mixed.track_step(prop, dom);
    finish(&mut core.heap, &recorder_mixed, prop, None, 0, 0);
    assert_eq!(core.heap.warm_binders.words.len(), 1);

    let mut recorder_ok = Recorder::new();
    recorder_ok.stage_with(
        &core.heap.terms,
        far_tail,
        (&scope, &scope),
        (1, 1),
        try_box_far_run,
    );
    assert_eq!(recorder_ok.staged.len(), 1);
    assert!(recorder_ok.far_run.is_some());
    assert!(!recorder_ok.far_aborted);
    recorder_ok.track_step(prop, dom);
    assert_eq!(
        recorder_ok.far_run.as_deref().map(|[fr]| fr.doms.len()),
        Some(1)
    );

    assert!(check_far_conv_matches_uncached(&tables, &library, false)?);
    assert!(!check_far_conv_matches_uncached(&tables, &library, true)?);
    Ok(())
}
