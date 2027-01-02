use alloc::vec::Vec;

use super::super::super::super::fail::{Fail, Res};
use super::super::super::super::library::Library;
use super::super::super::super::state::{Core, Switches};
use super::super::super::super::tables::Tables;
use super::super::super::super::term::{Node, TermId};
use super::super::super::super::value::{Scope, Val};
use super::super::{FvWork, SMALL_CAP, TAG_SPARSE, WARM_WORDS};
use super::{
    BIG, PairSpec, build_none_far_tail, build_three_slot_scope, distinct_outer_dom, measure_conv,
    wrap_pair,
};
use crate::limits::Limits;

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
        tail = core.make(Node::pi(v, tail))?;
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
    let left_term = warm.make(Node::pi(prop_w, tail_w))?;
    let right_dom = distinct_outer_dom(warm, prop_w, 5)?;
    let right_term = warm.make(Node::pi(right_dom, tail_w))?;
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
        exit_tail = core.make(Node::pi(prop, exit_tail))?;
    }
    let exit_far = core.make(Node::pi(b70, exit_tail))?;
    let lhs_term = core.make(Node::pi(prop, exit_far))?;
    let rdom = distinct_outer_dom(core, prop, 4)?;
    let rhs_term = core.make(Node::pi(rdom, exit_far))?;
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
    let rhs_term2 = core.make(Node::pi(rdom2, exit_far))?;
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
    let pi1 = core.make(Node::pi(prop, b32))?;
    let pi2 = core.make(Node::pi(prop, pi1))?;
    let pi2_info = core.heap.terms.get(pi2);
    assert!(!pi2_info.uses_far());
    assert_ne!(pi2_info.mask & 1_u32.wrapping_shl(29), 0);
    let b70 = core.make(Node::BVar(70))?;
    let app = core.make(Node::app(pi2, b70))?;

    let mut work = FvWork::new();
    assert!(work.collect(&core.heap.terms, app, 0));
    assert!(work.active.iter().copied().eq([30, 70]));

    let pi3 = core.make(Node::pi(prop, pi2))?;
    let app3 = core.make(Node::app(pi3, b70))?;
    let mut work3 = FvWork::new();
    assert!(work3.collect(&core.heap.terms, app3, 0));
    assert!(work3.active.iter().copied().eq([29, 70]));

    let b34 = core.make(Node::BVar(34))?;
    let mut pi5 = b34;
    for _ in 0..5_u32 {
        pi5 = core.make(Node::pi(prop, pi5))?;
    }
    let app5 = core.make(Node::app(pi5, b70))?;
    let mut work5 = FvWork::new();
    assert!(work5.collect(&core.heap.terms, app5, 0));
    assert!(work5.active.iter().copied().eq([29, 70]));

    let mut pi33 = b32;
    for _ in 0..33_u32 {
        pi33 = core.make(Node::pi(prop, pi33))?;
    }
    let app33 = core.make(Node::app(pi33, b70))?;
    let mut work33 = FvWork::new();
    assert!(work33.collect(&core.heap.terms, app33, 0));
    assert!(work33.active.iter().copied().eq([70]));

    let mut inner = prop;
    for _ in 0..10_u32 {
        inner = core.make(Node::pi(prop, inner))?;
    }
    let b71 = core.make(Node::BVar(71))?;
    let body = core.make(Node::pi(b71, inner))?;
    let tail = core.make(Node::pi(pi2, body))?;
    let left_term = core.make(Node::pi(prop, tail))?;

    let s0 = build_three_slot_scope(
        &mut core,
        72,
        [(29, Val::NONE), (30, sort0), (70, sort1)],
        sort0,
    )?;
    let rdom0 = distinct_outer_dom(&mut core, prop, 0)?;
    let rterm0 = core.make(Node::pi(rdom0, tail))?;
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
        let rterm = core.make(Node::pi(rdom, tail))?;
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
        let rterm = core.make(Node::pi(rdom, tail))?;
        let a = core.eval(left_term, &s0)?;
        let b = core.eval(rterm, &s_r)?;
        assert!(!core.conv(a, b)?);
    }

    check_far_to_near_exit_seeding(&mut core, prop, pi2, b70, sort0, sort1)
}
