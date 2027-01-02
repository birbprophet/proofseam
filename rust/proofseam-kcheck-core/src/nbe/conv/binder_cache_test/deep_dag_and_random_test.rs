use alloc::vec::Vec;

use super::super::super::super::fail::{Code, Fail, Res};
use super::super::super::super::library::Library;
use super::super::super::super::state::{Core, Switches};
use super::super::super::super::tables::Tables;
use super::super::super::super::term::{Node, TermId};
use super::super::super::super::value::{Scope, Val};
use super::super::WARM_WORDS;
use super::{BIG, PairSpec, Rng, distinct_outer_dom, measure_conv, wrap_pair};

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
        dag = core.make(Node::app(dag, dag))?;
    }
    let dom = core.make(Node::Let(dag, prop, prop))?;
    let mut tail = core.make(Node::BVar(outer_capture.saturating_add(binders)))?;
    for _ in 0..binders {
        tail = core.make(Node::pi(dom, tail))?;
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
    let binder = if lam { Node::lam } else { Node::pi };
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
    let binder = if lam { Node::lam } else { Node::pi };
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
