use alloc::format;
use alloc::vec;
use alloc::vec::Vec;

use super::super::super::fail::Res;
use super::super::super::library::Library;
use super::super::super::model::script::{LIMITS, Made, Random};
use super::super::super::state::{Core, Switches};
use super::super::super::tables::Tables;
use super::super::super::term::TermId;
use super::{
    BIG_LIMITS, LimitSetter, TOP, assert_clean, base_tables, build_closed_shared_lam_pi,
    build_let_wrapped_pi_dag, build_open_shared_lam_pi, exact_cliffs, push_node, run_check, snap,
    term_of,
};
use crate::expr::{ExportId, ExportNode};
use crate::limits::Limits;

fn min_limit(
    tables: &Tables,
    library: &Library,
    term: TermId,
    switches: Switches,
    hi: u64,
    set: impl Fn(Limits, u64) -> Limits,
) -> Option<u64> {
    let base = Limits {
        max_steps: 100_000,
        max_depth: 400,
        max_nodes: 1 << 16,
    };
    let ok_at = |val: u64| {
        let mut core = Core::new(tables, library, set(base, val), switches, true, None);
        let before = snap(&core);
        let ok = core.check(term, &TOP, false).is_ok();
        assert_clean(&core, before, "min_limit");
        ok
    };
    if !ok_at(hi) {
        return None;
    }
    let (mut lo, mut high) = (1_u64, hi);
    while lo < high {
        let mid = lo.wrapping_add(high.wrapping_sub(lo).wrapping_shr(1));
        if ok_at(mid) {
            high = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    Some(lo)
}

fn assert_budget_monotone(
    tables: &Tables,
    library: &Library,
    term: TermId,
    label: &str,
) -> Made<()> {
    let limits: [(&str, u64, LimitSetter); 3] = [
        ("steps", 100_000_u64, |l, v| Limits { max_steps: v, ..l }),
        ("depth", 400_u64, |l, v| Limits {
            max_depth: u32::try_from(v).unwrap_or(u32::MAX),
            ..l
        }),
        ("nodes", 1_u64 << 16, |l, v| Limits {
            max_nodes: u32::try_from(v).unwrap_or(u32::MAX),
            ..l
        }),
    ];
    for (axis, hi, set) in limits {
        let base_min = min_limit(tables, library, term, Switches::NONE, hi, set)
            .ok_or_else(|| format!("{label}: NONE baseline rejected on {axis}"))?;
        let head_min = min_limit(tables, library, term, Switches::ALL, hi, set)
            .ok_or_else(|| format!("{label}: ALL failed where NONE succeeded on {axis}"))?;
        assert!(
            head_min <= base_min,
            "{label}: {axis} regression head_min={head_min} > base_min={base_min}"
        );
    }
    Ok(())
}

#[test]
fn astra_open_4x2_cliff_accepts_at_min_nodes_15() -> Made<()> {
    let library = Library::new(Vec::new());
    let (mut tables, prop, ty0, _) = base_tables(LIMITS)?;
    let (lam, pi) = build_open_shared_lam_pi(&mut tables, prop, ty0, 4, 2, ty0, ty0)?;
    let root = push_node(&mut tables, ExportNode::Let(pi, lam, prop))?;
    let term = term_of(&tables, root)?;
    let cliff = Limits {
        max_steps: 100_000,
        max_nodes: 15,
        max_depth: 400,
    };
    let (res_none, steps_none, nodes_none) = run_check(
        &tables,
        &library,
        cliff,
        Switches::NONE,
        term,
        false,
        "astra_none",
    );
    let (res_all, steps_all, nodes_all) = run_check(
        &tables,
        &library,
        cliff,
        Switches::ALL,
        term,
        false,
        "astra_all",
    );
    assert!(res_none.is_ok(), "NONE failed at cliff: {res_none:?}");
    assert!(res_all.is_ok(), "ALL failed at cliff: {res_all:?}");
    assert!(
        nodes_all <= nodes_none,
        "node allocation regression: all={nodes_all} none={nodes_none}"
    );
    assert!(
        steps_all <= steps_none,
        "step regression: all={steps_all} none={steps_none}"
    );
    let set_nodes = |l: Limits, v: u64| Limits {
        max_nodes: u32::try_from(v).unwrap_or(u32::MAX),
        ..l
    };
    assert_eq!(
        min_limit(&tables, &library, term, Switches::NONE, 1 << 16, set_nodes),
        Some(15)
    );
    assert_eq!(
        min_limit(&tables, &library, term, Switches::ALL, 1 << 16, set_nodes),
        Some(15)
    );
    assert!(steps_all <= 37, "expected <= 37 steps, got {steps_all}");
    assert_budget_monotone(&tables, &library, term, "astra_open_4x2")
}

#[test]
fn dependent_codomain_and_sort_level_negative_controls_fresh_checker() -> Made<()> {
    let library = Library::new(Vec::new());

    let (mut t_dep, prop, ty0, _) = base_tables(BIG_LIMITS)?;
    let b0 = push_node(&mut t_dep, ExportNode::BVar(0))?;
    let b1 = push_node(&mut t_dep, ExportNode::BVar(1))?;
    let dep_lam_ok = push_node(&mut t_dep, ExportNode::Lam(b0, b0))?;
    let dep_lam_ok = push_node(&mut t_dep, ExportNode::Lam(prop, dep_lam_ok))?;
    let dep_pi_ok = push_node(&mut t_dep, ExportNode::Forall(b0, b1))?;
    let dep_pi_ok = push_node(&mut t_dep, ExportNode::Forall(prop, dep_pi_ok))?;
    let dep_pi_bad = push_node(&mut t_dep, ExportNode::Forall(b0, prop))?;
    let dep_pi_bad = push_node(&mut t_dep, ExportNode::Forall(prop, dep_pi_bad))?;
    let dep_root_ok = push_node(&mut t_dep, ExportNode::Let(dep_pi_ok, dep_lam_ok, prop))?;
    let dep_root_bad = push_node(&mut t_dep, ExportNode::Let(dep_pi_bad, dep_lam_ok, prop))?;
    assert!(
        run_check(
            &t_dep,
            &library,
            BIG_LIMITS,
            Switches::ALL,
            term_of(&t_dep, dep_root_ok)?,
            false,
            "dep_cod_valid"
        )
        .0
        .is_ok()
    );
    assert!(
        run_check(
            &t_dep,
            &library,
            BIG_LIMITS,
            Switches::ALL,
            term_of(&t_dep, dep_root_bad)?,
            false,
            "dep_cod_invalid"
        )
        .0
        .is_err()
    );

    let (mut t_sort, prop_s, ty0_s, ty1_s) = base_tables(BIG_LIMITS)?;
    let mut s_lam = push_node(&mut t_sort, ExportNode::Lam(prop_s, prop_s))?;
    let mut s_pi_ok = push_node(&mut t_sort, ExportNode::Forall(prop_s, ty0_s))?;
    let mut s_pi_bad = push_node(&mut t_sort, ExportNode::Forall(prop_s, ty1_s))?;
    for _ in 0..8_usize {
        s_lam = push_node(&mut t_sort, ExportNode::Lam(prop_s, s_lam))?;
        s_pi_ok = push_node(&mut t_sort, ExportNode::Forall(prop_s, s_pi_ok))?;
        s_pi_bad = push_node(&mut t_sort, ExportNode::Forall(prop_s, s_pi_bad))?;
    }
    let sort_ok = push_node(&mut t_sort, ExportNode::Let(s_pi_ok, s_lam, prop_s))?;
    let sort_bad = push_node(&mut t_sort, ExportNode::Let(s_pi_bad, s_lam, prop_s))?;
    assert!(
        run_check(
            &t_sort,
            &library,
            BIG_LIMITS,
            Switches::ALL,
            term_of(&t_sort, sort_ok)?,
            false,
            "sort_lvl_valid"
        )
        .0
        .is_ok()
    );
    assert!(
        run_check(
            &t_sort,
            &library,
            BIG_LIMITS,
            Switches::ALL,
            term_of(&t_sort, sort_bad)?,
            false,
            "sort_lvl_invalid"
        )
        .0
        .is_err()
    );
    let _ = ty0;
    Ok(())
}

#[test]
fn budget_monotone_check_against_closed_single_open_and_random_dags() -> Made<()> {
    let library = Library::new(Vec::new());

    let (mut t1, prop, ty0, _) = base_tables(LIMITS)?;
    let r1 = build_closed_shared_lam_pi(&mut t1, prop, ty0, 24, 12, None, false)?;
    assert_budget_monotone(&t1, &library, term_of(&t1, r1)?, "closed_24x12")?;

    let (mut t2, prop, ty0, _) = base_tables(LIMITS)?;
    let r2 = build_let_wrapped_pi_dag(&mut t2, prop, ty0, 24, 8)?;
    assert_budget_monotone(&t2, &library, term_of(&t2, r2)?, "let_wrapped_24x8")?;

    let (mut t3, prop, ty0, _) = base_tables(LIMITS)?;
    let (lam3, pi3) = build_open_shared_lam_pi(&mut t3, prop, ty0, 24, 1, ty0, ty0)?;
    let r3 = push_node(&mut t3, ExportNode::Let(pi3, lam3, prop))?;
    assert_budget_monotone(&t3, &library, term_of(&t3, r3)?, "open_single_24x1")?;

    for seed in 1_u64..=12 {
        let mut rng = Random::new(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
        let (mut tables, prop, ty0, _) = base_tables(LIMITS)?;
        let mut fn_nodes = vec![push_node(&mut tables, ExportNode::Lam(prop, prop))?];
        let mut pis = vec![push_node(&mut tables, ExportNode::Forall(prop, ty0))?];
        for _ in 0..14_usize {
            let idx = rng.below(fn_nodes.len());
            let (&l_body, &p_body) = (fn_nodes.get(idx).ok_or("l")?, pis.get(idx).ok_or("p")?);
            let dom = if rng.below(2) == 0 { prop } else { ty0 };
            let l = push_node(&mut tables, ExportNode::Lam(dom, l_body))?;
            let p = push_node(&mut tables, ExportNode::Forall(dom, p_body))?;
            fn_nodes.push(l);
            pis.push(p);
        }
        let mut root = prop;
        for _ in 0..6_usize {
            let idx = rng.below(fn_nodes.len());
            let (&l, &p) = (fn_nodes.get(idx).ok_or("l")?, pis.get(idx).ok_or("p")?);
            root = push_node(&mut tables, ExportNode::Let(p, l, root))?;
        }
        let label = format!("rand_lam_pi_{seed}");
        assert_budget_monotone(&tables, &library, term_of(&tables, root)?, &label)?;
    }
    Ok(())
}

fn deep_pair(
    tables: &mut Tables,
    prop: ExportId,
    ty: ExportId,
    n: u32,
    words: u32,
) -> Made<(TermId, TermId)> {
    let capture = push_node(tables, ExportNode::BVar(words.saturating_add(26)))?;
    let (mut lam, mut pi) = (prop, ty);
    for i in (0..n).rev() {
        let domain = if i == 25 { capture } else { prop };
        lam = push_node(tables, ExportNode::Lam(domain, lam))?;
        pi = push_node(tables, ExportNode::Forall(prop, pi))?;
    }
    let _ = push_node(tables, ExportNode::Lam(ty, lam))?;
    let wrapper = push_node(tables, ExportNode::Lam(prop, lam))?;
    let goal = push_node(tables, ExportNode::Forall(prop, pi))?;
    Ok((term_of(tables, wrapper)?, term_of(tables, goal)?))
}

#[test]
fn deep_open_tail_budget_cliffs() -> Made<()> {
    let lib = Library::new(Vec::new());
    for (n, main_steps, none_steps) in [
        (1024_u32, 2052, 4_200_450),
        (1025, 1_051_654, 4_208_652),
        (2048, 4_196_356, 16_789_506),
    ] {
        let (mut tables, prop, ty, _) = base_tables(BIG_LIMITS)?;
        let (lam, pi) = deep_pair(&mut tables, prop, ty, n, n)?;
        let prop = term_of(&tables, prop)?;
        let run = |core: &mut Core<'_>| -> Res<()> {
            let value = core.eval(prop, &TOP)?;
            let mut scope = TOP;
            for _ in 0..=n {
                scope = core.heap.deepen(&scope, value)?;
            }
            let goal = core.eval(pi, &scope)?;
            for _ in 0..n {
                core.check_goal(lam, &scope, goal, false)?;
            }
            Ok(())
        };
        let nodes = n.saturating_mul(3).saturating_add(4);
        let steps = u64::from(n).saturating_mul(2).saturating_add(4);
        exact_cliffs(
            &tables,
            &lib,
            run,
            (steps, nodes, 2),
            (none_steps, nodes, 2),
            (main_steps, nodes, 2),
        );
    }
    Ok(())
}

#[test]
fn mixed_far_budget_cliffs() -> Made<()> {
    let lib = Library::new(Vec::new());
    let (mut tables, prop, ty, _) = base_tables(BIG_LIMITS)?;
    let small = deep_pair(&mut tables, prop, ty, 26, 1024)?;
    let large = deep_pair(&mut tables, prop, ty, 26, 2048)?;
    let prop = term_of(&tables, prop)?;
    let run = |core: &mut Core<'_>| -> Res<()> {
        let value = core.eval(prop, &TOP)?;
        let mut outer = TOP;
        for _ in 0..2008 {
            core.heap.extend(&mut outer, value)?;
        }
        for pass in 0..2 {
            for i in 0..256 {
                let start = core.heap.vars_len();
                let local = core.heap.local(i, value)?;
                let mut scope = core.heap.bind(&outer, local)?;
                for _ in 0..40 {
                    core.heap.extend(&mut scope, value)?;
                }
                for (lam, pi) in [large, small] {
                    let goal = core.eval(pi, &scope)?;
                    let before = core.steps;
                    core.check_goal(lam, &scope, goal, false)?;
                    if pass == 1 && lam == small.0 && core.caches.enabled(0) {
                        assert_eq!(core.steps.saturating_sub(before), 1);
                    }
                }
                core.heap.truncate_vars(start);
            }
        }
        Ok(())
    };
    exact_cliffs(
        &tables,
        &lib,
        run,
        (17_669, 261, 2),
        (113_665, 517, 2),
        (20_997, 261, 2),
    );
    Ok(())
}
