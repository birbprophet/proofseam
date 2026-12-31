use alloc::format;
use alloc::vec::Vec;

use super::super::super::library::Library;
use super::super::super::model::script::Made;
use super::super::super::state::{Core, Switches};
use super::super::super::tables::Tables;
use super::super::inner_memo::FITS_INNER_LIMIT;
use super::{
    BIG_LIMITS, TOP, assert_clean, assert_linear_steps, base_tables, build_closed_shared_lam_pi,
    build_let_wrapped_pi_dag, build_open_shared_lam_pi, push_node, run_check, run_check_goal, snap,
    term_of,
};
use crate::expr::{ExportId, ExportNode};
use crate::level::Level;

#[test]
fn shared_closed_lam_pi_dag_matches_none_and_scales_linearly() -> Made<()> {
    let library = Library::new(Vec::new());
    let (mut t_small, prop, ty0, _) = base_tables(BIG_LIMITS)?;
    let root_small = build_closed_shared_lam_pi(&mut t_small, prop, ty0, 64, 64, None, false)?;
    let term_small = term_of(&t_small, root_small)?;
    let (res_all, steps_all, _) = run_check(
        &t_small,
        &library,
        BIG_LIMITS,
        Switches::ALL,
        term_small,
        false,
        "closed_small_all",
    );
    let (res_none, steps_none, _) = run_check(
        &t_small,
        &library,
        BIG_LIMITS,
        Switches::NONE,
        term_small,
        false,
        "closed_small_none",
    );
    assert!(res_all.is_ok(), "ALL failed: {res_all:?}");
    assert!(res_none.is_ok(), "NONE failed: {res_none:?}");
    assert!(
        steps_all.saturating_mul(5) < steps_none,
        "expected speedup on closed 64x64: all={steps_all} none={steps_none}"
    );

    let mut steps = Vec::new();
    for &n in &[500_usize, 1_000, 2_000] {
        let (mut tables, prop, ty0, _) = base_tables(BIG_LIMITS)?;
        let root = build_closed_shared_lam_pi(&mut tables, prop, ty0, n, n, None, false)?;
        let term = term_of(&tables, root)?;
        let label = format!("closed_{n}");
        let (res, used, nodes) = run_check(
            &tables,
            &library,
            BIG_LIMITS,
            Switches::ALL,
            term,
            false,
            &label,
        );
        assert!(res.is_ok(), "{label}: {res:?}");
        assert!(
            nodes < n.saturating_mul(6),
            "{label}: unexpected heap growth nodes={nodes}"
        );
        steps.push(used);
    }
    assert_linear_steps(&steps, 235, 100, "closed_lam_pi")
}

#[test]
fn shared_open_lam_pi_dag_matches_none_and_scales_linearly() -> Made<()> {
    let library = Library::new(Vec::new());
    let (mut t_small, prop, ty0, _) = base_tables(BIG_LIMITS)?;
    let (lam_s, pi_s) = build_open_shared_lam_pi(&mut t_small, prop, ty0, 24, 48, ty0, ty0)?;
    let lam_id = term_of(&t_small, lam_s)?;
    let pi_id = term_of(&t_small, pi_s)?;
    let (res_all, steps_all, nodes_all) = run_check_goal(
        &t_small,
        &library,
        BIG_LIMITS,
        Switches::ALL,
        lam_id,
        pi_id,
        "open_small_all",
    )?;
    let (res_none, steps_none, nodes_none) = run_check_goal(
        &t_small,
        &library,
        BIG_LIMITS,
        Switches::NONE,
        lam_id,
        pi_id,
        "open_small_none",
    )?;
    assert!(res_all.is_ok(), "open ALL failed: {res_all:?}");
    assert!(res_none.is_ok(), "open NONE failed: {res_none:?}");
    assert!(
        nodes_all <= nodes_none,
        "open node regression: all={nodes_all} none={nodes_none}"
    );
    assert!(
        steps_all.saturating_mul(2) < steps_none,
        "expected speedup on open 24x48: all={steps_all} none={steps_none}"
    );

    let (mut t_far, prop_f, ty0_f, _) = base_tables(BIG_LIMITS)?;
    let (lam_f, pi_f) = build_open_shared_lam_pi(&mut t_far, prop_f, ty0_f, 48, 4, ty0_f, ty0_f)?;
    let (res_far_all, _, nodes_far_all) = run_check_goal(
        &t_far,
        &library,
        BIG_LIMITS,
        Switches::ALL,
        term_of(&t_far, lam_f)?,
        term_of(&t_far, pi_f)?,
        "open_far_all",
    )?;
    let (res_far_none, _, nodes_far_none) = run_check_goal(
        &t_far,
        &library,
        BIG_LIMITS,
        Switches::NONE,
        term_of(&t_far, lam_f)?,
        term_of(&t_far, pi_f)?,
        "open_far_none",
    )?;
    assert!(res_far_all.is_ok() && res_far_none.is_ok());
    assert!(
        nodes_far_all <= nodes_far_none,
        "open far node regression: all={nodes_far_all} none={nodes_far_none}"
    );

    let mut steps = Vec::new();
    for &m in &[250_usize, 500, 1_000] {
        let (mut tables, prop, ty0, _) = base_tables(BIG_LIMITS)?;
        let (lam_e, pi_e) = build_open_shared_lam_pi(&mut tables, prop, ty0, 24, m, ty0, ty0)?;
        let lam_id = term_of(&tables, lam_e)?;
        let pi_id = term_of(&tables, pi_e)?;
        let label = format!("open_24x{m}");
        let (res, used, nodes) = run_check_goal(
            &tables,
            &library,
            BIG_LIMITS,
            Switches::ALL,
            lam_id,
            pi_id,
            &label,
        )?;
        assert!(res.is_ok(), "{label}: {res:?}");
        assert!(
            nodes < m.saturating_mul(16),
            "{label}: unexpected heap growth nodes={nodes}"
        );
        steps.push(used);
    }
    assert_linear_steps(&steps, 220, 100, "open_lam_pi")
}

#[test]
fn shared_let_wrapped_pi_dag_matches_none_and_scales_linearly() -> Made<()> {
    let library = Library::new(Vec::new());
    let (mut t_small, prop, ty0, _) = base_tables(BIG_LIMITS)?;
    let root_s = build_let_wrapped_pi_dag(&mut t_small, prop, ty0, 64, 64)?;
    let term_s = term_of(&t_small, root_s)?;
    let (res_all, steps_all, _) = run_check(
        &t_small,
        &library,
        BIG_LIMITS,
        Switches::ALL,
        term_s,
        false,
        "let_pi_small_all",
    );
    let (res_none, steps_none, _) = run_check(
        &t_small,
        &library,
        BIG_LIMITS,
        Switches::NONE,
        term_s,
        false,
        "let_pi_small_none",
    );
    assert!(res_all.is_ok(), "let_pi ALL failed: {res_all:?}");
    assert!(res_none.is_ok(), "let_pi NONE failed: {res_none:?}");
    assert!(
        steps_all.saturating_mul(4) < steps_none,
        "expected speedup on let-wrapped Pi 64x64: all={steps_all} none={steps_none}"
    );
    Ok(())
}

#[test]
fn shared_inner_lam_negative_controls_fresh_checker() -> Made<()> {
    let library = Library::new(Vec::new());

    let (mut t_ok, prop, ty0, _) = base_tables(BIG_LIMITS)?;
    let root_ok = build_closed_shared_lam_pi(&mut t_ok, prop, ty0, 32, 8, None, false)?;
    let (mut t_dom, prop_d, ty0_d, _) = base_tables(BIG_LIMITS)?;
    let root_dom = build_closed_shared_lam_pi(&mut t_dom, prop_d, ty0_d, 32, 8, Some(3), false)?;
    let (mut t_body, prop_b, ty0_b, _) = base_tables(BIG_LIMITS)?;
    let root_body = build_closed_shared_lam_pi(&mut t_body, prop_b, ty0_b, 32, 8, None, true)?;

    assert!(
        run_check(
            &t_ok,
            &library,
            BIG_LIMITS,
            Switches::ALL,
            term_of(&t_ok, root_ok)?,
            false,
            "paired_valid"
        )
        .0
        .is_ok()
    );
    let (bad_dom, _, _) = run_check(
        &t_dom,
        &library,
        BIG_LIMITS,
        Switches::ALL,
        term_of(&t_dom, root_dom)?,
        false,
        "neg_domain_fresh",
    );
    assert!(bad_dom.is_err(), "expected domain mismatch rejection");
    let (bad_body, _, _) = run_check(
        &t_body,
        &library,
        BIG_LIMITS,
        Switches::ALL,
        term_of(&t_body, root_body)?,
        false,
        "neg_body_fresh",
    );
    assert!(bad_body.is_err(), "expected body mismatch rejection");

    let (mut t_shadow, prop_s, ty0_s, ty1_s) = base_tables(BIG_LIMITS)?;
    let n_shadow = 16_usize;
    let top_depth = u32::try_from(n_shadow.saturating_add(1)).unwrap_or(u32::MAX);
    let mut shared_lam = push_node(&mut t_shadow, ExportNode::BVar(top_depth))?;
    let mut shared_pi = ty0_s;
    for _ in 0..n_shadow {
        shared_lam = push_node(&mut t_shadow, ExportNode::Lam(prop_s, shared_lam))?;
        shared_pi = push_node(&mut t_shadow, ExportNode::Forall(prop_s, shared_pi))?;
    }
    let pair_inner = push_node(&mut t_shadow, ExportNode::Lam(ty0_s, prop_s))?;
    let pair_fn = push_node(&mut t_shadow, ExportNode::Lam(ty0_s, pair_inner))?;
    let wrap_shadow = |tables: &mut Tables, outer_dom: ExportId| -> Made<(ExportId, ExportId)> {
        let mut leaves = Vec::with_capacity(4);
        for j in 0..4_usize {
            let dom = if j & 1 == 0 { prop_s } else { ty0_s };
            let w_lam = push_node(tables, ExportNode::Lam(dom, shared_lam))?;
            let w_pi = push_node(tables, ExportNode::Forall(dom, shared_pi))?;
            leaves.push(push_node(tables, ExportNode::Let(w_pi, w_lam, prop_s))?);
        }
        let mut body = leaves.pop().unwrap_or(prop_s);
        while let Some(leaf) = leaves.pop() {
            let partial = push_node(tables, ExportNode::App(pair_fn, leaf))?;
            body = push_node(tables, ExportNode::App(partial, body))?;
        }
        Ok((
            push_node(tables, ExportNode::Lam(outer_dom, body))?,
            push_node(tables, ExportNode::Forall(outer_dom, ty0_s))?,
        ))
    };
    let (lam_ok, pi_ok) = wrap_shadow(&mut t_shadow, ty0_s)?;
    let (lam_bad, pi_bad) = wrap_shadow(&mut t_shadow, ty1_s)?;
    let (lam_ok_id, pi_ok_id) = (term_of(&t_shadow, lam_ok)?, term_of(&t_shadow, pi_ok)?);
    let (lam_bad_id, pi_bad_id) = (term_of(&t_shadow, lam_bad)?, term_of(&t_shadow, pi_bad)?);

    let mut warm = Core::new(&t_shadow, &library, BIG_LIMITS, Switches::ALL, true, None);
    let before = snap(&warm);
    let exp_ok = warm.eval(pi_ok_id, &TOP).map_err(|e| format!("{e:?}"))?;
    assert!(warm.check_goal(lam_ok_id, &TOP, exp_ok, false).is_ok());
    let exp_bad = warm.eval(pi_bad_id, &TOP).map_err(|e| format!("{e:?}"))?;
    let shadow_res = warm.check_goal(lam_bad_id, &TOP, exp_bad, false);
    assert_clean(&warm, before, "shadow_warm");
    assert!(
        shadow_res.is_err(),
        "warm checker must reject shadowed open inner Lam under Type 1 context"
    );
    let (shadow_fresh, _, _) = run_check_goal(
        &t_shadow,
        &library,
        BIG_LIMITS,
        Switches::ALL,
        lam_bad_id,
        pi_bad_id,
        "shadow_fresh",
    )?;
    assert!(
        shadow_fresh.is_err(),
        "fresh checker must reject shadowed open inner Lam"
    );
    Ok(())
}

#[test]
fn shared_inner_lam_fits_isolation_and_capacity_guard() -> Made<()> {
    let library = Library::new(Vec::new());
    let (mut t_ok, prop, ty0, _) = base_tables(BIG_LIMITS)?;
    let root_ok = build_closed_shared_lam_pi(&mut t_ok, prop, ty0, 32, 8, None, false)?;
    let (mut t_body, prop_b, ty0_b, _) = base_tables(BIG_LIMITS)?;
    let root_body = build_closed_shared_lam_pi(&mut t_body, prop_b, ty0_b, 32, 8, None, true)?;

    let mut fail_core = Core::new(&t_body, &library, BIG_LIMITS, Switches::ALL, true, None);
    let held_before = fail_core.caches.fits.held();
    assert!(
        fail_core
            .check(term_of(&t_body, root_body)?, &TOP, false)
            .is_err()
    );
    assert_eq!(
        fail_core.caches.fits.held(),
        held_before,
        "failing check must not commit any fits entries"
    );

    let mut none_core = Core::new(&t_ok, &library, BIG_LIMITS, Switches::NONE, true, None);
    assert!(
        none_core
            .check(term_of(&t_ok, root_ok)?, &TOP, false)
            .is_ok()
    );
    assert_eq!(
        none_core.caches.fits.held(),
        0,
        "Switches::NONE must bypass fits completely"
    );

    let mut pending_core = Core::new(&t_ok, &library, BIG_LIMITS, Switches::ALL, true, None);
    let held_outer = pending_core.caches.fits.held();
    pending_core.caches.begin_pending();
    assert!(
        pending_core
            .check(term_of(&t_ok, root_ok)?, &TOP, false)
            .is_ok()
    );
    pending_core.caches.end_pending();
    assert_eq!(
        pending_core.caches.fits.held(),
        held_outer,
        "end_pending must discard speculative inner fits entries"
    );

    let mut cap_core = Core::new(&t_ok, &library, BIG_LIMITS, Switches::ALL, true, None);
    let sentinel = 0x5a5a_0001_u64;
    cap_core.caches.fits.set(sentinel, 1);
    let mut seq = 0x1000_0001_u64;
    while cap_core.caches.fits.size() < FITS_INNER_LIMIT {
        cap_core.caches.fits.set(seq, 1);
        seq = seq.wrapping_add(1);
    }
    assert!(
        cap_core
            .check(term_of(&t_ok, root_ok)?, &TOP, false)
            .is_ok()
    );
    assert_eq!(
        cap_core.caches.fits.get(sentinel),
        Some(1),
        "inner fits inserts must never trigger Memo::clear()"
    );
    Ok(())
}

#[test]
fn poly_root_isolation_distinguishes_level_instantiations() -> Made<()> {
    let mut tables = Tables::new(BIG_LIMITS, BIG_LIMITS.max_nodes);
    let u_name = tables.intern_name("u").ok_or("u")?;
    let mut library = Library::new(Vec::new());
    let params_id = library
        .note_params(&[u_name])
        .map_err(|e| format!("{e:?}"))?;
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
    let param = tables.push_level(Level::Param(u_name)).ok_or("param")?;
    let sort_u = push_node(&mut tables, ExportNode::Sort(param))?;
    let prop = push_node(&mut tables, ExportNode::Sort(zero))?;
    let ty0 = push_node(&mut tables, ExportNode::Sort(one))?;
    let inner_lam = push_node(&mut tables, ExportNode::Lam(sort_u, prop))?;
    let outer_lam = push_node(&mut tables, ExportNode::Lam(prop, inner_lam))?;
    let inner_pi = push_node(&mut tables, ExportNode::Forall(prop, ty0))?;
    let outer_pi = push_node(&mut tables, ExportNode::Forall(prop, inner_pi))?;

    let (lam_id, pi_id) = (term_of(&tables, outer_lam)?, term_of(&tables, outer_pi)?);
    let mut core = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
    let ls_zero = core
        .heap
        .terms
        .level_list(&[zero])
        .map_err(|e| format!("{e:?}"))?;
    let ls_one = core
        .heap
        .terms
        .level_list(&[one])
        .map_err(|e| format!("{e:?}"))?;
    let r0 = core
        .heap
        .root(params_id, ls_zero)
        .map_err(|e| format!("{e:?}"))?;
    let r1 = core
        .heap
        .root(params_id, ls_one)
        .map_err(|e| format!("{e:?}"))?;
    assert_ne!(r0, r1);
    let s0 = core.heap.scope(r0).map_err(|e| format!("{e:?}"))?;
    let s1 = core.heap.scope(r1).map_err(|e| format!("{e:?}"))?;
    let expected = core.eval(pi_id, &TOP).map_err(|e| format!("{e:?}"))?;
    assert!(core.check_goal(lam_id, &s0, expected, false).is_ok());
    let res_r1 = core.check_goal(lam_id, &s1, expected, false);
    assert!(
        res_r1.is_err(),
        "unexpected acceptance for mismatched poly root"
    );
    Ok(())
}
