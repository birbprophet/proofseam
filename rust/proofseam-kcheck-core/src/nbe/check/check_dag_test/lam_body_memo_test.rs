use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::super::library::Library;
use super::super::super::model::script::Made;
use super::super::super::state::{Core, Switches};
use super::super::super::tables::Tables;
use super::{
    BIG_LIMITS, TOP, assert_clean, base_tables, build_lam_body_quad, push_node, run_check, snap,
    term_of,
};
use crate::expr::{ExportId, ExportNode};
use crate::level::Level;

fn build_open_lam_body_quad(
    tables: &mut Tables,
    ty0: ExportId,
    prop: ExportId,
    n: usize,
    free_vars: usize,
) -> Made<ExportId> {
    let mut lams = Vec::with_capacity(n);
    let mut tys = Vec::with_capacity(n);
    let mut body = prop;
    for slot in (0..free_vars).rev() {
        let idx = slot.saturating_mul(2).saturating_add(1);
        let bv = push_node(
            tables,
            ExportNode::BVar(u32::try_from(idx).unwrap_or(u32::MAX)),
        )?;
        body = push_node(tables, ExportNode::Forall(bv, body))?;
    }
    let mut prev_lam = push_node(tables, ExportNode::Lam(prop, body))?;
    let mut prev_ty = push_node(tables, ExportNode::Forall(prop, ty0))?;
    lams.push(prev_lam);
    tys.push(prev_ty);
    for _ in 1..n {
        prev_lam = push_node(tables, ExportNode::Lam(prop, prev_lam))?;
        prev_ty = push_node(tables, ExportNode::Forall(prop, prev_ty))?;
        lams.push(prev_lam);
        tys.push(prev_ty);
    }
    let mut cur = prop;
    for idx in (1..n).rev() {
        let Some(&lam) = lams.get(idx) else {
            return Err(String::from("open lam idx"));
        };
        let Some(&want_ty) = tys.get(idx) else {
            return Err(String::from("open ty idx"));
        };
        let mut cur_val = lam;
        for _ in 0..free_vars {
            cur_val = push_node(tables, ExportNode::Let(ty0, prop, cur_val))?;
        }
        cur = push_node(tables, ExportNode::Let(want_ty, cur_val, cur))?;
    }
    Ok(cur)
}

#[test]
fn outer_to_inner_shared_lam_chains_scale_linearly() -> Made<()> {
    let library = Library::new(Vec::new());
    let mut closed_steps = Vec::new();
    for n in [512_usize, 1024, 2048, 4000] {
        let (mut tables, prop, ty0, _) = base_tables(BIG_LIMITS)?;
        let root = build_lam_body_quad(&mut tables, ty0, prop, n)?;
        let term = term_of(&tables, root)?;
        let (res, steps) = run_check(
            &tables,
            &library,
            BIG_LIMITS,
            Switches::ALL,
            term,
            false,
            &format!("lam_closed_{n}"),
        );
        assert!(res.is_ok(), "lam_closed_{n} failed: {res:?}");
        closed_steps.push(steps);
    }
    let (Some(&s2k), Some(&s4k)) = (closed_steps.get(2), closed_steps.get(3)) else {
        return Err(String::from("missing closed_steps"));
    };
    assert!(
        s4k <= s2k.saturating_mul(3),
        "closed lam outer-to-inner superlinear: {closed_steps:?}"
    );
    let mut tables_cmp = base_tables(BIG_LIMITS)?;
    let root_cmp = build_lam_body_quad(&mut tables_cmp.0, tables_cmp.2, tables_cmp.1, 256)?;
    let term_cmp = term_of(&tables_cmp.0, root_cmp)?;
    let (res_all, steps_all) = run_check(
        &tables_cmp.0,
        &library,
        BIG_LIMITS,
        Switches::ALL,
        term_cmp,
        false,
        "lam_cmp_all",
    );
    let (res_none, steps_none) = run_check(
        &tables_cmp.0,
        &library,
        BIG_LIMITS,
        Switches::NONE,
        term_cmp,
        false,
        "lam_cmp_none",
    );
    assert!(res_all.is_ok() && res_none.is_ok());
    assert!(
        steps_all.saturating_mul(4) < steps_none,
        "expected >=4x step speedup at N=256: all={steps_all} none={steps_none}"
    );
    Ok(())
}

#[test]
fn open_shared_lam_chains_scale_linearly_and_match_none() -> Made<()> {
    let library = Library::new(Vec::new());
    for free_vars in [1_usize, 2] {
        let mut steps_vec = Vec::new();
        for n in [128_usize, 256, 512] {
            let (mut tables, prop, ty0, _) = base_tables(BIG_LIMITS)?;
            let root = build_open_lam_body_quad(&mut tables, ty0, prop, n, free_vars)?;
            let term = term_of(&tables, root)?;
            if n == 128 {
                let mut core_all =
                    Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
                let mut core_none =
                    Core::new(&tables, &library, BIG_LIMITS, Switches::NONE, true, None);
                let ra = core_all.check(term, &TOP, false);
                let rn = core_none.check(term, &TOP, false);
                assert_eq!(ra.is_ok(), rn.is_ok(), "open_{free_vars}_{n} mismatch");
                let _ = ra.map_err(|e| format!("{e:?}"))?;
                steps_vec.push(core_all.steps);
            } else {
                let (res, steps) = run_check(
                    &tables,
                    &library,
                    BIG_LIMITS,
                    Switches::ALL,
                    term,
                    false,
                    &format!("open_lam_{free_vars}_{n}"),
                );
                assert!(res.is_ok(), "open_lam_{free_vars}_{n} failed: {res:?}");
                steps_vec.push(steps);
            }
        }
        let (Some(&s1), Some(&s2)) = (steps_vec.get(1), steps_vec.get(2)) else {
            return Err(String::from("missing open steps"));
        };
        assert!(
            s2 <= s1.saturating_mul(3),
            "open_lam_{free_vars} superlinear: {steps_vec:?}"
        );
    }
    Ok(())
}

#[test]
fn inner_lam_body_memo_isolates_envs_and_rejects_bad_domains() -> Made<()> {
    let library = Library::new(Vec::new());
    let (mut tables, prop, ty0, _) = base_tables(BIG_LIMITS)?;
    let b0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let b1 = push_node(&mut tables, ExportNode::BVar(1))?;
    let b3 = push_node(&mut tables, ExportNode::BVar(3))?;
    let pp = push_node(&mut tables, ExportNode::Forall(prop, prop))?;

    let inner_1 = push_node(&mut tables, ExportNode::Lam(b0, b0))?;
    let good_1 = push_node(&mut tables, ExportNode::Lam(ty0, inner_1))?;
    let bad_1 = push_node(&mut tables, ExportNode::Lam(pp, inner_1))?;

    let dom_2 = push_node(&mut tables, ExportNode::Forall(b1, b3))?;
    let inner_2 = push_node(&mut tables, ExportNode::Lam(dom_2, prop))?;
    let inner_2_mid = push_node(&mut tables, ExportNode::Lam(prop, inner_2))?;
    let good_2 = push_node(&mut tables, ExportNode::Lam(ty0, inner_2_mid))?;
    let bad_2_a = push_node(&mut tables, ExportNode::Lam(pp, inner_2_mid))?;
    let good_2_outer = push_node(&mut tables, ExportNode::Lam(ty0, good_2))?;
    let bad_2_outer = push_node(&mut tables, ExportNode::Lam(ty0, bad_2_a))?;
    let bad_2_swap = push_node(&mut tables, ExportNode::Lam(pp, good_2))?;

    let lam_bad_dom = push_node(&mut tables, ExportNode::Lam(prop, prop))?;
    let bad_app = push_node(&mut tables, ExportNode::App(prop, prop))?;
    let inner_bad_dom = push_node(&mut tables, ExportNode::Lam(lam_bad_dom, prop))?;
    let outer_bad_dom = push_node(&mut tables, ExportNode::Lam(prop, inner_bad_dom))?;
    let inner_bad_body = push_node(&mut tables, ExportNode::Lam(prop, bad_app))?;
    let outer_bad_body = push_node(&mut tables, ExportNode::Lam(prop, inner_bad_body))?;

    let mut warm = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
    assert!(warm.check(term_of(&tables, good_1)?, &TOP, false).is_ok());
    assert!(
        warm.check(term_of(&tables, good_2_outer)?, &TOP, false)
            .is_ok()
    );

    for (name, bad) in [
        ("env_1_bad", bad_1),
        ("env_2_inner_bad", bad_2_outer),
        ("env_2_outer_bad", bad_2_swap),
        ("bad_dom", outer_bad_dom),
        ("bad_body", outer_bad_body),
    ] {
        let term = term_of(&tables, bad)?;
        let before = snap(&warm);
        let fits_before = warm.caches.fits.held();
        let bodies_before = warm.caches.bodies.held();
        let warm_err = warm
            .check(term, &TOP, false)
            .err()
            .ok_or_else(|| format!("{name}: warm accepted"))?;
        assert_clean(&warm, before, name);
        assert_eq!(
            warm.caches.fits.held(),
            fits_before,
            "{name}: failed check poisoned fits"
        );
        assert_eq!(
            warm.caches.bodies.held(),
            bodies_before,
            "{name}: failed check poisoned bodies"
        );
        let mut fresh_none = Core::new(&tables, &library, BIG_LIMITS, Switches::NONE, true, None);
        let none_err = fresh_none
            .check(term, &TOP, false)
            .err()
            .ok_or_else(|| format!("{name}: fresh NONE accepted"))?;
        let mut fresh_all = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
        let all_err = fresh_all
            .check(term, &TOP, false)
            .err()
            .ok_or_else(|| format!("{name}: fresh ALL accepted"))?;
        assert_eq!(all_err, none_err, "{name}: fresh ALL != fresh NONE");
        assert_eq!(
            core::mem::discriminant(&warm_err.fail(0)),
            core::mem::discriminant(&none_err.fail(0)),
            "{name}: warm kind != NONE kind"
        );
    }
    Ok(())
}

#[test]
fn inner_lam_body_memo_isolates_poly_roots_and_goals() -> Made<()> {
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

    let inner = push_node(&mut tables, ExportNode::Lam(sort_u, prop))?;
    let outer = push_node(&mut tables, ExportNode::Lam(prop, inner))?;
    let bad_pi_inner = push_node(&mut tables, ExportNode::Forall(prop, ty0))?;
    let bad_pi = push_node(&mut tables, ExportNode::Forall(prop, bad_pi_inner))?;

    let (outer_id, bad_pi_id) = (term_of(&tables, outer)?, term_of(&tables, bad_pi)?);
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
    assert!(core.check(outer_id, &s0, false).is_ok());
    assert!(core.check(outer_id, &s1, false).is_ok());
    let expected_bad = core.eval(bad_pi_id, &TOP).map_err(|e| format!("{e:?}"))?;
    assert!(
        core.check_goal(outer_id, &s0, expected_bad, false).is_ok(),
        "s0 matches bad_pi (Sort 0 = Prop)"
    );
    assert!(
        core.check_goal(outer_id, &s1, expected_bad, false).is_err(),
        "body memo must never satisfy check_goal mismatch for s1 (Sort 1 = Type 0)"
    );
    let mut fresh_none = Core::new(&tables, &library, BIG_LIMITS, Switches::NONE, true, None);
    let ls_one_none = fresh_none
        .heap
        .terms
        .level_list(&[one])
        .map_err(|e| format!("{e:?}"))?;
    let r1_none = fresh_none
        .heap
        .root(params_id, ls_one_none)
        .map_err(|e| format!("{e:?}"))?;
    let s1_none = fresh_none
        .heap
        .scope(r1_none)
        .map_err(|e| format!("{e:?}"))?;
    let expected_fresh = fresh_none
        .eval(bad_pi_id, &TOP)
        .map_err(|e| format!("{e:?}"))?;
    let none_err = fresh_none
        .check_goal(outer_id, &s1_none, expected_fresh, false)
        .err()
        .ok_or("fresh NONE unexpectedly accepted poly root mismatch")?;
    let mut fresh_all = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
    let ls_one_all = fresh_all
        .heap
        .terms
        .level_list(&[one])
        .map_err(|e| format!("{e:?}"))?;
    let r1_all = fresh_all
        .heap
        .root(params_id, ls_one_all)
        .map_err(|e| format!("{e:?}"))?;
    let s1_all = fresh_all.heap.scope(r1_all).map_err(|e| format!("{e:?}"))?;
    let expected_all = fresh_all
        .eval(bad_pi_id, &TOP)
        .map_err(|e| format!("{e:?}"))?;
    let all_err = fresh_all
        .check_goal(outer_id, &s1_all, expected_all, false)
        .err()
        .ok_or("fresh ALL unexpectedly accepted poly root mismatch")?;
    assert_eq!(all_err, none_err);
    Ok(())
}
