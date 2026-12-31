use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use super::super::fail::{Fail, Res};
use super::super::library::Library;
use super::super::model::script::{LIMITS, Made, Random};
use super::super::state::{Core, Switches};
use super::super::table::{hash1, pair};
use super::super::tables::Tables;
use super::super::term::{Node, TermId};
use super::super::value::{Scope, Val};
use super::inner_memo::{self, FITS_INNER_LIMIT, Far, MAX_KEY};
use crate::expr::{ExportId, ExportNode};
use crate::level::{Level, NameId};
use crate::limits::Limits;

const TOP: Scope = Scope::empty();
const BIG_LIMITS: Limits = Limits {
    max_steps: 20_000_000,
    max_depth: 16_384,
    max_nodes: 1 << 22,
};

fn push_node(tables: &mut Tables, node: ExportNode) -> Made<ExportId> {
    tables.push_export(node).ok_or_else(|| String::from("push"))
}

fn term_of(tables: &Tables, id: ExportId) -> Made<TermId> {
    tables
        .resolve_export(id)
        .map(|expr| TermId(expr.0))
        .ok_or_else(|| String::from("resolve"))
}

fn base_tables(limits: Limits) -> Made<(Tables, ExportId, ExportId, ExportId)> {
    let mut tables = Tables::new(limits, limits.max_nodes);
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
    let two = tables.push_level(Level::Succ(one)).ok_or("two")?;
    let prop = push_node(&mut tables, ExportNode::Sort(zero))?;
    let ty0 = push_node(&mut tables, ExportNode::Sort(one))?;
    let ty1 = push_node(&mut tables, ExportNode::Sort(two))?;
    Ok((tables, prop, ty0, ty1))
}

#[derive(Clone, Copy, Debug)]
struct Snapshot {
    vars: usize,
    args: usize,
    trail: usize,
    depth: u32,
    var_types: usize,
}

fn snap(core: &Core<'_>) -> Snapshot {
    Snapshot {
        vars: core.heap.vars_len(),
        args: core.args.len(),
        trail: core.trail.len(),
        depth: core.depth,
        var_types: core.var_types.len(),
    }
}

fn assert_clean(core: &Core<'_>, before: Snapshot, label: &str) {
    let after = snap(core);
    assert_eq!(after.vars, before.vars, "vars leak: {label}");
    assert_eq!(after.args, before.args, "args leak: {label}");
    assert_eq!(after.trail, before.trail, "trail leak: {label}");
    assert_eq!(after.depth, before.depth, "depth leak: {label}");
    assert_eq!(after.var_types, before.var_types, "var_types leak: {label}");
}

fn build_closed_shared_lam_pi(
    tables: &mut Tables,
    prop: ExportId,
    ty0: ExportId,
    n: usize,
    m: usize,
    bad_domain_at: Option<usize>,
    bad_body: bool,
) -> Made<ExportId> {
    let lam_leaf = if bad_body { ty0 } else { prop };
    let pi_leaf = ty0;
    let mut lam = push_node(tables, ExportNode::Lam(prop, lam_leaf))?;
    let mut pi = push_node(tables, ExportNode::Forall(prop, pi_leaf))?;
    for step in 1..n {
        let lam_dom = if bad_domain_at == Some(step) {
            ty0
        } else {
            prop
        };
        lam = push_node(tables, ExportNode::Lam(lam_dom, lam))?;
        pi = push_node(tables, ExportNode::Forall(prop, pi))?;
    }
    let mut root = prop;
    for j in 0..m {
        let dom = if j & 1 == 0 { prop } else { ty0 };
        let w_lam = push_node(tables, ExportNode::Lam(dom, lam))?;
        let w_pi = push_node(tables, ExportNode::Forall(dom, pi))?;
        root = push_node(tables, ExportNode::Let(w_pi, w_lam, root))?;
    }
    Ok(root)
}

fn build_open_shared_lam_pi(
    tables: &mut Tables,
    prop: ExportId,
    ty0: ExportId,
    n: usize,
    m: usize,
    outer_dom: ExportId,
    expected_tail: ExportId,
) -> Made<(ExportId, ExportId)> {
    let top_depth = u32::try_from(n.saturating_add(1)).unwrap_or(u32::MAX);
    let mut lam = push_node(tables, ExportNode::BVar(top_depth))?;
    let mut pi = expected_tail;
    for _ in 0..n {
        lam = push_node(tables, ExportNode::Lam(prop, lam))?;
        pi = push_node(tables, ExportNode::Forall(prop, pi))?;
    }
    let pair_inner = push_node(tables, ExportNode::Lam(ty0, prop))?;
    let pair_fn = push_node(tables, ExportNode::Lam(ty0, pair_inner))?;
    let mut leaves = Vec::with_capacity(m);
    for j in 0..m {
        let dom = if j & 1 == 0 { prop } else { ty0 };
        let w_lam = push_node(tables, ExportNode::Lam(dom, lam))?;
        let w_pi = push_node(tables, ExportNode::Forall(dom, pi))?;
        let check_leaf = push_node(tables, ExportNode::Let(w_pi, w_lam, prop))?;
        leaves.push(check_leaf);
    }
    let mut body = leaves.pop().unwrap_or(prop);
    while let Some(leaf) = leaves.pop() {
        let partial = push_node(tables, ExportNode::App(pair_fn, leaf))?;
        body = push_node(tables, ExportNode::App(partial, body))?;
    }
    let root_lam = push_node(tables, ExportNode::Lam(outer_dom, body))?;
    let root_pi = push_node(tables, ExportNode::Forall(outer_dom, ty0))?;
    Ok((root_lam, root_pi))
}

fn build_let_wrapped_pi_dag(
    tables: &mut Tables,
    prop: ExportId,
    ty0: ExportId,
    n: usize,
    m: usize,
) -> Made<ExportId> {
    let mut lam = push_node(tables, ExportNode::Lam(prop, prop))?;
    let mut pi = push_node(tables, ExportNode::Forall(prop, ty0))?;
    for step in 1..n {
        lam = push_node(tables, ExportNode::Lam(prop, lam))?;
        pi = push_node(tables, ExportNode::Forall(prop, pi))?;
        if step.trailing_zeros() >= 4 {
            pi = push_node(tables, ExportNode::Let(ty0, prop, pi))?;
        }
    }
    let mut root = prop;
    for j in 0..m {
        let dom = if j & 1 == 0 { prop } else { ty0 };
        let w_lam = push_node(tables, ExportNode::Lam(dom, lam))?;
        let w_pi = push_node(tables, ExportNode::Forall(dom, pi))?;
        root = push_node(tables, ExportNode::Let(w_pi, w_lam, root))?;
    }
    Ok(root)
}

fn run_check_goal(
    tables: &Tables,
    library: &Library,
    limits: Limits,
    switches: Switches,
    lam: TermId,
    pi: TermId,
    label: &str,
) -> Made<(super::super::fail::Res<Val>, u64, usize)> {
    let mut core = Core::new(tables, library, limits, switches, true, None);
    let before = snap(&core);
    let expected = core
        .eval(pi, &TOP)
        .map_err(|e| format!("{label} eval pi: {e:?}"))?;
    let res = core.check_goal(lam, &TOP, expected, false);
    assert_clean(&core, before, label);
    Ok((res, core.steps, core.heap.size()))
}

fn run_check(
    tables: &Tables,
    library: &Library,
    limits: Limits,
    switches: Switches,
    term: TermId,
    want: bool,
    label: &str,
) -> (super::super::fail::Res<Val>, u64, usize) {
    let mut core = Core::new(tables, library, limits, switches, true, None);
    let before = snap(&core);
    let res = core.check(term, &TOP, want).map(|t| t.ty);
    assert_clean(&core, before, label);
    (res, core.steps, core.heap.size())
}

fn assert_linear_steps(steps: &[u64], num: u64, den: u64, label: &str) -> Made<()> {
    let (s0, s1, s2) = (
        *steps.first().ok_or("s0")?,
        *steps.get(1).ok_or("s1")?,
        *steps.get(2).ok_or("s2")?,
    );
    assert!(
        s1.saturating_mul(den) <= s0.saturating_mul(num)
            && s2.saturating_mul(den) <= s1.saturating_mul(num),
        "{label}: expected linear scaling, got steps={steps:?}"
    );
    Ok(())
}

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

type LimitSetter = fn(Limits, u64) -> Limits;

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

fn inner_steps(core: &mut Core<'_>, lam: TermId, scope: &Scope, goal: Option<Val>) -> Res<u64> {
    let before = core.steps;
    if let Some(expected) = goal {
        inner_memo::check_against(core, (lam, Val::NONE), scope, expected)?;
    } else {
        let vars = core.heap.vars_len();
        let result = inner_memo::check_body(core, lam, scope);
        core.heap.truncate_vars(vars);
        result?;
    }
    Ok(core.steps.saturating_sub(before))
}

struct Tails {
    tables: Tables,
    prop: TermId,
    invalid: TermId,
    last: u32,
    wrappers: Vec<(TermId, TermId)>,
}

impl Tails {
    fn new(n: u32, far: bool) -> Made<Self> {
        Self::build(n, far, false, 64)
    }

    fn build(n: u32, far: bool, distinct: bool, last: u32) -> Made<Self> {
        let (mut tables, prop, ty, _) = base_tables(BIG_LIMITS)?;
        let invalid = push_node(&mut tables, ExportNode::Lam(prop, prop))?;
        let (mut lam, mut pi) = (prop, ty);
        for idx in (0..n).rev() {
            let dom = if idx < 4 {
                push_node(
                    &mut tables,
                    ExportNode::BVar(idx.saturating_mul(2).saturating_add(1)),
                )?
            } else if far && idx == n.saturating_sub(1) {
                push_node(&mut tables, ExportNode::BVar(n.saturating_add(last)))?
            } else {
                prop
            };
            lam = push_node(&mut tables, ExportNode::Lam(dom, lam))?;
            pi = push_node(&mut tables, ExportNode::Forall(dom, pi))?;
        }
        let mut wrappers = Vec::new();
        for i in 0..n {
            let dom = if distinct {
                push_node(&mut tables, ExportNode::Forall(prop, prop))?
            } else if i & 1 == 0 {
                prop
            } else {
                ty
            };
            let l = push_node(&mut tables, ExportNode::Lam(dom, lam))?;
            let p = push_node(&mut tables, ExportNode::Forall(dom, pi))?;
            wrappers.push((term_of(&tables, l)?, term_of(&tables, p)?));
        }
        let tail = term_of(&tables, lam)?;
        let info = tables.terms.base().get(tail.0).ok_or("tail")?;
        assert_eq!(info.uses_far(), far);
        assert!(info.shared() && info.mask.count_ones() > 2);
        Ok(Self {
            prop: term_of(&tables, prop)?,
            invalid: term_of(&tables, invalid)?,
            last,
            tables,
            wrappers,
        })
    }

    fn scope(&self, core: &mut Core<'_>, bad: Option<u32>) -> Res<Scope> {
        let value = core.eval(self.prop, &TOP)?;
        let invalid = core.eval(self.invalid, &TOP)?;
        let mut scope = TOP;
        for i in (0..=self.last).rev() {
            core.heap
                .extend(&mut scope, if Some(i) == bad { invalid } else { value })?;
        }
        Ok(scope)
    }

    fn rollback(&self, core: &mut Core<'_>, body: bool) -> Res<()> {
        let &(lam, pi) = self.wrappers.first().ok_or(Fail::Invalid)?;
        let original = self.scope(core, None)?;
        let prop = core.eval(self.prop, &TOP)?;
        let local = core.heap.local(0, prop)?;
        let speculative = core.heap.bind(&original, local)?;
        let replay = |core: &mut Core<'_>, scope: &Scope| -> Res<bool> {
            let goal = if body {
                None
            } else {
                Some(core.eval(pi, scope)?)
            };
            Ok(inner_steps(core, lam, scope, goal)? == 1)
        };
        let held = |core: &Core<'_>| core.caches.far[0].each_ref().map(Far::held);
        let one = if body { [0, 1] } else { [1, 0] };
        assert_eq!(held(core), one);
        core.caches.begin_pending();
        assert_eq!(held(core), [0, 0]);
        assert!(!replay(core, &speculative)?);
        assert_eq!(held(core), one);
        assert!(replay(core, &speculative)?);
        let retained = core.caches.far[0].each_ref().map(Far::size);
        assert!(retained.iter().any(|&bytes| bytes > 0));
        core.caches.end_pending();
        assert_eq!(held(core), one);
        assert!(core.caches.far[1].iter().all(|m| m.held() == 0));
        assert_eq!(core.caches.far[1].each_ref().map(Far::size), retained);
        assert!(replay(core, &original)?);
        assert_eq!(held(core), one);
        assert!(!replay(core, &speculative)?);
        assert_eq!(held(core), one.map(|v| v.saturating_mul(2)));
        assert!(replay(core, &speculative)?);
        Ok(())
    }

    fn run(&self, core: &mut Core<'_>, body: bool) -> Res<()> {
        let scope = self.scope(core, None)?;
        for &(lam, pi) in &self.wrappers {
            let before = snap(core);
            let result = if body {
                core.check(lam, &scope, false).map(|_| ())
            } else {
                let expected = core.eval(pi, &scope)?;
                core.check_goal(lam, &scope, expected, false).map(|_| ())
            };
            assert_clean(core, before, "wide tail");
            result?;
        }
        Ok(())
    }
}

fn cliffs(
    tables: &Tables,
    lib: &Library,
    switches: Switches,
    run: impl Fn(&mut Core<'_>) -> Res<()>,
) -> Made<[u64; 3]> {
    let mut out = [0; 3];
    let setters: [LimitSetter; 3] = [
        |l, v| Limits { max_steps: v, ..l },
        |l, v| Limits {
            max_nodes: u32::try_from(v).unwrap_or(u32::MAX),
            ..l
        },
        |l, v| Limits {
            max_depth: u32::try_from(v).unwrap_or(u32::MAX),
            ..l
        },
    ];
    for ((min, set), reason) in
        out.iter_mut()
            .zip(setters)
            .zip([Fail::Steps, Fail::Nodes, Fail::Depth])
    {
        let check = |v| {
            let mut core = Core::new(tables, lib, set(BIG_LIMITS, v), switches, true, None);
            run(&mut core).map_err(|code| code.fail(core.fault))
        };
        let (mut lo, mut hi) = (0_u64, 1_u64 << 16);
        if check(hi).is_err() {
            return Err(String::from("wide upper bound"));
        }
        while lo < hi {
            let mid = lo.midpoint(hi);
            if check(mid).is_ok() {
                hi = mid;
            } else {
                lo = mid.saturating_add(1);
            }
        }
        assert_eq!(check(lo), Ok(()));
        assert_eq!(check(lo.saturating_sub(1)), Err(reason));
        *min = lo;
    }
    Ok(out)
}

fn recalled_tail_cliffs(lib: &Library) -> Made<()> {
    for (n, main) in [(1_u32, [50, 37, 3]), (8, [79, 111, 3]), (16, [112, 343, 3])] {
        let (mut tables, prop, ty, ty1) = base_tables(BIG_LIMITS)?;
        let mut tail = push_node(&mut tables, ExportNode::BVar(32_u32.saturating_add(n)))?;
        for _ in 0..n {
            tail = push_node(&mut tables, ExportNode::Lam(ty, tail))?;
        }
        let mut applied = tail;
        for _ in 0..n {
            applied = push_node(&mut tables, ExportNode::App(applied, prop))?;
        }
        let body = push_node(&mut tables, ExportNode::Lam(prop, tail))?;
        let mut root = push_node(&mut tables, ExportNode::Let(applied, prop, body))?;
        for _ in 0..33 {
            root = push_node(&mut tables, ExportNode::Let(ty1, ty, root))?;
        }
        let term = term_of(&tables, root)?;
        let run = |core: &mut Core<'_>| core.check(term, &TOP, false).map(|_| ());
        let all = cliffs(&tables, lib, Switches::ALL, run)?;
        let none = cliffs(&tables, lib, Switches::NONE, run)?;
        for ((head, uncached), base) in all.into_iter().zip(none).zip(main) {
            assert!(
                head <= base && head <= uncached,
                "n={n} all={all:?} none={none:?} main={main:?}"
            );
        }
    }
    Ok(())
}

#[test]
fn wide_tail_cliffs() -> Made<()> {
    let lib = Library::new(Vec::new());
    recalled_tail_cliffs(&lib)?;
    for far in [false, true] {
        let dag = Tails::new(16, far)?;
        for body in [false, true] {
            let all = cliffs(&dag.tables, &lib, Switches::ALL, |c| dag.run(c, body))?;
            let none = cliffs(&dag.tables, &lib, Switches::NONE, |c| dag.run(c, body))?;
            assert_eq!(all, [53, if far { 881 } else { 81 }, 2]);
            let baseline = match (far, body) {
                (false, _) => [293, 81, 2],
                (true, false) => [293, 881, 2],
                (true, true) => [293, 936, 2],
            };
            for ((head, uncached), main) in all.into_iter().zip(none).zip(baseline) {
                assert!(
                    head <= uncached && head <= main,
                    "far={far} body={body} all={all:?} none={none:?} main={baseline:?}"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn wide_tail_steps_and_cache_lifecycle_match_uncached_checks() -> Made<()> {
    let lib = Library::new(Vec::new());
    for (far, last) in [(false, 64), (true, 64), (true, 2049)] {
        for body in [false, true] {
            let mut fast = Vec::new();
            let mut slow = Vec::new();
            let sizes = if last == 64 {
                [64, 128, 256]
            } else {
                [16, 32, 64]
            };
            for n in sizes {
                let dag = Tails::build(n, far, false, last)?;
                for switches in [Switches::NONE, Switches::ALL] {
                    let mut core = Core::new(&dag.tables, &lib, BIG_LIMITS, switches, true, None);
                    let run = |core: &mut Core<'_>| {
                        dag.run(core, body)
                            .map_err(|e| format!("{far} {body} {n} {switches:?}: {e:?}"))
                    };
                    run(&mut core)?;
                    let count =
                        |core: &Core<'_>| core.caches.far[0].iter().map(Far::held).sum::<usize>();
                    if switches == Switches::NONE {
                        slow.push(core.steps);
                        assert_eq!(count(&core), 0);
                        assert_eq!(core.caches.fits.held(), 0);
                        assert_eq!(core.caches.bodies.held(), 0);
                    } else {
                        fast.push(core.steps);
                        assert_eq!(count(&core), 1);
                        let steps = core.steps;
                        dag.rollback(&mut core, body)
                            .map_err(|e| format!("{e:?}"))?;
                        core.reset();
                        assert_eq!(count(&core), 0);
                        let before = core.steps;
                        run(&mut core)?;
                        assert_eq!(core.steps.saturating_sub(before), steps);
                    }
                }
            }
            assert_linear_steps(&fast, 5, 2, "wide")?;
            assert!(
                slow.windows(2)
                    .all(|w| matches!(w, [a, b] if *b >= a.saturating_mul(3))),
                "{slow:?}"
            );
        }
    }
    Ok(())
}

fn reject_twice(core: &mut Core<'_>, term: TermId, scope: &Scope, goal: Option<Val>, reason: Fail) {
    let before = snap(core);
    let held = |c: &Core<'_>| c.caches.far[0].each_ref().map(Far::held);
    let initial = held(core);
    let mut previous = None;
    for _ in 0..2 {
        let result = match goal {
            Some(expected) => core.check_goal(term, scope, expected, false),
            None => core.check(term, scope, false).map(|typed| typed.value),
        };
        let failure = result.err().map(|code| code.fail(core.fault));
        assert_eq!(
            failure.as_ref().map(core::mem::discriminant),
            Some(core::mem::discriminant(&reason)),
            "expected {reason:?}, got {failure:?}"
        );
        if previous.is_some() {
            assert_eq!(previous, failure);
        }
        previous = failure;
        assert_eq!(held(core), initial);
        assert_clean(core, before, "wide rejection");
    }
}

#[test]
fn wide_tail_each_capture_is_required_on_warm_and_fresh_checkers() -> Made<()> {
    let lib = Library::new(Vec::new());
    for (far, last) in [(false, 64), (true, 64), (true, 1025), (true, 2049)] {
        let dag = Tails::build(72, far, false, last)?;
        let &(lam, pi) = dag.wrappers.first().ok_or("wrapper")?;
        for idx in [0, 1, 2, 3, last] {
            if !far && idx == last {
                continue;
            }
            for body in [false, true] {
                for (switches, warm) in [
                    (Switches::NONE, false),
                    (Switches::ALL, false),
                    (Switches::ALL, true),
                ] {
                    let mut core = Core::new(&dag.tables, &lib, BIG_LIMITS, switches, true, None);
                    if warm {
                        dag.run(&mut core, body).map_err(|e| format!("{e:?}"))?;
                    }
                    let good = dag.scope(&mut core, None).map_err(|e| format!("{e:?}"))?;
                    let bad = dag
                        .scope(&mut core, Some(idx))
                        .map_err(|e| format!("{e:?}"))?;
                    if body {
                        reject_twice(&mut core, lam, &bad, None, Fail::NotSort(0));
                    } else {
                        let expected = core.eval(pi, &good).map_err(|e| format!("{e:?}"))?;
                        reject_twice(&mut core, lam, &bad, Some(expected), Fail::NotSort(0));
                        let wrong = core.eval(pi, &bad).map_err(|e| format!("{e:?}"))?;
                        reject_twice(&mut core, lam, &good, Some(wrong), Fail::Mismatch(0));
                    }
                }
            }
        }
    }
    Ok(())
}

fn key_boundaries(lib: &Library) -> Made<()> {
    let limit = u32::try_from(MAX_KEY).map_err(|e| format!("{e:?}"))?;
    let max = 65_536_u32;
    for body in [false, true] {
        for words in [limit, limit.saturating_add(1), max, max.saturating_add(1)] {
            let (mut tables, prop, ty, _) = base_tables(BIG_LIMITS)?;
            let headers = if body { 2 } else { 4 };
            let index = words.saturating_sub(headers).saturating_add(30);
            let capture = push_node(&mut tables, ExportNode::BVar(index))?;
            let tail = push_node(&mut tables, ExportNode::Lam(capture, prop))?;
            let _ = push_node(&mut tables, ExportNode::Lam(ty, tail))?;
            let lam = push_node(&mut tables, ExportNode::Lam(prop, tail))?;
            let goal = push_node(&mut tables, ExportNode::Forall(prop, ty))?;
            let pi = push_node(&mut tables, ExportNode::Forall(prop, goal))?;
            let (lam, pi) = (term_of(&tables, lam)?, term_of(&tables, pi)?);
            let (prop, tail) = (term_of(&tables, prop)?, term_of(&tables, tail)?);
            for switches in [Switches::ALL, Switches::NONE] {
                let mut core = Core::new(&tables, lib, BIG_LIMITS, switches, true, None);
                let exercise = |core: &mut Core<'_>| -> Res<()> {
                    let value = core.eval(prop, &TOP)?;
                    let mut scope = TOP;
                    for _ in 0..index {
                        core.heap.extend(&mut scope, value)?;
                    }
                    let goal = if body {
                        None
                    } else {
                        Some(core.eval(pi, &scope)?)
                    };
                    let run = |core: &mut Core<'_>| inner_steps(core, lam, &scope, goal);
                    let cached = switches == Switches::ALL && words <= max;
                    assert!(run(core)? >= 2);
                    assert_eq!(run(core)? == 1, cached, "{body} {words} {switches:?}");
                    let held = core.caches.far[0].each_ref().map(Far::held);
                    assert_eq!(
                        held,
                        [usize::from(cached && !body), usize::from(cached && body)]
                    );
                    if body && words > limit {
                        let frame = core.heap.deepen(&scope, Val::NONE)?;
                        core.check(tail, &frame, false)?;
                        assert_eq!(run(core)? == 1, switches == Switches::ALL);
                    }
                    Ok(())
                };
                exercise(&mut core).map_err(|e| format!("{e:?}"))?;
            }
        }
    }
    Ok(())
}

fn binder_boundaries(lib: &Library) -> Made<()> {
    for (n, outer, used) in [(2047_u32, 1, false), (2048, 1, false), (2048, 0, true)] {
        let (mut tables, prop, ty, _) = base_tables(BIG_LIMITS)?;
        let mut tail = push_node(&mut tables, ExportNode::BVar(n.saturating_add(outer)))?;
        for _ in 0..n {
            tail = push_node(&mut tables, ExportNode::Lam(prop, tail))?;
        }
        let _ = push_node(&mut tables, ExportNode::Lam(ty, tail))?;
        let wrapper = push_node(&mut tables, ExportNode::Lam(prop, tail))?;
        let (tail, wrapper) = (term_of(&tables, tail)?, term_of(&tables, wrapper)?);
        for switches in [Switches::ALL, Switches::NONE] {
            let mut core = Core::new(&tables, lib, BIG_LIMITS, switches, true, None);
            assert_eq!(
                inner_memo::bound(&mut core, tail, true, false),
                used || switches == Switches::NONE
            );
            let value = core
                .eval(term_of(&tables, prop)?, &TOP)
                .map_err(|e| format!("{e:?}"))?;
            let scope = core.heap.bind(&TOP, value).map_err(|e| format!("{e:?}"))?;
            core.check(wrapper, &scope, false)
                .map_err(|e| format!("{e:?}"))?;
        }
    }
    Ok(())
}

#[test]
fn wide_probe_and_saturation_preserve_heap_and_near_entries() -> Made<()> {
    let lib = Library::new(Vec::new());
    key_boundaries(&lib)?;
    binder_boundaries(&lib)?;
    for far in [false, true] {
        let dag = Tails::new(8, far)?;
        let &(lam, pi) = dag.wrappers.first().ok_or("wrapper")?;
        let mut core = Core::new(&dag.tables, &lib, BIG_LIMITS, Switches::ALL, true, None);
        let exercise = |core: &mut Core<'_>| -> Res<()> {
            let prop = core.check(dag.prop, &TOP, true)?.value;
            let outer = dag.scope(core, None)?;
            let start = core.heap.vars_len();
            let sentinel = 0x5a5a_0001;
            core.caches.fits.set(sentinel, 7);
            core.caches.bodies.set(sentinel, 9);
            for i in 0..5000 {
                let value = core.heap.local(i, prop)?;
                let scope = core.heap.bind(&outer, value)?;
                let expected = core.eval(pi, &scope)?;
                let size = core.heap.size();
                for _ in 0..2 {
                    inner_memo::check_against(core, (lam, Val::NONE), &scope, expected)?;
                    let base = core.heap.vars_len();
                    inner_memo::check_body(core, lam, &scope)?;
                    core.heap.truncate_vars(base);
                    assert_eq!(core.heap.size(), size);
                }
                core.heap.truncate_vars(start);
            }
            assert_eq!(core.caches.fits.get(sentinel), Some(7));
            assert_eq!(core.caches.bodies.get(sentinel), Some(9));
            for memo in &core.caches.far[0] {
                assert!((2000..=4096).contains(&memo.held()), "{}", memo.held());
            }
            Ok(())
        };
        exercise(&mut core).map_err(|e| format!("saturation {far} {e:?}"))?;
    }
    Ok(())
}

#[test]
fn wide_roots_domains_bodies_and_codomains_are_independent() -> Made<()> {
    let (mut tables, prop, ty, _) = base_tables(BIG_LIMITS)?;
    let name = tables.intern_name("u").ok_or("u")?;
    let mut lib = Library::new(Vec::new());
    let params = lib.note_params(&[name]).map_err(|e| format!("{e:?}"))?;
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
    let param = tables.push_level(Level::Param(name)).ok_or("param")?;
    let succ = tables.push_level(Level::Succ(param)).ok_or("succ")?;
    let source = push_node(&mut tables, ExportNode::Sort(param))?;
    let target = push_node(&mut tables, ExportNode::Sort(succ))?;
    let capture = push_node(&mut tables, ExportNode::BVar(65))?;
    let leaf = push_node(&mut tables, ExportNode::Let(ty, source, prop))?;
    let invalid = push_node(&mut tables, ExportNode::App(prop, prop))?;
    let mut wrap = |domain, body, goal| -> Made<TermId> {
        let bind = |a, b| {
            if goal {
                ExportNode::Forall(a, b)
            } else {
                ExportNode::Lam(a, b)
            }
        };
        let tail = push_node(&mut tables, bind(domain, body))?;
        let _ = push_node(&mut tables, bind(ty, tail))?;
        let wrapper = push_node(&mut tables, bind(prop, tail))?;
        term_of(&tables, wrapper)
    };
    let lam = wrap(capture, leaf, false)?;
    let pi = wrap(capture, target, true)?;
    let bad_body = wrap(capture, invalid, false)?;
    let bad_domain = wrap(invalid, leaf, false)?;
    let bad_result = wrap(capture, prop, true)?;
    let wrong_domain = wrap(ty, target, true)?;
    let prop_id = term_of(&tables, prop)?;
    for (switches, warm) in [
        (Switches::NONE, false),
        (Switches::ALL, false),
        (Switches::ALL, true),
    ] {
        let mut core = Core::new(&tables, &lib, BIG_LIMITS, switches, true, None);
        let mut rooted = |level| -> Res<Scope> {
            let ls = core.heap.terms.level_list(&[level])?;
            let root = core.heap.root(params, ls)?;
            let mut scope = core.heap.scope(root)?;
            let value = core.eval(prop_id, &TOP)?;
            for _ in 0..65 {
                core.heap.extend(&mut scope, value)?;
            }
            Ok(scope)
        };
        let good = rooted(zero).map_err(|e| format!("{e:?}"))?;
        let wrong = rooted(one).map_err(|e| format!("{e:?}"))?;
        let expected = core.eval(pi, &good).map_err(|e| format!("{e:?}"))?;
        if warm {
            core.check_goal(lam, &good, expected, false)
                .map_err(|e| format!("{e:?}"))?;
            core.check(lam, &good, false)
                .map_err(|e| format!("{e:?}"))?;
            assert!(core.caches.far[0].iter().all(|m| m.held() == 1));
        }
        for (term, scope, reason) in [
            (lam, wrong, Fail::Mismatch(0)),
            (bad_domain, good, Fail::NotFunction(0)),
            (bad_body, good, Fail::NotFunction(0)),
        ] {
            reject_twice(&mut core, term, &scope, Some(expected), reason);
            reject_twice(&mut core, term, &scope, None, reason);
        }
        for (goal, scope) in [(pi, wrong), (bad_result, good), (wrong_domain, good)] {
            let value = core.eval(goal, &scope).map_err(|e| format!("{e:?}"))?;
            reject_twice(&mut core, lam, &good, Some(value), Fail::Mismatch(0));
        }
    }
    Ok(())
}

#[test]
fn distinct_wrapper_domains_keep_far_pi_and_lambda_checks_linear() -> Made<()> {
    let lib = Library::new(Vec::new());
    let mut steps = Vec::new();
    for n in [64_u32, 128, 256] {
        let dag = Tails::build(n, true, true, 64)?;
        let check = |core: &mut Core<'_>| -> Res<()> {
            let prop = core.eval(dag.prop, &TOP)?;
            let mut scope = TOP;
            for _ in 0..65 {
                scope = core.heap.deepen(&scope, prop)?;
            }
            for &(lam, pi) in &dag.wrappers {
                let before = snap(core);
                let (_, expected) = core.check_sort(pi, &scope, true)?;
                core.check_goal(lam, &scope, expected, false)?;
                core.check(lam, &scope, false)?;
                assert_clean(core, before, "distinct domains");
            }
            Ok(())
        };
        let limits = Limits {
            max_nodes: n.saturating_mul(160),
            ..BIG_LIMITS
        };
        let mut core = Core::new(&dag.tables, &lib, limits, Switches::ALL, true, None);
        check(&mut core).map_err(|e| format!("{n}: {e:?}"))?;
        steps.push(core.steps);
        let mut uncached = Core::new(&dag.tables, &lib, BIG_LIMITS, Switches::NONE, true, None);
        check(&mut uncached).map_err(|e| format!("uncached {n}: {e:?}"))?;
        assert!(core.steps < uncached.steps);
    }
    assert_linear_steps(&steps, 5, 2, "distinct domains")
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

fn exact_cliffs(
    tables: &Tables,
    lib: &Library,
    run: impl Fn(&mut Core<'_>) -> Res<()>,
    all: (u64, u32, u32),
    none: (u64, u32, u32),
    main: (u64, u32, u32),
) {
    for (steps, nodes, depth) in [none, main] {
        assert!(all.0 <= steps && all.1 <= nodes && all.2 <= depth);
    }
    for (switches, (max_steps, max_nodes, max_depth)) in
        [(Switches::ALL, all), (Switches::NONE, none)]
    {
        let tight = Limits {
            max_steps,
            max_depth,
            max_nodes,
        };
        let check = |limits| {
            let mut core = Core::new(tables, lib, limits, switches, true, None);
            run(&mut core).map_err(|code| code.fail(core.fault))
        };
        assert_eq!(check(tight), Ok(()));
        assert_eq!(
            check(Limits {
                max_steps: max_steps.saturating_sub(1),
                ..tight
            }),
            Err(Fail::Steps)
        );
        assert_eq!(
            check(Limits {
                max_nodes: max_nodes.saturating_sub(1),
                ..tight
            }),
            Err(Fail::Nodes)
        );
        assert_eq!(
            check(Limits {
                max_depth: max_depth.saturating_sub(1),
                ..tight
            }),
            Err(Fail::Depth)
        );
    }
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

fn exact_local(
    core: &Core<'_>,
    term: TermId,
    depth: u32,
    visit: &mut impl FnMut(TermId, u32) -> bool,
) -> bool {
    if !visit(term, depth) {
        return false;
    }
    let mut check = |child, d| exact_local(core, child, d, visit);
    let inner = depth.saturating_add(1);
    match core.node(term) {
        Node::BVar(idx) => idx == depth,
        Node::Lam(t, b) | Node::Pi(t, b) => check(t, depth) || check(b, inner),
        Node::Let(t, v, b) => check(t, depth) || check(v, depth) || check(b, inner),
        Node::App(f, x) => check(f, depth) || check(x, depth),
        Node::Proj { value, .. } => check(value, depth),
        _ => false,
    }
}

#[test]
fn local_dependencies_match_exhaustive_dag_walks() -> Made<()> {
    let lib = Library::new(Vec::new());
    for seed in 0..64 {
        let mut rng = Random::new(seed);
        let (mut tables, prop, _, _) = base_tables(BIG_LIMITS)?;
        let depth = rng.pick(&[0_u32, 1, 30, 31, 32, 63, 127])?;
        let mut terms = vec![prop];
        for idx in [0, 1, 30, 31, 32, 64, 129, depth, depth.saturating_add(1)] {
            terms.push(push_node(&mut tables, ExportNode::BVar(idx))?);
        }
        let shared = *terms.last().ok_or("shared")?;
        let nested = push_node(&mut tables, ExportNode::Lam(prop, shared))?;
        terms.push(push_node(&mut tables, ExportNode::App(shared, nested))?);
        for _ in 0..48 {
            let a = rng.pick(&terms)?;
            let b = rng.pick(&terms)?;
            let node = match rng.below(6) {
                0 => ExportNode::Lam(a, b),
                1 => ExportNode::Forall(a, b),
                2 => ExportNode::Let(a, rng.pick(&terms)?, b),
                3 => ExportNode::Proj(NameId(0), 0, a),
                4 => ExportNode::App(a, a),
                _ => ExportNode::App(a, b),
            };
            terms.push(push_node(&mut tables, node)?);
        }
        let mut roots = Vec::new();
        for mut term in terms {
            for _ in 0..depth {
                term = push_node(&mut tables, ExportNode::Lam(prop, term))?;
            }
            roots.push(term_of(&tables, term)?);
        }
        let core = Core::new(&tables, &lib, BIG_LIMITS, Switches::ALL, true, None);
        for term in roots {
            assert_eq!(
                inner_memo::uses_local(&core.heap, term),
                exact_local(&core, term, 0, &mut |_, _| true),
                "seed={seed} depth={depth} term={term:?}"
            );
        }
    }
    Ok(())
}

fn wrap_local(tables: &mut Tables, prop: ExportId, mut term: ExportId) -> Made<TermId> {
    for _ in 0..32 {
        term = push_node(tables, ExportNode::Lam(prop, term))?;
    }
    term_of(tables, term)
}

#[test]
fn wide_local_walks_match_exact_term_depth_sets() -> Made<()> {
    let lib = Library::new(Vec::new());
    for width in [2, 16] {
        for depth in [30, 31, 40] {
            let (mut tables, prop, ty, _) = base_tables(BIG_LIMITS)?;
            let inner = push_node(&mut tables, ExportNode::Lam(ty, prop))?;
            let combine = push_node(&mut tables, ExportNode::Lam(ty, inner))?;
            let leaf = push_node(&mut tables, ExportNode::BVar(33))?;
            let mut layer = vec![leaf; width];
            for _ in 0..depth {
                let mut right = layer.clone();
                right.rotate_left(3_usize.wrapping_rem(width));
                for (left, right) in layer.iter_mut().zip(right) {
                    let partial = push_node(&mut tables, ExportNode::App(combine, *left))?;
                    *left = push_node(&mut tables, ExportNode::App(partial, right))?;
                }
            }
            let tail = layer.into_iter().try_fold(prop, |acc, item| {
                push_node(&mut tables, ExportNode::App(acc, item))
            })?;
            let nested = push_node(&mut tables, ExportNode::Lam(prop, tail))?;
            let both = push_node(&mut tables, ExportNode::App(tail, nested))?;
            let absent = wrap_local(&mut tables, prop, tail)?;
            let present = wrap_local(&mut tables, prop, both)?;
            let core = Core::new(&tables, &lib, BIG_LIMITS, Switches::ALL, true, None);
            for (term, used) in [(absent, false), (present, true)] {
                let mut seen = BTreeSet::new();
                let model = exact_local(&core, term, 0, &mut |id, d| seen.insert((id, d)));
                assert_eq!(model, used);
                assert_eq!(
                    inner_memo::uses_local(&core.heap, term),
                    model,
                    "{width} {depth}"
                );
            }
        }
    }
    Ok(())
}

#[test]
fn colliding_local_keys_wrap_and_rehash_without_hiding_a_reference() -> Made<()> {
    let lib = Library::new(Vec::new());
    let (mut tables, prop, _, _) = base_tables(BIG_LIMITS)?;
    let mut tail = prop;
    let mut count = 0_usize;
    let mut roots = Vec::new();
    for _ in 0..65_536 {
        let index = if count == 129 { 32 } else { 33 };
        let leaf = push_node(&mut tables, ExportNode::BVar(index))?;
        let id = term_of(&tables, leaf)?;
        if hash1(pair(id.0.wrapping_add(1), 32)) & 255 != 255 {
            continue;
        }
        let shared = push_node(&mut tables, ExportNode::App(leaf, leaf))?;
        tail = push_node(&mut tables, ExportNode::App(tail, shared))?;
        count = count.saturating_add(1);
        if matches!(count, 64 | 65 | 129 | 130) {
            roots.push((wrap_local(&mut tables, prop, tail)?, index == 32));
        }
        if count == 130 {
            break;
        }
    }
    assert_eq!(count, 130);
    let core = Core::new(&tables, &lib, BIG_LIMITS, Switches::ALL, true, None);
    for (term, used) in roots {
        let mut seen = BTreeSet::new();
        let model = exact_local(&core, term, 0, &mut |id, d| seen.insert((id, d)));
        assert_eq!(model, used);
        assert_eq!(inner_memo::uses_local(&core.heap, term), model);
    }
    Ok(())
}

#[test]
fn shared_walk_growth_matches_unique_keys_and_fails_closed() -> Made<()> {
    let lib = Library::new(Vec::new());
    for diamonds in [63_usize, 64, 65, 128, 129, 257] {
        let (mut tables, prop, _, _) = base_tables(BIG_LIMITS)?;
        let mut tail = push_node(&mut tables, ExportNode::BVar(33))?;
        for _ in 0..diamonds {
            tail = push_node(&mut tables, ExportNode::App(tail, tail))?;
        }
        let term = wrap_local(&mut tables, prop, tail)?;
        let core = Core::new(&tables, &lib, BIG_LIMITS, Switches::ALL, true, None);
        let mut seen = BTreeSet::new();
        assert!(!exact_local(&core, term, 0, &mut |id, d| seen.insert((id, d))));
        let mut sizes = Vec::new();
        assert!(!inner_memo::uses_local_with(
            &core.heap,
            term,
            |words, n| {
                sizes.push(words.len().saturating_add(n));
                words.try_reserve_exact(n).ok()
            }
        ));
        let expected: Vec<_> = [256, 512, 1024]
            .into_iter()
            .filter(|&size| size < diamonds.saturating_mul(4))
            .collect();
        assert_eq!(sizes, expected);
        for fail in sizes {
            assert!(inner_memo::uses_local_with(&core.heap, term, |words, n| {
                let requested = if words.len().saturating_add(n) == fail {
                    usize::MAX
                } else {
                    n
                };
                words.try_reserve_exact(requested).ok()
            }));
        }
    }
    Ok(())
}

#[test]
fn shared_diamonds_and_exhausted_walks_preserve_local_dependencies() -> Made<()> {
    let lib = Library::new(Vec::new());
    let (mut tables, prop, _, _) = base_tables(BIG_LIMITS)?;
    let mut roots = Vec::new();
    for idx in [32, 33] {
        let mut diamond = push_node(&mut tables, ExportNode::BVar(idx))?;
        for _ in 0..24 {
            diamond = push_node(&mut tables, ExportNode::App(diamond, diamond))?;
        }
        let mut deep = push_node(&mut tables, ExportNode::BVar(idx))?;
        for _ in 0..65_536 {
            if idx == 33 {
                let _ = push_node(&mut tables, ExportNode::App(deep, deep))?;
            }
            deep = push_node(&mut tables, ExportNode::Proj(NameId(0), 0, deep))?;
        }
        for _ in 0..32 {
            diamond = push_node(&mut tables, ExportNode::Lam(prop, diamond))?;
            deep = push_node(&mut tables, ExportNode::Lam(prop, deep))?;
        }
        roots.push((
            term_of(&tables, diamond)?,
            term_of(&tables, deep)?,
            idx == 32,
        ));
    }
    let core = Core::new(&tables, &lib, BIG_LIMITS, Switches::ALL, true, None);
    for (diamond, deep, used) in roots {
        assert_eq!(inner_memo::uses_local(&core.heap, diamond), used);
        assert!(inner_memo::uses_local(&core.heap, deep));
        if !used {
            let mut peak = 0;
            assert!(inner_memo::uses_local_with(&core.heap, deep, |words, n| {
                peak = peak.max(words.len().saturating_add(n));
                words.try_reserve_exact(n).ok()
            }));
            assert_eq!(peak, 1 << 17);
        }
    }
    Ok(())
}

fn local_tail(
    tables: &mut Tables,
    prop: ExportId,
    ty: ExportId,
    n: u32,
    diamonds: u32,
) -> Made<Vec<(TermId, TermId)>> {
    let mut tail = push_node(tables, ExportNode::BVar(n.saturating_add(64)))?;
    let mut pi = ty;
    let inner = push_node(tables, ExportNode::Lam(ty, prop))?;
    let combine = push_node(tables, ExportNode::Lam(ty, inner))?;
    for _ in 0..diamonds {
        let left = push_node(tables, ExportNode::App(combine, tail))?;
        tail = push_node(tables, ExportNode::App(left, tail))?;
    }
    for _ in 0..n {
        tail = push_node(tables, ExportNode::Lam(prop, tail))?;
        pi = push_node(tables, ExportNode::Forall(prop, pi))?;
    }
    let mut wrappers = Vec::new();
    for _ in 0..4 {
        let dom = push_node(tables, ExportNode::Forall(prop, prop))?;
        let wrapper = push_node(tables, ExportNode::Lam(dom, tail))?;
        let goal = push_node(tables, ExportNode::Forall(dom, pi))?;
        wrappers.push((term_of(tables, wrapper)?, term_of(tables, goal)?));
    }
    Ok(wrappers)
}

#[test]
fn local_tail_cliffs() -> Made<()> {
    let lib = Library::new(Vec::new());
    for (n, diamonds, all, none, main) in [
        (
            2047,
            0,
            (2070, 4161, 3),
            (32_797, 16_450, 3),
            (2070, 4161, 3),
        ),
        (
            2048,
            0,
            (2071, 4163, 3),
            (32_813, 16_458, 3),
            (8215, 16_458, 3),
        ),
        (64, 9, (102, 197, 11), (35_817, 594, 12), (102, 197, 11)),
        (64, 10, (103, 197, 12), (70_633, 594, 13), (325, 588, 12)),
    ] {
        let (mut tables, prop, ty, _) = base_tables(BIG_LIMITS)?;
        let wrappers = local_tail(&mut tables, prop, ty, n, diamonds)?;
        let prop = term_of(&tables, prop)?;
        let run = |core: &mut Core<'_>| -> Res<()> {
            let value = core.eval(prop, &TOP)?;
            let mut scope = TOP;
            for _ in 0..64 {
                scope = core.heap.deepen(&scope, value)?;
            }
            for &(wrapper, goal) in &wrappers {
                let expected = core.eval(goal, &scope)?;
                let before = snap(core);
                let result = core.check_goal(wrapper, &scope, expected, false);
                assert_clean(core, before, "local tail");
                result?;
            }
            Ok(())
        };
        exact_cliffs(&tables, &lib, run, all, none, main);
        let mut core = Core::new(&tables, &lib, BIG_LIMITS, Switches::ALL, true, None);
        for _ in 0..2 {
            let before = core.steps;
            run(&mut core).map_err(|e| format!("{e:?}"))?;
            assert_eq!(core.steps.saturating_sub(before), all.0);
            let far = core.caches.far.iter().flatten();
            assert_eq!(far.clone().map(Far::held).sum::<usize>(), 1);
            assert!(far.map(Far::size).sum::<usize>() <= 33_556);
            core.reset();
            assert!(core.caches.far.iter().flatten().all(|m| m.held() == 0));
        }
    }
    Ok(())
}
