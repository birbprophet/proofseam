use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use super::super::fail::{Code, Fail, Res};
use super::super::library::Library;
use super::super::model::script::{LIMITS, Made, Random};
use super::super::state::{Core, Switches};
use super::super::tables::Tables;
use super::super::term::{Node, TermId};
use super::super::value::{Scope, Val};
use super::inner_memo::FITS_INNER_LIMIT;
use crate::expr::{ExportId, ExportNode};
use crate::level::{Level, LevelArena, LevelId};
use crate::limits::Limits;

const TOP: Scope = Scope::empty();
const TYPE_ONLY: Switches = Switches(1);
const VALUE_ONLY: Switches = Switches(1 << 7);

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
    let mut tables = Tables::new(limits, LIMITS.max_nodes);
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
    let two = tables.push_level(Level::Succ(one)).ok_or("two")?;
    let prop = push_node(&mut tables, ExportNode::Sort(zero))?;
    let ty0 = push_node(&mut tables, ExportNode::Sort(one))?;
    let ty1 = push_node(&mut tables, ExportNode::Sort(two))?;
    Ok((tables, prop, ty0, ty1))
}

fn build_pi_fork(tables: &mut Tables, prop: ExportId, depth: usize) -> Made<ExportId> {
    let mut prev = prop;
    for _ in 0..depth {
        let a = push_node(tables, ExportNode::Forall(prop, prev))?;
        let b = push_node(tables, ExportNode::Forall(a, prev))?;
        prev = b;
    }
    Ok(prev)
}

fn build_let_fork(
    tables: &mut Tables,
    ty: ExportId,
    leaf: ExportId,
    depth: usize,
) -> Made<ExportId> {
    let mut prev = leaf;
    for _ in 0..depth {
        let a = push_node(tables, ExportNode::Let(ty, leaf, prev))?;
        let b = push_node(tables, ExportNode::Let(ty, a, prev))?;
        prev = b;
    }
    Ok(prev)
}

fn build_pi_quad(tables: &mut Tables, prop: ExportId, n: usize) -> Made<ExportId> {
    let mut chain = Vec::with_capacity(n);
    let mut prev = prop;
    for _ in 0..n {
        let next = push_node(tables, ExportNode::Forall(prop, prev))?;
        chain.push(next);
        prev = next;
    }
    let mut cur = prop;
    for domain in chain {
        cur = push_node(tables, ExportNode::Forall(domain, cur))?;
    }
    Ok(cur)
}

fn build_let_quad(tables: &mut Tables, ty: ExportId, prop: ExportId, n: usize) -> Made<ExportId> {
    let mut chain = Vec::with_capacity(n);
    let mut prev = prop;
    for _ in 0..n {
        let next = push_node(tables, ExportNode::Let(ty, prop, prev))?;
        chain.push(next);
        prev = next;
    }
    let mut cur = prop;
    for val in chain {
        cur = push_node(tables, ExportNode::Let(ty, val, cur))?;
    }
    Ok(cur)
}

fn build_lam_body_quad(
    tables: &mut Tables,
    ty: ExportId,
    prop: ExportId,
    n: usize,
) -> Made<ExportId> {
    let mut lams = Vec::with_capacity(n);
    let mut tys = Vec::with_capacity(n);
    let mut prev_lam = push_node(tables, ExportNode::Lam(ty, prop))?;
    let mut prev_ty = push_node(tables, ExportNode::Forall(ty, ty))?;
    lams.push(prev_lam);
    tys.push(prev_ty);
    for _ in 1..n {
        prev_lam = push_node(tables, ExportNode::Lam(ty, prev_lam))?;
        prev_ty = push_node(tables, ExportNode::Forall(ty, prev_ty))?;
        lams.push(prev_lam);
        tys.push(prev_ty);
    }
    let mut cur = prop;
    for idx in (1..n).rev() {
        let Some(&lam) = lams.get(idx) else {
            return Err(String::from("lam idx"));
        };
        let Some(&want_ty) = tys.get(idx.wrapping_sub(1)) else {
            return Err(String::from("ty idx"));
        };
        let app = push_node(tables, ExportNode::App(lam, prop))?;
        cur = push_node(tables, ExportNode::Let(want_ty, app, cur))?;
    }
    Ok(cur)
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

fn level_tree_eq(
    left_arena: &LevelArena,
    left: LevelId,
    right_arena: &LevelArena,
    right: LevelId,
) -> bool {
    let mut stack = vec![(left, right)];
    let mut seen: Vec<(LevelId, LevelId)> = Vec::new();
    while let Some((a, b)) = stack.pop() {
        if seen.contains(&(a, b)) {
            continue;
        }
        seen.push((a, b));
        match (left_arena.get(a), right_arena.get(b)) {
            (Some(Level::Zero), Some(Level::Zero)) => {}
            (Some(Level::Param(p)), Some(Level::Param(q))) if p == q => {}
            (Some(Level::Succ(x)), Some(Level::Succ(y))) => stack.push((x, y)),
            (Some(Level::Max(x1, x2)), Some(Level::Max(y1, y2)))
            | (Some(Level::IMax(x1, x2)), Some(Level::IMax(y1, y2))) => {
                stack.push((x1, y1));
                stack.push((x2, y2));
            }
            _ => return false,
        }
    }
    true
}

fn term_shape_eq(left: &Core<'_>, a: TermId, right: &Core<'_>, b: TermId) -> bool {
    let mut stack = vec![(a, b)];
    let mut seen = Vec::new();
    while let Some((x, y)) = stack.pop() {
        if seen.contains(&(x, y)) {
            continue;
        }
        seen.push((x, y));
        match (left.node(x), right.node(y)) {
            (Node::BVar(i), Node::BVar(j)) if i == j => {}
            (Node::Sort(l1), Node::Sort(l2))
                if level_tree_eq(&left.levels, l1, &right.levels, l2) => {}
            (Node::App(f1, x1), Node::App(f2, x2))
            | (Node::Lam(f1, x1), Node::Lam(f2, x2))
            | (Node::Pi(f1, x1), Node::Pi(f2, x2)) => {
                stack.push((f1, f2));
                stack.push((x1, x2));
            }
            (Node::Let(t1, v1, b1), Node::Let(t2, v2, b2)) => {
                stack.push((t1, t2));
                stack.push((v1, v2));
                stack.push((b1, b2));
            }
            _ => return false,
        }
    }
    true
}

fn quote_pair_eq(left: &mut Core<'_>, a: Val, right: &mut Core<'_>, b: Val) -> Made<bool> {
    if let (Some(l1), Some(l2)) = (
        left.as_sort(a).map_err(|e| format!("{e:?}"))?,
        right.as_sort(b).map_err(|e| format!("{e:?}"))?,
    ) {
        return Ok(level_tree_eq(&left.levels, l1, &right.levels, l2));
    }
    let qa = left.quote(a).map_err(|e| format!("{e:?}"))?;
    let qb = right.quote(b).map_err(|e| format!("{e:?}"))?;
    Ok(term_shape_eq(left, qa, right, qb))
}

fn run_check(
    tables: &Tables,
    library: &Library,
    limits: Limits,
    switches: Switches,
    term: TermId,
    want: bool,
    label: &str,
) -> (Res<(Val, Val)>, u64) {
    let mut core = Core::new(tables, library, limits, switches, true, None);
    let before = snap(&core);
    let res = core.check(term, &TOP, want).map(|t| (t.ty, t.value));
    assert_clean(&core, before, label);
    (res, core.steps)
}

fn assert_parity(
    tables: &Tables,
    library: &Library,
    term: TermId,
    want: bool,
    label: &str,
) -> Made<(u64, u64)> {
    let mut core_all = Core::new(tables, library, LIMITS, Switches::ALL, true, None);
    let mut core_none = Core::new(tables, library, LIMITS, Switches::NONE, true, None);
    let before_all = snap(&core_all);
    let before_none = snap(&core_none);
    let res_all = core_all.check(term, &TOP, want);
    let res_none = core_none.check(term, &TOP, want);
    assert_clean(&core_all, before_all, label);
    assert_clean(&core_none, before_none, label);
    match (res_all, res_none) {
        (Ok(ta), Ok(tn)) => {
            assert!(
                core_all.steps <= core_none.steps,
                "{label}: all_steps={} > none_steps={}",
                core_all.steps,
                core_none.steps
            );
            assert!(
                quote_pair_eq(&mut core_all, ta.ty, &mut core_none, tn.ty)?,
                "{label}: type mismatch between ALL and NONE"
            );
            if want {
                assert!(
                    quote_pair_eq(&mut core_all, ta.value, &mut core_none, tn.value)?,
                    "{label}: value mismatch between ALL and NONE"
                );
            }
            for sw in [TYPE_ONLY, VALUE_ONLY] {
                let mut core_sw = Core::new(tables, library, LIMITS, sw, true, None);
                let before_sw = snap(&core_sw);
                let res_sw = core_sw
                    .check(term, &TOP, want)
                    .map_err(|e| format!("{e:?}"))?;
                assert_clean(&core_sw, before_sw, label);
                assert!(
                    quote_pair_eq(&mut core_sw, res_sw.ty, &mut core_none, tn.ty)?,
                    "{label}: type mismatch for {sw:?}"
                );
            }
            Ok((core_all.steps, core_none.steps))
        }
        (Err(ea), Err(en)) => {
            assert_eq!(ea, en, "{label}: error mismatch");
            Ok((core_all.steps, core_none.steps))
        }
        (ra, rn) => Err(format!("{label}: verdict mismatch: all={ra:?} none={rn:?}")),
    }
}

#[test]
fn exp_shared_pi_dag_is_linear_and_matches_none() -> Made<()> {
    let library = Library::new(Vec::new());
    let mut steps_by_k = Vec::new();
    for k in [1_usize, 2, 4, 6, 8, 10, 22, 100, 160] {
        let (mut tables, prop, _, _) = base_tables(LIMITS)?;
        let root = build_pi_fork(&mut tables, prop, k)?;
        let term = term_of(&tables, root)?;
        if k <= 10 {
            let (all_s, _) =
                assert_parity(&tables, &library, term, false, &format!("pi_fork_{k}"))?;
            steps_by_k.push((k, all_s));
            let _ = assert_parity(&tables, &library, term, true, &format!("pi_fork_w_{k}"))?;
        } else {
            let (res, steps) = run_check(
                &tables,
                &library,
                LIMITS,
                Switches::ALL,
                term,
                false,
                &format!("pi_fork_{k}"),
            );
            assert!(res.is_ok(), "pi_fork_{k} failed: {res:?}");
            steps_by_k.push((k, steps));
            let (res_w, _) = run_check(
                &tables,
                &library,
                LIMITS,
                Switches::ALL,
                term,
                true,
                &format!("pi_fork_w_{k}"),
            );
            assert!(res_w.is_ok(), "pi_fork_w_{k} failed: {res_w:?}");
        }
    }
    let s100 = steps_by_k
        .iter()
        .find(|&&(k, _)| k == 100)
        .map(|&(_, s)| s)
        .ok_or("missing 100")?;
    let s160 = steps_by_k
        .iter()
        .find(|&&(k, _)| k == 160)
        .map(|&(_, s)| s)
        .ok_or("missing 160")?;
    let s22 = steps_by_k
        .iter()
        .find(|&&(k, _)| k == 22)
        .map(|&(_, s)| s)
        .ok_or("missing 22")?;
    assert!(s22 < 2_000, "pi_fork_22 took {s22} steps");
    assert!(
        s160 <= s100.saturating_mul(2),
        "pi_fork superlinear: s100={s100} s160={s160}"
    );
    Ok(())
}

#[test]
fn exp_shared_let_dag_is_linear_and_matches_none() -> Made<()> {
    let library = Library::new(Vec::new());
    let mut steps_by_k = Vec::new();
    for k in [1_usize, 2, 4, 6, 8, 10, 22, 100, 160] {
        let (mut tables, prop, ty0, _) = base_tables(LIMITS)?;
        let root = build_let_fork(&mut tables, ty0, prop, k)?;
        let term = term_of(&tables, root)?;
        if k <= 10 {
            let (all_s, _) =
                assert_parity(&tables, &library, term, true, &format!("let_fork_t_{k}"))?;
            steps_by_k.push((k, all_s));
            let _ = assert_parity(&tables, &library, term, false, &format!("let_fork_f_{k}"))?;
        } else {
            let (res, steps) = run_check(
                &tables,
                &library,
                LIMITS,
                Switches::ALL,
                term,
                true,
                &format!("let_fork_t_{k}"),
            );
            assert!(res.is_ok(), "let_fork_t_{k} failed: {res:?}");
            steps_by_k.push((k, steps));
            let (res_f, _) = run_check(
                &tables,
                &library,
                LIMITS,
                Switches::ALL,
                term,
                false,
                &format!("let_fork_f_{k}"),
            );
            assert!(res_f.is_ok(), "let_fork_f_{k} failed: {res_f:?}");
        }
    }
    let s22 = steps_by_k
        .iter()
        .find(|&&(k, _)| k == 22)
        .map(|&(_, s)| s)
        .ok_or("missing 22")?;
    let s100 = steps_by_k
        .iter()
        .find(|&&(k, _)| k == 100)
        .map(|&(_, s)| s)
        .ok_or("missing 100")?;
    let s160 = steps_by_k
        .iter()
        .find(|&&(k, _)| k == 160)
        .map(|&(_, s)| s)
        .ok_or("missing 160")?;
    assert!(s22 < 2_000, "let_fork_22 took {s22} steps");
    assert!(
        s160 <= s100.saturating_mul(2),
        "let_fork superlinear: s100={s100} s160={s160}"
    );
    Ok(())
}

#[test]
fn quad_shared_pi_let_and_lam_body_dags_scale_linearly() -> Made<()> {
    let library = Library::new(Vec::new());
    let mut pi_steps = Vec::new();
    let mut let_steps = Vec::new();
    let mut lam_steps = Vec::new();
    for n in [128_usize, 256, 512] {
        let (mut pi_t, prop, _, _) = base_tables(LIMITS)?;
        let pi_root = build_pi_quad(&mut pi_t, prop, n)?;
        let pi_term = term_of(&pi_t, pi_root)?;
        let (res, steps) = run_check(
            &pi_t,
            &library,
            LIMITS,
            Switches::ALL,
            pi_term,
            false,
            &format!("pi_quad_{n}"),
        );
        assert!(res.is_ok(), "pi_quad_{n} failed: {res:?}");
        pi_steps.push(steps);

        let (mut let_t, prop, ty0, _) = base_tables(LIMITS)?;
        let let_root = build_let_quad(&mut let_t, ty0, prop, n)?;
        let let_term = term_of(&let_t, let_root)?;
        let (res, steps) = run_check(
            &let_t,
            &library,
            LIMITS,
            Switches::ALL,
            let_term,
            true,
            &format!("let_quad_{n}"),
        );
        assert!(res.is_ok(), "let_quad_{n} failed: {res:?}");
        let_steps.push(steps);

        if n <= 256 {
            let (mut lam_t, prop, ty0, _) = base_tables(LIMITS)?;
            let lam_root = build_lam_body_quad(&mut lam_t, ty0, prop, n)?;
            let lam_term = term_of(&lam_t, lam_root)?;
            let (res, steps) = run_check(
                &lam_t,
                &library,
                LIMITS,
                Switches::ALL,
                lam_term,
                false,
                &format!("lam_body_quad_{n}"),
            );
            assert!(res.is_ok(), "lam_body_quad_{n} failed: {res:?}");
            lam_steps.push(steps);
        }
    }
    let (Some(&pi_1), Some(&pi_2)) = (pi_steps.get(1), pi_steps.get(2)) else {
        return Err(String::from("pi_steps"));
    };
    let (Some(&let_1), Some(&let_2)) = (let_steps.get(1), let_steps.get(2)) else {
        return Err(String::from("let_steps"));
    };
    let (Some(&lam_0), Some(&lam_1)) = (lam_steps.first(), lam_steps.get(1)) else {
        return Err(String::from("lam_steps"));
    };
    assert!(
        pi_2 <= pi_1.saturating_mul(3),
        "pi_quad superlinear: {pi_steps:?}"
    );
    assert!(
        let_2 <= let_1.saturating_mul(3),
        "let_quad superlinear: {let_steps:?}"
    );
    assert!(
        lam_1 <= lam_0.saturating_mul(3),
        "lam_body_quad superlinear: {lam_steps:?}"
    );
    Ok(())
}

#[test]
fn deep_dependent_shared_binders_preserve_levels_and_parity() -> Made<()> {
    let library = Library::new(Vec::new());
    let (mut tables, _, ty0, ty1) = base_tables(LIMITS)?;
    let b150 = push_node(&mut tables, ExportNode::BVar(150))?;
    let b149 = push_node(&mut tables, ExportNode::BVar(149))?;
    let deep_pi_inner = push_node(&mut tables, ExportNode::Forall(b150, b149))?;
    let deep_pi_pair = push_node(
        &mut tables,
        ExportNode::Forall(deep_pi_inner, deep_pi_inner),
    )?;
    let mut cur = deep_pi_pair;
    for idx in 0..150_usize {
        let dom = if idx == 0 { ty0 } else { ty1 };
        cur = push_node(&mut tables, ExportNode::Forall(dom, cur))?;
    }
    let term = term_of(&tables, cur)?;
    let _ = assert_parity(&tables, &library, term, false, "deep_dependent_pi")?;

    let (mut tables_let, prop, ty0, ty1) = base_tables(LIMITS)?;
    let outer_bvar = push_node(&mut tables_let, ExportNode::BVar(149))?;
    let inner_let = push_node(
        &mut tables_let,
        ExportNode::Let(ty0, outer_bvar, outer_bvar),
    )?;
    let shared_use = push_node(&mut tables_let, ExportNode::Let(ty0, inner_let, inner_let))?;
    let mut cur_let = shared_use;
    for idx in 0..150_usize {
        cur_let = if idx == 0 {
            push_node(&mut tables_let, ExportNode::Let(ty1, ty0, cur_let))?
        } else {
            push_node(&mut tables_let, ExportNode::Let(ty0, prop, cur_let))?
        };
    }
    let let_term = term_of(&tables_let, cur_let)?;
    let _ = assert_parity(&tables_let, &library, let_term, true, "deep_dependent_let")?;

    let (mut tables_lam, prop, ty0, ty1) = base_tables(LIMITS)?;
    let far_bvar = push_node(&mut tables_lam, ExportNode::BVar(149))?;
    let inner_lam = push_node(&mut tables_lam, ExportNode::Lam(prop, far_bvar))?;
    let lam_use = push_node(&mut tables_lam, ExportNode::App(inner_lam, prop))?;
    let mut cur_lam = push_node(&mut tables_lam, ExportNode::Lam(prop, lam_use))?;
    for idx in 0..150_usize {
        let dom = if idx == 0 { ty1 } else { ty0 };
        cur_lam = push_node(&mut tables_lam, ExportNode::Lam(dom, cur_lam))?;
    }
    let lam_term = term_of(&tables_lam, cur_lam)?;
    let _ = assert_parity(&tables_lam, &library, lam_term, false, "deep_dependent_lam")?;
    Ok(())
}

#[test]
fn dependent_shadowing_and_capture_preserve_parity() -> Made<()> {
    let library = Library::new(Vec::new());
    let (mut tables, prop, ty0, ty1) = base_tables(LIMITS)?;
    let b0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let b1 = push_node(&mut tables, ExportNode::BVar(1))?;
    let b2 = push_node(&mut tables, ExportNode::BVar(2))?;
    let dep_inner = push_node(&mut tables, ExportNode::Forall(b0, b1))?;
    let branch_a = push_node(&mut tables, ExportNode::Let(ty0, prop, dep_inner))?;
    let prop_to_prop = push_node(&mut tables, ExportNode::Forall(prop, prop))?;
    let branch_b = push_node(&mut tables, ExportNode::Let(ty0, prop_to_prop, dep_inner))?;
    let shadowed_let = push_node(&mut tables, ExportNode::Let(ty0, prop, b0))?;
    let branch_pair = push_node(&mut tables, ExportNode::Forall(branch_a, branch_b))?;
    let outer_let = push_node(&mut tables, ExportNode::Let(ty0, b0, branch_pair))?;
    let outer_shadow = push_node(&mut tables, ExportNode::Forall(ty0, outer_let))?;
    let inner_b2 = push_node(&mut tables, ExportNode::Forall(b2, shadowed_let))?;
    let inner_b0 = push_node(&mut tables, ExportNode::Forall(b0, inner_b2))?;
    let inner_ty0 = push_node(&mut tables, ExportNode::Forall(ty0, inner_b0))?;
    let nested_shadow = push_node(&mut tables, ExportNode::Forall(ty1, inner_ty0))?;
    for (name, root) in [
        ("outer_shadow", outer_shadow),
        ("nested_shadow", nested_shadow),
    ] {
        let term = term_of(&tables, root)?;
        let _ = assert_parity(&tables, &library, term, true, name)?;
        let _ = assert_parity(&tables, &library, term, false, name)?;
    }
    Ok(())
}

#[test]
fn random_shared_binder_dags_match_none() -> Made<()> {
    let library = Library::new(Vec::new());
    for seed in 1_u64..=12 {
        let mut rng = Random::new(seed.wrapping_mul(0x9e37_79b9));
        let (mut tables, prop, ty0, ty1) = base_tables(LIMITS)?;
        let mut pool = vec![prop, ty0, ty1];
        for _ in 0..24_usize {
            let choice = rng.below(6);
            let a = rng.pick(&pool)?;
            let b = rng.pick(&pool)?;
            let next = match choice {
                0 | 1 => push_node(&mut tables, ExportNode::Forall(a, b))?,
                2 | 3 => {
                    let c = rng.pick(&pool)?;
                    push_node(&mut tables, ExportNode::Let(a, b, c))?
                }
                4 => push_node(&mut tables, ExportNode::Lam(a, b))?,
                _ => push_node(&mut tables, ExportNode::App(a, b))?,
            };
            pool.push(next);
        }
        for (idx, &root) in pool.iter().rev().take(6).enumerate() {
            let term = term_of(&tables, root)?;
            let label = format!("rand_{seed}_{idx}");
            let _ = assert_parity(&tables, &library, term, idx & 1 == 0, &label)?;
        }
    }
    Ok(())
}

#[test]
fn invalid_inner_binders_fail_closed_without_poisoning() -> Made<()> {
    let library = Library::new(Vec::new());
    let (mut tables, prop, ty0, _) = base_tables(LIMITS)?;
    let valid_pi = build_pi_fork(&mut tables, prop, 5)?;
    let lam_id = push_node(&mut tables, ExportNode::Lam(prop, prop))?;
    let bad_pi_dom = push_node(&mut tables, ExportNode::Forall(lam_id, valid_pi))?;
    let bad_pi_tail = push_node(&mut tables, ExportNode::Forall(prop, lam_id))?;
    let shared_bad_pi = push_node(&mut tables, ExportNode::Forall(bad_pi_dom, bad_pi_dom))?;
    let shared_bad_tail = push_node(&mut tables, ExportNode::Forall(prop, bad_pi_tail))?;
    let bad_let_ty = push_node(&mut tables, ExportNode::Let(lam_id, prop, prop))?;
    let bad_let_val = push_node(&mut tables, ExportNode::Let(prop, prop, prop))?;
    let bad_app = push_node(&mut tables, ExportNode::App(prop, prop))?;
    let bad_let_tail = push_node(&mut tables, ExportNode::Let(ty0, prop, bad_app))?;
    let valid_let = build_let_fork(&mut tables, ty0, prop, 5)?;
    let wrap_bad_let_ty = push_node(&mut tables, ExportNode::Let(ty0, valid_let, bad_let_ty))?;
    let wrap_bad_let_val = push_node(&mut tables, ExportNode::Let(ty0, valid_let, bad_let_val))?;
    let wrap_bad_let_tail = push_node(&mut tables, ExportNode::Let(ty0, valid_let, bad_let_tail))?;
    let bad_lam_dom = push_node(&mut tables, ExportNode::Lam(lam_id, prop))?;
    let bad_lam_body = push_node(&mut tables, ExportNode::Lam(prop, bad_app))?;
    let wrap_bad_lam_dom = push_node(&mut tables, ExportNode::Lam(prop, bad_lam_dom))?;
    let wrap_bad_lam_body = push_node(&mut tables, ExportNode::Lam(prop, bad_lam_body))?;
    let valid_lam = push_node(&mut tables, ExportNode::Lam(prop, prop))?;
    let valid_lam_outer = push_node(&mut tables, ExportNode::Lam(prop, valid_lam))?;

    let cases = [
        ("shared_bad_pi", shared_bad_pi, true),
        ("shared_bad_tail", shared_bad_tail, true),
        ("wrap_bad_let_ty", wrap_bad_let_ty, true),
        ("wrap_bad_let_val", wrap_bad_let_val, true),
        ("wrap_bad_let_tail", wrap_bad_let_tail, true),
        ("wrap_bad_lam_dom", wrap_bad_lam_dom, false),
        ("wrap_bad_lam_body", wrap_bad_lam_body, false),
    ];

    let mut core = Core::new(&tables, &library, LIMITS, Switches::ALL, true, None);
    let valid_pi_t = term_of(&tables, valid_pi)?;
    let valid_let_t = term_of(&tables, valid_let)?;
    let valid_lam_t = term_of(&tables, valid_lam_outer)?;
    assert!(core.check(valid_pi_t, &TOP, false).is_ok());
    assert!(core.check(valid_let_t, &TOP, true).is_ok());
    assert!(core.check(valid_lam_t, &TOP, false).is_ok());

    for (name, root, check_val) in cases {
        let term = term_of(&tables, root)?;
        let before = snap(&core);
        let first = core.check(term, &TOP, check_val);
        assert_clean(&core, before, name);
        let err = first.err().ok_or_else(|| format!("{name} accepted"))?;
        let mut oracle = Core::new(&tables, &library, LIMITS, Switches::NONE, true, None);
        let oracle_err = oracle
            .check(term, &TOP, check_val)
            .err()
            .ok_or_else(|| format!("{name} oracle accepted"))?;
        let mut fresh_all = Core::new(&tables, &library, LIMITS, Switches::ALL, true, None);
        let fresh_err = fresh_all
            .check(term, &TOP, check_val)
            .err()
            .ok_or_else(|| format!("{name} fresh_all accepted"))?;
        assert_eq!(fresh_err, oracle_err, "{name}: error mismatch vs NONE");
        assert_eq!(
            core::mem::discriminant(&err.fail(0)),
            core::mem::discriminant(&oracle_err.fail(0)),
            "{name}: fail kind mismatch"
        );
        let second = core.check(term, &TOP, check_val);
        assert_clean(&core, before, name);
        assert_eq!(second.err(), Some(err), "{name}: repeat error mismatch");
        assert!(core.check(valid_pi_t, &TOP, false).is_ok());
        assert!(core.check(valid_let_t, &TOP, true).is_ok());
        assert!(core.check(valid_lam_t, &TOP, false).is_ok());
    }

    let mut pending_core = Core::new(&tables, &library, LIMITS, Switches::ALL, true, None);
    let held_before = pending_core.caches.held();
    pending_core.caches.begin_pending();
    let _ = pending_core
        .check(valid_pi_t, &TOP, false)
        .map_err(|e| format!("{e:?}"))?;
    let _ = pending_core
        .check(valid_let_t, &TOP, true)
        .map_err(|e| format!("{e:?}"))?;
    let _ = pending_core
        .check(valid_lam_t, &TOP, false)
        .map_err(|e| format!("{e:?}"))?;
    pending_core.caches.end_pending();
    assert_eq!(pending_core.caches.held(), held_before);
    Ok(())
}

#[test]
fn tight_step_and_node_budgets_never_leak_vars() -> Made<()> {
    let library = Library::new(Vec::new());
    let (mut pi_t, prop, ty0, _) = base_tables(LIMITS)?;
    let pi_root = build_pi_fork(&mut pi_t, prop, 8)?;
    let pi_term = term_of(&pi_t, pi_root)?;
    let let_root = build_let_fork(&mut pi_t, ty0, prop, 8)?;
    let let_term = term_of(&pi_t, let_root)?;
    let lam_root = build_lam_body_quad(&mut pi_t, ty0, prop, 8)?;
    let lam_term = term_of(&pi_t, lam_root)?;

    for (name, term, want) in [
        ("pi_fork_8", pi_term, false),
        ("let_fork_8", let_term, true),
        ("lam_quad_8", lam_term, false),
    ] {
        let (ok_res, exact_steps) =
            run_check(&pi_t, &library, LIMITS, Switches::ALL, term, want, name);
        assert!(ok_res.is_ok(), "{name} failed: {ok_res:?}");
        for budget in 1..exact_steps {
            let tight = Limits {
                max_steps: budget,
                ..LIMITS
            };
            let (res, _) = run_check(&pi_t, &library, tight, Switches::ALL, term, want, name);
            assert_eq!(res.err(), Some(Code::STEPS), "{name} budget {budget}");
        }
        let exact = Limits {
            max_steps: exact_steps,
            ..LIMITS
        };
        let (res, _) = run_check(&pi_t, &library, exact, Switches::ALL, term, want, name);
        assert!(res.is_ok(), "{name} failed at exact budget {exact_steps}");

        for nodes in [4_u32, 8, 12, 16, 24, 32, 48] {
            let tight = Limits {
                max_nodes: nodes,
                ..LIMITS
            };
            let (res, _) = run_check(&pi_t, &library, tight, Switches::ALL, term, want, name);
            if let Err(code) = res {
                assert_eq!(
                    code,
                    Code::from(Fail::Nodes),
                    "{name} nodes={nodes} unexpected err"
                );
            }
        }
    }
    Ok(())
}

fn min_limit(
    tables: &Tables,
    library: &Library,
    term: TermId,
    want: bool,
    switches: Switches,
    hi: u64,
    set: impl Fn(Limits, u64) -> Limits,
) -> Option<u64> {
    let base = Limits {
        max_steps: 100_000,
        max_depth: 400,
        max_nodes: 1 << 16,
    };
    let check_at = |val: u64| {
        let mut core = Core::new(tables, library, set(base, val), switches, true, None);
        let before = snap(&core);
        let ok = core.check(term, &TOP, want).is_ok();
        assert_clean(&core, before, "min_limit");
        ok
    };
    if !check_at(hi) {
        return None;
    }
    let (mut lo, mut high) = (1_u64, hi);
    while lo < high {
        let mid = lo.wrapping_add(high.wrapping_sub(lo).wrapping_shr(1));
        if check_at(mid) {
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
    want: bool,
    label: &str,
) -> Made<()> {
    let limits: [(&str, u64, LimitSetter); 3] = [
        ("steps", 100_000_u64, |l: Limits, v: u64| Limits {
            max_steps: v,
            ..l
        }),
        ("depth", 400_u64, |l: Limits, v: u64| Limits {
            max_depth: u32::try_from(v).unwrap_or(u32::MAX),
            ..l
        }),
        ("nodes", (1_u64 << 16), |l: Limits, v: u64| Limits {
            max_nodes: u32::try_from(v).unwrap_or(u32::MAX),
            ..l
        }),
    ];
    for (axis, hi, set) in limits {
        let Some(base_min) = min_limit(tables, library, term, want, Switches::NONE, hi, set) else {
            continue;
        };
        let head_min = min_limit(tables, library, term, want, Switches::ALL, hi, set)
            .ok_or_else(|| format!("{label}: ALL failed where NONE succeeded on {axis}"))?;
        assert!(
            head_min <= base_min,
            "{label}: {axis} regression head_min={head_min} > base_min={base_min}"
        );
        let tight = set(
            Limits {
                max_steps: 100_000,
                max_depth: 400,
                max_nodes: 1 << 16,
            },
            base_min,
        );
        let (res, _) = run_check(tables, library, tight, Switches::ALL, term, want, label);
        assert!(
            res.is_ok(),
            "{label}: ALL rejected at NONE's exact {axis}={base_min}: {res:?}"
        );
    }
    Ok(())
}

#[test]
fn budget_boundaries_never_regress_on_repros_or_random_dags() -> Made<()> {
    let library = Library::new(Vec::new());

    let (mut t1, prop, ty0, _) = base_tables(LIMITS)?;
    let b1 = push_node(&mut t1, ExportNode::BVar(1))?;
    let lam3 = push_node(&mut t1, ExportNode::Lam(ty0, b1))?;
    let lam4 = push_node(&mut t1, ExportNode::Lam(ty0, lam3))?;
    let _lam5 = push_node(&mut t1, ExportNode::Lam(prop, lam3))?;
    let app6 = push_node(&mut t1, ExportNode::App(lam4, prop))?;
    let app7 = push_node(&mut t1, ExportNode::App(app6, prop))?;
    let r1 = term_of(&t1, app7)?;
    assert_budget_monotone(&t1, &library, r1, false, "repro_lam_nodes")?;
    let (res_r1, _) = run_check(
        &t1,
        &library,
        Limits {
            max_nodes: 10,
            max_steps: 1_000_000,
            max_depth: 400,
        },
        Switches::ALL,
        r1,
        false,
        "repro_lam_nodes_10",
    );
    assert!(
        res_r1.is_ok(),
        "repro_lam_nodes failed at max_nodes=10: {res_r1:?}"
    );

    let (mut t2, prop, ty0, _) = base_tables(LIMITS)?;
    let lam2 = push_node(&mut t2, ExportNode::Lam(ty0, prop))?;
    let app3 = push_node(&mut t2, ExportNode::App(lam2, prop))?;
    let pi4 = push_node(&mut t2, ExportNode::Forall(prop, prop))?;
    let let5 = push_node(&mut t2, ExportNode::Let(ty0, pi4, app3))?;
    let let6 = push_node(&mut t2, ExportNode::Let(ty0, pi4, let5))?;
    let let7 = push_node(&mut t2, ExportNode::Let(ty0, app3, let5))?;
    let let8 = push_node(&mut t2, ExportNode::Let(ty0, let7, prop))?;
    let pi9 = push_node(&mut t2, ExportNode::Forall(let6, let8))?;
    let r2 = term_of(&t2, pi9)?;
    assert_budget_monotone(&t2, &library, r2, false, "repro_let_steps")?;
    let (res_r2, _) = run_check(
        &t2,
        &library,
        Limits {
            max_nodes: 10_000,
            max_steps: 21,
            max_depth: 400,
        },
        Switches::ALL,
        r2,
        false,
        "repro_let_steps_21",
    );
    assert!(
        res_r2.is_ok(),
        "repro_let_steps failed at max_steps=21: {res_r2:?}"
    );

    let (mut t3, prop, ty0, _) = base_tables(LIMITS)?;
    let lam2 = push_node(&mut t3, ExportNode::Lam(ty0, prop))?;
    let app3 = push_node(&mut t3, ExportNode::App(lam2, prop))?;
    let let4 = push_node(&mut t3, ExportNode::Let(ty0, prop, app3))?;
    let let5 = push_node(&mut t3, ExportNode::Let(ty0, prop, let4))?;
    let let6 = push_node(&mut t3, ExportNode::Let(ty0, prop, let5))?;
    let let7 = push_node(&mut t3, ExportNode::Let(ty0, app3, let5))?;
    let let8 = push_node(&mut t3, ExportNode::Let(ty0, let7, prop))?;
    let pi9 = push_node(&mut t3, ExportNode::Forall(let6, let8))?;
    let r3 = term_of(&t3, pi9)?;
    assert_budget_monotone(&t3, &library, r3, false, "repro_let_depth")?;
    let (res_r3, _) = run_check(
        &t3,
        &library,
        Limits {
            max_nodes: 1_000,
            max_steps: 1_000_000,
            max_depth: 4,
        },
        Switches::ALL,
        r3,
        false,
        "repro_let_depth_4",
    );
    assert!(
        res_r3.is_ok(),
        "repro_let_depth failed at max_depth=4: {res_r3:?}"
    );
    Ok(())
}

#[test]
fn random_transition_dags_never_regress_tight_budgets() -> Made<()> {
    let library = Library::new(Vec::new());
    for seed in 1_u64..=16 {
        let mut rng = Random::new(seed.wrapping_mul(0xa076_1d64_78bd_642f));
        let (mut tables, prop, ty0, ty1) = base_tables(LIMITS)?;
        let lam_tp = push_node(&mut tables, ExportNode::Lam(ty0, prop))?;
        let app_ok = push_node(&mut tables, ExportNode::App(lam_tp, prop))?;
        let mut types = vec![prop, ty0, ty1, app_ok];
        let mut terms = vec![prop, ty0, app_ok];
        for _ in 0..16_usize {
            match rng.below(5) {
                0 => {
                    let a = rng.pick(&types)?;
                    let b = rng.pick(&types)?;
                    let node = push_node(&mut tables, ExportNode::Forall(a, b))?;
                    types.push(node);
                }
                1 => {
                    let a = rng.pick(&types)?;
                    let b = rng.pick(&terms)?;
                    let node = push_node(&mut tables, ExportNode::Let(ty0, a, b))?;
                    terms.push(node);
                    types.push(node);
                }
                2 => {
                    let a = rng.pick(&types)?;
                    let b = rng.pick(&terms)?;
                    let node = push_node(&mut tables, ExportNode::Lam(a, b))?;
                    terms.push(node);
                }
                3 => {
                    let a = rng.pick(&types)?;
                    let b = rng.pick(&types)?;
                    let node = push_node(&mut tables, ExportNode::Let(ty0, b, a))?;
                    let wrap = push_node(&mut tables, ExportNode::Forall(node, b))?;
                    types.push(wrap);
                }
                _ => {
                    let body = rng.pick(&terms)?;
                    let v = rng.pick(&types)?;
                    let inner = push_node(&mut tables, ExportNode::Let(ty0, v, body))?;
                    let left = push_node(&mut tables, ExportNode::Let(ty0, prop, inner))?;
                    let right = push_node(&mut tables, ExportNode::Let(ty0, app_ok, inner))?;
                    let use_right = push_node(&mut tables, ExportNode::Let(ty0, right, prop))?;
                    let root = push_node(&mut tables, ExportNode::Forall(left, use_right))?;
                    types.push(root);
                }
            }
        }
        for (idx, &root) in types.iter().rev().take(3).enumerate() {
            let term = term_of(&tables, root)?;
            let label = format!("budget_rand_{seed}_{idx}");
            assert_budget_monotone(&tables, &library, term, idx & 1 == 1, &label)?;
        }
    }
    Ok(())
}

const BIG_LIMITS: Limits = Limits {
    max_steps: 20_000_000,
    max_depth: 16_384,
    max_nodes: 1 << 22,
};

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

#[test]
fn inner_lam_body_memo_guards_none_pending_and_capacity() -> Made<()> {
    let library = Library::new(Vec::new());
    let (mut tables, prop, ty0, _) = base_tables(BIG_LIMITS)?;
    let root = build_lam_body_quad(&mut tables, ty0, prop, 32)?;
    let term = term_of(&tables, root)?;

    let mut none_core = Core::new(&tables, &library, BIG_LIMITS, Switches::NONE, true, None);
    assert!(none_core.check(term, &TOP, false).is_ok());
    assert_eq!(none_core.caches.bodies.held(), 0);
    assert_eq!(none_core.caches.fits.held(), 0);

    let mut pending_core = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
    let fits_before = pending_core.caches.fits.held();
    let bodies_before = pending_core.caches.bodies.held();
    pending_core.caches.begin_pending();
    assert!(pending_core.check(term, &TOP, false).is_ok());
    pending_core.caches.end_pending();
    assert_eq!(pending_core.caches.fits.held(), fits_before);
    assert_eq!(pending_core.caches.bodies.held(), bodies_before);

    let mut cap_bodies = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
    let sentinel = 0x5a5a_0002_u64;
    cap_bodies.caches.bodies.set(sentinel, 1);
    let mut seq = 0x2000_0001_u64;
    while cap_bodies.caches.bodies.size() < FITS_INNER_LIMIT {
        cap_bodies.caches.bodies.set(seq, 1);
        seq = seq.wrapping_add(1);
    }
    assert!(cap_bodies.check(term, &TOP, false).is_ok());
    assert_eq!(
        cap_bodies.caches.bodies.get(sentinel),
        Some(1),
        "inner body memo writes must never trigger Memo::clear()"
    );
    assert_eq!(
        cap_bodies.caches.fits.held(),
        0,
        "inner body memo writes must never touch caches.fits"
    );

    let mut cap_fits = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
    cap_fits.caches.fits.set(sentinel, 1);
    let mut fseq = 0x3000_0001_u64;
    while cap_fits.caches.fits.size() < FITS_INNER_LIMIT {
        cap_fits.caches.fits.set(fseq, 1);
        fseq = fseq.wrapping_add(1);
    }
    assert!(cap_fits.check(term, &TOP, false).is_ok());
    assert_eq!(cap_fits.caches.fits.get(sentinel), Some(1));
    assert!(
        cap_fits.caches.bodies.held() > 0,
        "saturated fits must never suppress caches.bodies"
    );
    Ok(())
}

#[test]
fn bodies_capacity_never_suppresses_fits_goal_cache() -> Made<()> {
    let library = Library::new(Vec::new());
    let (mut tables, prop, ty0, _) = base_tables(BIG_LIMITS)?;
    let mut g_lam = push_node(&mut tables, ExportNode::Lam(prop, prop))?;
    let mut g_pi = push_node(&mut tables, ExportNode::Forall(prop, ty0))?;
    for _ in 1..32_usize {
        g_lam = push_node(&mut tables, ExportNode::Lam(prop, g_lam))?;
        g_pi = push_node(&mut tables, ExportNode::Forall(prop, g_pi))?;
    }
    let mut root = prop;
    for j in 0..2_usize {
        let dom = if j & 1 == 0 { prop } else { ty0 };
        let w_lam = push_node(&mut tables, ExportNode::Lam(dom, g_lam))?;
        let w_pi = push_node(&mut tables, ExportNode::Forall(dom, g_pi))?;
        root = push_node(&mut tables, ExportNode::Let(w_pi, w_lam, root))?;
    }
    for iter in 0..257_usize {
        let mut l = push_node(&mut tables, ExportNode::Lam(prop, prop))?;
        let mut ty = push_node(&mut tables, ExportNode::Forall(prop, ty0))?;
        for step in 1..257_usize {
            let dom = if step <= 9 && (iter >> step.wrapping_sub(1)) & 1 != 0 {
                ty0
            } else {
                prop
            };
            l = push_node(&mut tables, ExportNode::Lam(dom, l))?;
            ty = push_node(&mut tables, ExportNode::Forall(dom, ty))?;
            let _shared_ref = push_node(&mut tables, ExportNode::Lam(ty0, l))?;
        }
        let wrap = push_node(&mut tables, ExportNode::Lam(ty0, l))?;
        let app = push_node(&mut tables, ExportNode::App(wrap, prop))?;
        root = push_node(&mut tables, ExportNode::Let(ty, app, root))?;
    }
    let term = term_of(&tables, root)?;
    let mut core_all = Core::new(&tables, &library, BIG_LIMITS, Switches::ALL, true, None);
    let mut core_none = Core::new(&tables, &library, BIG_LIMITS, Switches::NONE, true, None);
    assert!(core_all.check(term, &TOP, false).is_ok());
    assert!(core_none.check(term, &TOP, false).is_ok());
    assert!(
        core_all.caches.bodies.held() > 65_000,
        "expected bodies to saturate past 65,000 entries, got {}",
        core_all.caches.bodies.held()
    );
    assert!(
        core_all.caches.fits.held() > 0,
        "expected fits goal cache to remain populated independently of bodies"
    );
    assert!(
        core_all.steps <= core_none.steps,
        "all_steps={} > none_steps={}",
        core_all.steps,
        core_none.steps
    );
    let tight = Limits {
        max_steps: core_none.steps,
        max_nodes: BIG_LIMITS.max_nodes,
        max_depth: BIG_LIMITS.max_depth,
    };
    let (res_tight, tight_steps) = run_check(
        &tables,
        &library,
        tight,
        Switches::ALL,
        term,
        false,
        "astra_257x257",
    );
    assert!(
        res_tight.is_ok(),
        "rejected at NONE step budget {}: {res_tight:?}",
        core_none.steps
    );
    assert!(tight_steps <= core_none.steps);
    Ok(())
}

fn assert_budget_monotone_strict(
    tables: &Tables,
    library: &Library,
    term: TermId,
    want: bool,
    label: &str,
) -> Made<()> {
    let hi_steps = 250_000_u64;
    let base = Limits {
        max_steps: hi_steps,
        max_depth: 400,
        max_nodes: 1 << 16,
    };
    let min_at = |switches: Switches, hi: u64, set: LimitSetter| -> Option<u64> {
        let check_at = |val: u64| {
            let mut core = Core::new(tables, library, set(base, val), switches, true, None);
            let before = snap(&core);
            let ok = core.check(term, &TOP, want).is_ok();
            assert_clean(&core, before, label);
            ok
        };
        if !check_at(hi) {
            return None;
        }
        let (mut lo, mut high) = (1_u64, hi);
        while lo < high {
            let mid = lo.wrapping_add(high.wrapping_sub(lo).wrapping_shr(1));
            if check_at(mid) {
                high = mid;
            } else {
                lo = mid.saturating_add(1);
            }
        }
        Some(lo)
    };
    let limits: [(&str, u64, LimitSetter); 3] = [
        ("steps", hi_steps, |l: Limits, v: u64| Limits {
            max_steps: v,
            ..l
        }),
        ("depth", 400_u64, |l: Limits, v: u64| Limits {
            max_depth: u32::try_from(v).unwrap_or(u32::MAX),
            ..l
        }),
        ("nodes", (1_u64 << 16), |l: Limits, v: u64| Limits {
            max_nodes: u32::try_from(v).unwrap_or(u32::MAX),
            ..l
        }),
    ];
    for (axis, hi, set) in limits {
        let base_min = min_at(Switches::NONE, hi, set)
            .ok_or_else(|| format!("{label}: NONE unexpectedly failed on {axis}"))?;
        let head_min = min_at(Switches::ALL, hi, set)
            .ok_or_else(|| format!("{label}: ALL failed where NONE succeeded on {axis}"))?;
        assert!(
            head_min <= base_min,
            "{label}: {axis} regression head_min={head_min} > base_min={base_min}"
        );
        let (res, _) = run_check(
            tables,
            library,
            set(base, base_min),
            Switches::ALL,
            term,
            want,
            label,
        );
        assert!(
            res.is_ok(),
            "{label}: ALL rejected at NONE's exact {axis}={base_min}: {res:?}"
        );
    }
    Ok(())
}

#[test]
fn nested_lam_tight_budgets_never_regress_across_sizes() -> Made<()> {
    let library = Library::new(Vec::new());
    for n in [2_usize, 3, 4, 8, 16, 32, 64] {
        let (mut tc, prop_c, ty0_c, _) = base_tables(LIMITS)?;
        let closed_root = build_lam_body_quad(&mut tc, ty0_c, prop_c, n)?;
        let closed_term = term_of(&tc, closed_root)?;
        assert_budget_monotone_strict(&tc, &library, closed_term, false, &format!("lam_c_{n}"))?;

        let (mut ts, prop_s, ty0_s, _) = base_tables(LIMITS)?;
        let mut chain = prop_s;
        for _ in 0..n {
            chain = push_node(&mut ts, ExportNode::Lam(ty0_s, chain))?;
        }
        let unshared = term_of(&ts, chain)?;
        assert_budget_monotone_strict(&ts, &library, unshared, false, &format!("lam_u_{n}"))?;

        for fv in [1_usize, 2, 3] {
            let (mut to, prop_o, ty0_o, _) = base_tables(LIMITS)?;
            let mut inner = prop_o;
            for slot in (0..fv).rev() {
                let idx = slot.saturating_mul(2).saturating_add(1);
                let bv = push_node(
                    &mut to,
                    ExportNode::BVar(u32::try_from(idx).unwrap_or(u32::MAX)),
                )?;
                inner = push_node(&mut to, ExportNode::Forall(bv, inner))?;
            }
            let mut lam = push_node(&mut to, ExportNode::Lam(prop_o, inner))?;
            let mut ty = push_node(&mut to, ExportNode::Forall(prop_o, ty0_o))?;
            let mut cur = prop_o;
            for _ in 1..n {
                lam = push_node(&mut to, ExportNode::Lam(prop_o, lam))?;
                ty = push_node(&mut to, ExportNode::Forall(prop_o, ty))?;
                let mut wrapped = lam;
                for _ in 0..fv {
                    wrapped = push_node(&mut to, ExportNode::Let(ty0_o, prop_o, wrapped))?;
                }
                cur = push_node(&mut to, ExportNode::Let(ty, wrapped, cur))?;
            }
            let term = term_of(&to, cur)?;
            assert_budget_monotone_strict(&to, &library, term, false, &format!("lam_o_{fv}_{n}"))?;
        }
    }
    Ok(())
}

#[test]
fn random_shared_lam_dags_match_none_and_budgets() -> Made<()> {
    let library = Library::new(Vec::new());
    for seed in 1_u64..=12 {
        let mut rng = Random::new(seed.wrapping_mul(0xd6e8_feb8_6659_fd93));
        let (mut tables, prop, ty0, _) = base_tables(LIMITS)?;
        let b0 = push_node(&mut tables, ExportNode::BVar(0))?;
        let mut lams = vec![
            (
                push_node(&mut tables, ExportNode::Lam(ty0, prop))?,
                push_node(&mut tables, ExportNode::Forall(ty0, ty0))?,
            ),
            (
                push_node(&mut tables, ExportNode::Lam(prop, prop))?,
                push_node(&mut tables, ExportNode::Forall(prop, ty0))?,
            ),
        ];
        for _ in 0..12_usize {
            let (body, body_ty) = match rng.below(3) {
                0 => {
                    let at = rng.below(lams.len());
                    lams.get(at).copied().ok_or("pick lam")?
                }
                1 => (
                    push_node(&mut tables, ExportNode::Lam(ty0, b0))?,
                    push_node(&mut tables, ExportNode::Forall(ty0, ty0))?,
                ),
                _ => (
                    push_node(&mut tables, ExportNode::Lam(prop, prop))?,
                    push_node(&mut tables, ExportNode::Forall(prop, ty0))?,
                ),
            };
            let dom = if rng.below(2) == 0 { prop } else { ty0 };
            let next = push_node(&mut tables, ExportNode::Lam(dom, body))?;
            let next_ty = push_node(&mut tables, ExportNode::Forall(dom, body_ty))?;
            lams.push((next, next_ty));
        }
        let mut root = prop;
        for _ in 0..8_usize {
            let at = rng.below(lams.len());
            let (lam, lam_ty) = lams.get(at).copied().ok_or("pick root lam")?;
            let w_lam = push_node(&mut tables, ExportNode::Lam(ty0, lam))?;
            let app = push_node(&mut tables, ExportNode::App(w_lam, prop))?;
            root = push_node(&mut tables, ExportNode::Let(lam_ty, app, root))?;
        }
        let root_term = term_of(&tables, root)?;
        let label = format!("rand_lam_{seed}");
        let mut core_all = Core::new(&tables, &library, LIMITS, Switches::ALL, true, None);
        let mut core_none = Core::new(&tables, &library, LIMITS, Switches::NONE, true, None);
        let ra = core_all.check(root_term, &TOP, false);
        let rn = core_none.check(root_term, &TOP, false);
        assert!(ra.is_ok(), "{label}: ALL rejected valid DAG: {ra:?}");
        assert!(rn.is_ok(), "{label}: NONE rejected valid DAG: {rn:?}");
        assert!(
            core_all.caches.bodies.held() > 0,
            "{label}: expected body cache population on shared DAG"
        );
        assert!(
            core_all.steps <= core_none.steps,
            "{label}: all_steps={} > none_steps={}",
            core_all.steps,
            core_none.steps
        );
        assert_budget_monotone_strict(&tables, &library, root_term, false, &label)?;
    }
    Ok(())
}
