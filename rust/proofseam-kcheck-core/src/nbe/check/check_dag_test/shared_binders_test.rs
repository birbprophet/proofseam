use alloc::string::String;
use alloc::vec::Vec;
use alloc::{format, vec};

use super::super::super::library::Library;
use super::super::super::model::script::{LIMITS, Made, Random};
use super::super::super::state::Switches;
use super::super::super::tables::Tables;
use super::{
    assert_parity, base_tables, build_lam_body_quad, build_let_fork, build_pi_fork, push_node,
    run_check, term_of,
};
use crate::expr::{ExportId, ExportNode};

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
