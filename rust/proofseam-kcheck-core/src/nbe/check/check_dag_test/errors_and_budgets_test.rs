use alloc::vec::Vec;
use alloc::{format, vec};

use super::super::super::fail::{Code, Fail};
use super::super::super::library::Library;
use super::super::super::model::script::{LIMITS, Made, Random};
use super::super::super::state::{Core, Switches};
use super::super::super::tables::Tables;
use super::super::super::term::TermId;
use super::{
    LimitSetter, TOP, assert_clean, base_tables, build_lam_body_quad, build_let_fork, build_pi_fork,
    min_limit, push_node, run_check, snap, term_of,
};
use crate::expr::ExportNode;
use crate::limits::Limits;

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
