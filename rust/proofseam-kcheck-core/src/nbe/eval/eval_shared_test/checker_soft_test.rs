use alloc::format;
use alloc::string::String;
use alloc::vec;

use super::super::super::library::Library;
use super::super::super::model::script::{LIMITS, Made};
use super::super::super::state::Switches;
use super::super::super::tables::Tables;
use super::super::super::term::TermId;
use super::super::super::value::{Scope, Val};
use super::super::super::{Checker, Entry};
use super::helpers_test::{CheckerFixture, expr_of, header, pair_decls};
use super::{bind_locals, make_core, push_node, setup_base, term_of};
use crate::env::{Declaration, ReducibilityHint};
use crate::expr::{ExportId, ExportNode};
use crate::level::Level;
use crate::policy::AxiomPolicy;

type ErrKind = Option<core::mem::Discriminant<crate::error::KernelError>>;

fn build_checker_fixture(is_proj: bool) -> Made<CheckerFixture> {
    let mut tables = Tables::new(LIMITS, LIMITS.max_nodes);
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
    let sort0 = push_node(&mut tables, ExportNode::Sort(zero))?;
    let sort1 = push_node(&mut tables, ExportNode::Sort(one))?;
    let elem = tables.intern_name("Elem").ok_or("Elem")?;
    let seed = tables.intern_name("seed").ok_or("seed")?;
    let comb = tables.intern_name("comb").ok_or("comb")?;
    let pair_name = tables.intern_name("Pair").ok_or("Pair")?;
    let lhs_name = tables.intern_name("lhs").ok_or("lhs")?;
    let ok_name = tables.intern_name("ok").ok_or("ok")?;
    let bad_conv_name = tables.intern_name("bad_conv").ok_or("bad_conv")?;
    let bad_ty_name = tables.intern_name("bad_ty").ok_or("bad_ty")?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;

    let elem_c = push_node(&mut tables, ExportNode::Const(elem, empty))?;
    let seed_c = push_node(&mut tables, ExportNode::Const(seed, empty))?;
    let pair_c = push_node(&mut tables, ExportNode::Const(pair_name, empty))?;
    let pair_list = pair_decls(&mut tables, elem_c)?;
    let comb_ret = if is_proj { pair_c } else { elem_c };
    let pi2 = push_node(&mut tables, ExportNode::Forall(elem_c, comb_ret))?;
    let comb_ty = push_node(&mut tables, ExportNode::Forall(elem_c, pi2))?;
    let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
    let build_side = |tables: &mut Tables, free_var: u32, alter: bool| -> Made<ExportId> {
        let mut cur = push_node(tables, ExportNode::BVar(free_var))?;
        for step in 0..8_usize {
            let a = push_node(tables, ExportNode::App(f, cur))?;
            let b = push_node(tables, ExportNode::App(a, cur))?;
            cur = if is_proj {
                let idx = u32::from(alter && step == 0);
                push_node(tables, ExportNode::Proj(pair_name, idx, b))?
            } else {
                let bv0 = push_node(tables, ExportNode::BVar(0))?;
                let inner = if alter && step == 0 {
                    push_node(tables, ExportNode::App(a, seed_c))?
                } else {
                    b
                };
                push_node(tables, ExportNode::Let(elem_c, inner, bv0))?
            };
        }
        Ok(cur)
    };
    let body = build_side(&mut tables, 0, false)?;
    let body_s2 = build_side(&mut tables, 2, false)?;
    let alt_s2 = build_side(&mut tables, 2, true)?;
    let lhs_lam = push_node(&mut tables, ExportNode::Lam(elem_c, body))?;
    let lhs_ty = push_node(&mut tables, ExportNode::Forall(elem_c, elem_c))?;
    let lhs_c = push_node(&mut tables, ExportNode::Const(lhs_name, empty))?;
    let bv0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let bv1 = push_node(&mut tables, ExportNode::BVar(1))?;
    let pred_ty = push_node(&mut tables, ExportNode::Forall(elem_c, sort1))?;
    let lhs_x = push_node(&mut tables, ExportNode::App(lhs_c, bv1))?;
    let p_lhs = push_node(&mut tables, ExportNode::App(bv0, lhs_x))?;
    let p_rhs = push_node(&mut tables, ExportNode::App(bv1, body_s2))?;
    let p_alt = push_node(&mut tables, ExportNode::App(bv1, alt_s2))?;
    let t_ok = push_node(&mut tables, ExportNode::Forall(p_lhs, p_rhs))?;
    let ok_mid = push_node(&mut tables, ExportNode::Forall(pred_ty, t_ok))?;
    let ok_ty = push_node(&mut tables, ExportNode::Forall(elem_c, ok_mid))?;
    let t_bad = push_node(&mut tables, ExportNode::Forall(p_lhs, p_alt))?;
    let bad_mid = push_node(&mut tables, ExportNode::Forall(pred_ty, t_bad))?;
    let bad_conv_ty = push_node(&mut tables, ExportNode::Forall(elem_c, bad_mid))?;
    let h_lam = push_node(&mut tables, ExportNode::Lam(p_lhs, bv0))?;
    let p_lam = push_node(&mut tables, ExportNode::Lam(pred_ty, h_lam))?;
    let ok_val = push_node(&mut tables, ExportNode::Lam(elem_c, p_lam))?;
    let bad_ty = push_node(&mut tables, ExportNode::Forall(elem_c, sort0))?;
    let axioms = [
        ("Elem", expr_of(&tables, sort1)?),
        ("seed", expr_of(&tables, elem_c)?),
        ("comb", expr_of(&tables, comb_ty)?),
    ];
    Ok(CheckerFixture {
        tables,
        pair_list,
        axioms,
        lhs_name,
        lhs_ty,
        lhs_lam,
        ok_name,
        ok_ty,
        ok_val,
        bad_conv_name,
        bad_conv_ty,
        bad_ty_name,
        bad_ty,
    })
}

fn fresh_checker(is_proj: bool, switches: Switches) -> Made<(CheckerFixture, Checker)> {
    let mut fx = build_checker_fixture(is_proj)?;
    let policy = AxiomPolicy::custom(vec![
        String::from("Elem"),
        String::from("seed"),
        String::from("comb"),
    ]);
    let mut checker = Checker::new(&mut fx.tables, policy, LIMITS, switches, true)
        .map_err(|e| format!("{e:?}"))?;
    for (i, &(name, ty)) in fx.axioms.iter().enumerate() {
        if i == 2 {
            checker
                .admit(&mut fx.tables, &fx.pair_list)
                .map_err(|e| format!("{e:?}"))?;
        }
        checker
            .admit(
                &mut fx.tables,
                &[Declaration::Axiom {
                    header: header(name, ty),
                    is_unsafe: false,
                }],
            )
            .map_err(|e| format!("{e:?}"))?;
    }
    checker
        .admit_entry(
            &mut fx.tables,
            &Entry {
                name: fx.lhs_name,
                params: &[],
                ty: fx.lhs_ty,
                value: fx.lhs_lam,
                hints: Some(ReducibilityHint::Regular(0)),
            },
        )
        .map_err(|e| format!("{e:?}"))?;
    Ok((fx, checker))
}

fn run_checker_round(is_proj: bool, switches: Switches) -> Made<[ErrKind; 2]> {
    let (mut ok_fx, mut ok_checker) = fresh_checker(is_proj, switches)?;
    let ok_res = ok_checker.admit_entry(
        &mut ok_fx.tables,
        &Entry {
            name: ok_fx.ok_name,
            params: &[],
            ty: ok_fx.ok_ty,
            value: ok_fx.ok_val,
            hints: Some(ReducibilityHint::Regular(0)),
        },
    );
    assert!(
        ok_res.is_ok(),
        "is_proj={is_proj} switches={switches:?} err={ok_res:?}"
    );

    let (mut pos_fx, mut pos_checker) = fresh_checker(is_proj, switches)?;
    let pos_res = pos_checker.admit_entry(
        &mut pos_fx.tables,
        &Entry {
            name: pos_fx.bad_ty_name,
            params: &[],
            ty: pos_fx.lhs_ty,
            value: pos_fx.lhs_lam,
            hints: Some(ReducibilityHint::Regular(0)),
        },
    );
    assert!(
        pos_res.is_ok(),
        "is_proj={is_proj} switches={switches:?} err={pos_res:?}"
    );

    let (mut conv_fx, mut conv_checker) = fresh_checker(is_proj, switches)?;
    let bad_conv_res = conv_checker.admit_entry(
        &mut conv_fx.tables,
        &Entry {
            name: conv_fx.bad_conv_name,
            params: &[],
            ty: conv_fx.bad_conv_ty,
            value: conv_fx.ok_val,
            hints: Some(ReducibilityHint::Regular(0)),
        },
    );
    assert!(
        matches!(
            bad_conv_res,
            Err(crate::error::KernelError::TypeMismatch { .. })
        ),
        "is_proj={is_proj} switches={switches:?} got={bad_conv_res:?}"
    );

    let (mut ty_fx, mut ty_checker) = fresh_checker(is_proj, switches)?;
    let bad_ty_res = ty_checker.admit_entry(
        &mut ty_fx.tables,
        &Entry {
            name: ty_fx.bad_ty_name,
            params: &[],
            ty: ty_fx.bad_ty,
            value: ty_fx.lhs_lam,
            hints: Some(ReducibilityHint::Regular(0)),
        },
    );
    assert!(
        matches!(
            bad_ty_res,
            Err(crate::error::KernelError::TypeMismatch { .. })
        ),
        "is_proj={is_proj} switches={switches:?} got={bad_ty_res:?}"
    );

    Ok([
        bad_conv_res.as_ref().err().map(core::mem::discriminant),
        bad_ty_res.as_ref().err().map(core::mem::discriminant),
    ])
}

fn check_recall_soft_isolation() {
    use super::super::super::recall::{Found, Key, Recall, WIDE};

    for used in [2_usize, 4, 8, WIDE] {
        let mut recall = Recall::new();
        let (mut w1, mut w2) = ([0_u32; WIDE], [0_u32; WIDE]);
        (w1[0], w2[0]) = (109, 162);
        if let Some(s) = w1.get_mut(2) {
            *s = 3;
        }
        if let Some(s) = w2.get_mut(2) {
            *s = 3;
        }
        let hash = 13_432_u32;
        let k_app = Key {
            words: w1,
            hash,
            used,
            cell: Val::NONE,
        };
        let k_soft = Key {
            words: w2,
            hash,
            used,
            cell: Val::NONE,
        };
        let app_found = Found {
            value: Val(111),
            ty: Val(222),
        };
        recall.store(&k_app, app_found, false);
        recall.store_soft(&k_soft, Val(333), true);
        let got_app = recall.find(&k_app);
        assert_eq!((got_app.value, got_app.ty), (Val(111), Val(222)));
        assert_eq!(recall.find_soft(&k_app), Val(111));
        assert_eq!(recall.find_soft(&k_soft), Val(333));
        recall.forget_noted();
        assert_eq!(recall.find_soft(&k_soft), Val::NONE);
        assert_eq!(recall.find(&k_app).value, Val(111));
        recall.store_soft(&k_soft, Val(444), false);
        assert_eq!(recall.find_soft(&k_soft), Val(444));
        recall.clear();
        assert_eq!(recall.held(), 0);
        assert_eq!(recall.find_soft(&k_app), Val::NONE);
        assert_eq!(recall.find_soft(&k_soft), Val::NONE);
    }
}

fn find_colliding_let(
    tables: &mut Tables,
    library: &Library,
    f: ExportId,
    bv0: ExportId,
    prop: ExportId,
    app_base: ExportId,
    app_term: TermId,
) -> Made<TermId> {
    use super::super::super::recall::Key;

    let prop_term = term_of(tables, prop)?;
    let mut ka = Key::EMPTY;
    {
        let mut core = make_core(tables, library, LIMITS, Switches::ALL);
        let ty = core
            .eval(prop_term, &Scope::empty())
            .map_err(|e| format!("{e:?}"))?;
        let scope = bind_locals(&mut core, 1, ty).map_err(|e| format!("{e:?}"))?;
        core.heap
            .key(app_term, &scope, &mut ka)
            .map_err(|e| format!("{e:?}"))?;
    }
    for _ in 0..2048_usize {
        let _ = push_node(tables, ExportNode::App(f, bv0))?;
        let candidate = push_node(tables, ExportNode::Let(prop, app_base, bv0))?;
        let _ = push_node(tables, ExportNode::App(f, candidate))?;
        let _ = push_node(tables, ExportNode::App(f, candidate))?;
        let cand_term = term_of(tables, candidate)?;
        let mut core = make_core(tables, library, LIMITS, Switches::ALL);
        let ty = core
            .eval(prop_term, &Scope::empty())
            .map_err(|e| format!("{e:?}"))?;
        let scope = bind_locals(&mut core, 1, ty).map_err(|e| format!("{e:?}"))?;
        let mut kl = Key::EMPTY;
        core.heap
            .key(cand_term, &scope, &mut kl)
            .map_err(|e| format!("{e:?}"))?;
        if (ka.hash & 1023) == (kl.hash & 1023) {
            return Ok(cand_term);
        }
    }
    Err(String::from("failed to find colliding App/Let slot"))
}

#[test]
fn isolated_soft_recall_never_evicts_colliding_app_entry() -> Made<()> {
    check_recall_soft_isolation();
    let (mut tables, library, comb, _, prop) = setup_base(LIMITS)?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
    let bv0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let mut app_base = bv0;
    for _ in 0..6 {
        let a = push_node(&mut tables, ExportNode::App(f, app_base))?;
        app_base = push_node(&mut tables, ExportNode::App(a, bv0))?;
    }
    let _ = push_node(&mut tables, ExportNode::App(f, app_base))?;
    let _ = push_node(&mut tables, ExportNode::App(f, app_base))?;
    let app_term = term_of(&tables, app_base)?;
    let let_term = find_colliding_let(&mut tables, &library, f, bv0, prop, app_base, app_term)?;

    let prop_term = term_of(&tables, prop)?;
    let mut core = make_core(&tables, &library, LIMITS, Switches::ALL);
    let ty = core
        .eval(prop_term, &Scope::empty())
        .map_err(|e| format!("{e:?}"))?;
    let scope = bind_locals(&mut core, 1, ty).map_err(|e| format!("{e:?}"))?;
    let a1 = core.eval(app_term, &scope).map_err(|e| format!("{e:?}"))?;
    let s_after_a1 = core.steps;
    let _ = core.eval(let_term, &scope).map_err(|e| format!("{e:?}"))?;
    let s_before_a2 = core.steps;
    let a2 = core.eval(app_term, &scope).map_err(|e| format!("{e:?}"))?;
    let a2_cost = core.steps.saturating_sub(s_before_a2);
    assert_eq!(a1, a2);
    assert_eq!(
        a2_cost, 1,
        "colliding Let evicted App from TinyTable: a1_steps={s_after_a1} a2_cost={a2_cost}"
    );
    Ok(())
}

#[test]
fn checker_shared_open_let_and_proj_rejects_ill_typed_and_non_convertible() -> Made<()> {
    for is_proj in [false, true] {
        let with_all = run_checker_round(is_proj, Switches::ALL)?;
        let with_none = run_checker_round(is_proj, Switches::NONE)?;
        assert_eq!(with_all, with_none);
    }
    Ok(())
}
