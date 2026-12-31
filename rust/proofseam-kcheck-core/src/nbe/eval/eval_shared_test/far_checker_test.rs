use alloc::format;
use alloc::string::String;
use alloc::vec;

use super::super::super::model::script::{LIMITS, Made};
use super::super::super::state::Switches;
use super::super::super::tables::Tables;
use super::super::super::{Checker, Entry};
use super::helpers_test::{CheckerFixture, expr_of, header, pair_decls};
use super::push_node;
use crate::env::{Declaration, ReducibilityHint};
use crate::expr::{ExportId, ExportNode};
use crate::level::{Level, NameId};
use crate::policy::AxiomPolicy;

struct FarCheckerFixture {
    fx: CheckerFixture,
    bad_alt_ty: ExportId,
    binders: u32,
}

fn build_far_side(
    tables: &mut Tables,
    f: ExportId,
    elem_c: ExportId,
    seed_c: ExportId,
    pair_name: Option<NameId>,
    free_var: u32,
    alter: bool,
) -> Made<ExportId> {
    let mut cur = push_node(tables, ExportNode::BVar(free_var))?;
    for step in 0..8_usize {
        let a = push_node(tables, ExportNode::App(f, cur))?;
        let b = push_node(tables, ExportNode::App(a, cur))?;
        cur = if let Some(name) = pair_name {
            let idx = u32::from(alter && step == 0);
            push_node(tables, ExportNode::Proj(name, idx, b))?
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
}

fn wrap_binders(
    tables: &mut Tables,
    count: u32,
    ty: ExportId,
    mut inner: ExportId,
    is_lam: bool,
) -> Made<ExportId> {
    for _ in 0..count {
        inner = if is_lam {
            push_node(tables, ExportNode::Lam(ty, inner))?
        } else {
            push_node(tables, ExportNode::Forall(ty, inner))?
        };
    }
    Ok(inner)
}

fn wrap_thm_ty(
    tables: &mut Tables,
    binders: u32,
    elem_c: ExportId,
    pred_ty: ExportId,
    p_lhs: ExportId,
    p_rhs: ExportId,
) -> Made<ExportId> {
    let t = push_node(tables, ExportNode::Forall(p_lhs, p_rhs))?;
    let m = push_node(tables, ExportNode::Forall(pred_ty, t))?;
    wrap_binders(tables, binders, elem_c, m, false)
}

fn build_far_checker_fixture(is_proj: bool, binders: u32) -> Made<FarCheckerFixture> {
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
    let maybe_pair = is_proj.then_some(pair_name);
    let (below, above) = (binders.saturating_sub(1), binders.saturating_add(1));
    let body_lhs = build_far_side(&mut tables, f, elem_c, seed_c, maybe_pair, below, false)?;
    let body_ok = build_far_side(&mut tables, f, elem_c, seed_c, maybe_pair, above, false)?;
    let body_bad_env = build_far_side(&mut tables, f, elem_c, seed_c, maybe_pair, binders, false)?;
    let body_bad_alt = build_far_side(&mut tables, f, elem_c, seed_c, maybe_pair, above, true)?;
    let lhs_lam = wrap_binders(&mut tables, binders, elem_c, body_lhs, true)?;
    let lhs_ty = wrap_binders(&mut tables, binders, elem_c, elem_c, false)?;
    let bad_ty = wrap_binders(&mut tables, binders, elem_c, sort0, false)?;
    let lhs_c = push_node(&mut tables, ExportNode::Const(lhs_name, empty))?;
    let mut lhs_applied = lhs_c;
    for i in (0..binders).rev() {
        let bv = push_node(&mut tables, ExportNode::BVar(i.saturating_add(1)))?;
        lhs_applied = push_node(&mut tables, ExportNode::App(lhs_applied, bv))?;
    }
    let pred_ty = push_node(&mut tables, ExportNode::Forall(elem_c, sort1))?;
    let bv0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let bv1 = push_node(&mut tables, ExportNode::BVar(1))?;
    let p_lhs = push_node(&mut tables, ExportNode::App(bv0, lhs_applied))?;
    let p_rhs = push_node(&mut tables, ExportNode::App(bv1, body_bad_env))?;
    let p_alt = push_node(&mut tables, ExportNode::App(bv1, body_bad_alt))?;
    let p_ok = push_node(&mut tables, ExportNode::App(bv1, body_ok))?;
    let ok_ty = wrap_thm_ty(&mut tables, binders, elem_c, pred_ty, p_lhs, p_ok)?;
    let bad_conv_ty = wrap_thm_ty(&mut tables, binders, elem_c, pred_ty, p_lhs, p_rhs)?;
    let bad_alt_ty = wrap_thm_ty(&mut tables, binders, elem_c, pred_ty, p_lhs, p_alt)?;
    let h = push_node(&mut tables, ExportNode::Lam(p_lhs, bv0))?;
    let p = push_node(&mut tables, ExportNode::Lam(pred_ty, h))?;
    let ok_val = wrap_binders(&mut tables, binders, elem_c, p, true)?;
    let axioms = [
        ("Elem", expr_of(&tables, sort1)?),
        ("seed", expr_of(&tables, elem_c)?),
        ("comb", expr_of(&tables, comb_ty)?),
    ];
    Ok(FarCheckerFixture {
        fx: CheckerFixture {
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
        },
        bad_alt_ty,
        binders,
    })
}

fn fresh_far_checker(
    is_proj: bool,
    switches: Switches,
    binders: u32,
) -> Made<(FarCheckerFixture, Checker)> {
    let mut ffx = build_far_checker_fixture(is_proj, binders)?;
    let policy = AxiomPolicy::custom(vec![
        String::from("Elem"),
        String::from("seed"),
        String::from("comb"),
    ]);
    let mut checker = Checker::new(&mut ffx.fx.tables, policy, LIMITS, switches, true)
        .map_err(|e| format!("{e:?}"))?;
    for (i, &(name, ty)) in ffx.fx.axioms.iter().enumerate() {
        if i == 2 {
            checker
                .admit(&mut ffx.fx.tables, &ffx.fx.pair_list)
                .map_err(|e| format!("{e:?}"))?;
        }
        checker
            .admit(
                &mut ffx.fx.tables,
                &[Declaration::Axiom {
                    header: header(name, ty),
                    is_unsafe: false,
                }],
            )
            .map_err(|e| format!("{e:?}"))?;
    }
    checker
        .admit_entry(
            &mut ffx.fx.tables,
            &Entry {
                name: ffx.fx.lhs_name,
                params: &[],
                ty: ffx.fx.lhs_ty,
                value: ffx.fx.lhs_lam,
                hints: Some(ReducibilityHint::Regular(0)),
            },
        )
        .map_err(|e| format!("{e:?}"))?;
    Ok((ffx, checker))
}

#[test]
fn checker_shared_far_let_and_proj_rejects_mismatched_far_env() -> Made<()> {
    for (is_proj, binders) in [false, true]
        .into_iter()
        .flat_map(|p| [32_u32, 513, 1025].map(|b| (p, b)))
    {
        for switches in [Switches::ALL, Switches::NONE] {
            let (mut ok_ffx, mut ok_checker) = fresh_far_checker(is_proj, switches, binders)?;
            assert_eq!(ok_ffx.binders, binders);
            let ok_res = ok_checker.admit_entry(
                &mut ok_ffx.fx.tables,
                &Entry {
                    name: ok_ffx.fx.ok_name,
                    params: &[],
                    ty: ok_ffx.fx.ok_ty,
                    value: ok_ffx.fx.ok_val,
                    hints: Some(ReducibilityHint::Regular(0)),
                },
            );
            assert!(
                ok_res.is_ok(),
                "is_proj={is_proj} binders={binders} sw={switches:?} err={ok_res:?}"
            );

            let (mut bad_ffx, mut bad_checker) = fresh_far_checker(is_proj, switches, binders)?;
            let bad_res = bad_checker.admit_entry(
                &mut bad_ffx.fx.tables,
                &Entry {
                    name: bad_ffx.fx.bad_conv_name,
                    params: &[],
                    ty: bad_ffx.fx.bad_conv_ty,
                    value: bad_ffx.fx.ok_val,
                    hints: Some(ReducibilityHint::Regular(0)),
                },
            );
            assert!(
                matches!(bad_res, Err(crate::error::KernelError::TypeMismatch { .. })),
                "far env mismatch accepted! is_proj={is_proj} binders={binders} sw={switches:?} got={bad_res:?}"
            );

            let (mut alt_ffx, mut alt_checker) = fresh_far_checker(is_proj, switches, binders)?;
            let alt_res = alt_checker.admit_entry(
                &mut alt_ffx.fx.tables,
                &Entry {
                    name: alt_ffx.fx.bad_conv_name,
                    params: &[],
                    ty: alt_ffx.bad_alt_ty,
                    value: alt_ffx.fx.ok_val,
                    hints: Some(ReducibilityHint::Regular(0)),
                },
            );
            assert!(
                matches!(alt_res, Err(crate::error::KernelError::TypeMismatch { .. })),
                "altered far step-0 accepted! is_proj={is_proj} binders={binders} sw={switches:?} got={alt_res:?}"
            );

            let (mut ty_ffx, mut ty_checker) = fresh_far_checker(is_proj, switches, binders)?;
            let ty_res = ty_checker.admit_entry(
                &mut ty_ffx.fx.tables,
                &Entry {
                    name: ty_ffx.fx.bad_ty_name,
                    params: &[],
                    ty: ty_ffx.fx.bad_ty,
                    value: ty_ffx.fx.lhs_lam,
                    hints: Some(ReducibilityHint::Regular(0)),
                },
            );
            assert!(
                matches!(ty_res, Err(crate::error::KernelError::TypeMismatch { .. })),
                "is_proj={is_proj} binders={binders} sw={switches:?} got={ty_res:?}"
            );
        }
    }
    Ok(())
}
