use alloc::format;
use alloc::string::String;

use super::super::super::fail::Res;
use super::super::super::library::Library;
use super::super::super::model::script::{LIMITS, Made};
use super::super::super::state::{Core, Switches};
use super::super::super::tables::Tables;
use super::super::super::term::TermId;
use super::super::super::value::{Scope, Val};
use super::helpers_test::{build_proj_chain, pure_proj_spine, push_mixed_big_term, wrapped_scope};
use super::{make_core, push_node, setup_base, term_of};
use crate::expr::{ExportId, ExportNode};
use crate::level::NameId;
use crate::limits::Limits;

fn build_fits_mixed_cases(
    tables: &mut Tables,
    comb: NameId,
    struct_name: NameId,
    prop: ExportId,
) -> Made<[(&'static str, TermId); 7]> {
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let c_head = push_node(tables, ExportNode::Const(comb, empty))?;
    let v0 = push_node(tables, ExportNode::BVar(0))?;
    let v1 = push_node(tables, ExportNode::BVar(1))?;
    let p9_v0 = *pure_proj_spine(tables, struct_name, v0, 9)?
        .last()
        .ok_or("p9_v0")?;
    let p7_v0 = *pure_proj_spine(tables, struct_name, v0, 7)?
        .last()
        .ok_or("p7_v0")?;
    let p6_v0 = *pure_proj_spine(tables, struct_name, v0, 6)?
        .last()
        .ok_or("p6_v0")?;
    let inner_app = push_node(tables, ExportNode::App(v1, p6_v0))?;
    let p5_inner = *pure_proj_spine(tables, struct_name, inner_app, 5)?
        .last()
        .ok_or("p5_inner")?;
    let p8_v0 = *pure_proj_spine(tables, struct_name, v0, 8)?
        .last()
        .ok_or("p8_v0")?;
    let deep_mixed = push_node(tables, ExportNode::App(p5_inner, p8_v0))?;
    let lam_p9 = push_node(tables, ExportNode::Lam(v0, p9_v0))?;
    let pi_p9 = push_node(tables, ExportNode::Forall(v0, p9_v0))?;
    let (big_mixed, _) = push_mixed_big_term(tables, v0, v1, p7_v0)?;
    let closed_p9 = *pure_proj_spine(tables, struct_name, c_head, 9)?
        .last()
        .ok_or("closed_p9")?;
    let closed_app_fit = push_node(tables, ExportNode::App(closed_p9, prop))?;
    let closed_app_big = {
        let mut cur = c_head;
        for _ in 0..5 {
            cur = push_node(tables, ExportNode::App(cur, prop))?;
        }
        push_node(tables, ExportNode::Proj(struct_name, 0, cur))?
    };
    Ok([
        ("proj9", term_of(tables, p9_v0)?),
        ("deep_mixed", term_of(tables, deep_mixed)?),
        ("lam_p9", term_of(tables, lam_p9)?),
        ("pi_p9", term_of(tables, pi_p9)?),
        ("big_mixed", term_of(tables, big_mixed)?),
        ("closed_app_fit", term_of(tables, closed_app_fit)?),
        ("closed_app_big", term_of(tables, closed_app_big)?),
    ])
}

fn make_fits_mixed_actual(
    core: &mut Core<'_>,
    scope: &Scope,
    wanted: TermId,
    prop_term: TermId,
    struct_name: NameId,
    other_name: NameId,
    kind: u8,
) -> Made<Val> {
    let local0 = core.heap.peek(scope, 0);
    let local1 = core.heap.peek(scope, 1);
    match kind {
        0 => Ok(local0),
        1 => core.eval(prop_term, scope).map_err(|e| format!("{e:?}")),
        2 => core
            .eval(wanted, scope)
            .or(Ok(local0))
            .map_err(|e: String| e),
        3 => build_proj_chain(core, local0, struct_name, other_name, 9, None, Some(3))
            .map_err(|e| format!("{e:?}")),
        _ => {
            let proj9_bad =
                build_proj_chain(core, local0, struct_name, other_name, 9, None, Some(3))
                    .map_err(|e| format!("{e:?}"))?;
            core.heap
                .apply(local1, &[proj9_bad])
                .map_err(|e| format!("{e:?}"))
        }
    }
}

fn check_fits_mixed_case(
    tables: &Tables,
    library: &Library,
    label: &str,
    wanted: TermId,
    prop_term: TermId,
    struct_name: NameId,
    other_name: NameId,
) -> Made<()> {
    use super::super::super::constant::{
        FIT_SIZE, fits_mixed_entry_for_test, fits_mixed_guarded_for_test,
    };

    for fit_size in [1_u32, 3, 5, 8, FIT_SIZE] {
        for kind in 0_u8..5 {
            let mut c_guard = make_core(tables, library, LIMITS, Switches::ALL);
            let mut c_entry = make_core(tables, library, LIMITS, Switches::ALL);
            let s_guard = wrapped_scope(&mut c_guard, prop_term, 2)?;
            let s_entry = wrapped_scope(&mut c_entry, prop_term, 2)?;
            if label.starts_with("closed_") {
                let v_g = c_guard
                    .eval(wanted, &s_guard)
                    .map_err(|e| format!("{label} cache g: {e:?}"))?;
                let v_e = c_entry
                    .eval(wanted, &s_entry)
                    .map_err(|e| format!("{label} cache e: {e:?}"))?;
                assert_eq!(v_g, v_e);
            }
            let actual_g = make_fits_mixed_actual(
                &mut c_guard,
                &s_guard,
                wanted,
                prop_term,
                struct_name,
                other_name,
                kind,
            )?;
            let actual_e = make_fits_mixed_actual(
                &mut c_entry,
                &s_entry,
                wanted,
                prop_term,
                struct_name,
                other_name,
                kind,
            )?;
            assert_eq!(actual_g, actual_e, "{label} kind={kind} actual mismatch");
            let guarded =
                fits_mixed_guarded_for_test(&mut c_guard, wanted, &s_guard, actual_g, fit_size);
            let direct =
                fits_mixed_entry_for_test(&mut c_entry, wanted, &s_entry, actual_e, fit_size);
            assert_eq!(
                guarded, direct,
                "{label} fit_size={fit_size} kind={kind}: guarded={guarded:?} direct={direct:?}"
            );
        }
    }
    let tight = Limits {
        max_steps: 0,
        max_depth: 1,
        max_nodes: 8,
    };
    let mut c_tight_g = make_core(tables, library, LIMITS, Switches::ALL);
    let mut c_tight_e = make_core(tables, library, LIMITS, Switches::ALL);
    let s_g = wrapped_scope(&mut c_tight_g, prop_term, 2)?;
    let s_e = wrapped_scope(&mut c_tight_e, prop_term, 2)?;
    c_tight_g.limits = tight;
    c_tight_e.limits = tight;
    let a_g = c_tight_g.heap.peek(&s_g, 0);
    let a_e = c_tight_e.heap.peek(&s_e, 0);
    let g = fits_mixed_guarded_for_test(&mut c_tight_g, wanted, &s_g, a_g, FIT_SIZE);
    let e = fits_mixed_entry_for_test(&mut c_tight_e, wanted, &s_e, a_e, FIT_SIZE);
    assert_eq!(g, e, "{label} tight limits mismatch");
    Ok(())
}

#[test]
fn fits_mixed_guarded_matches_fits_mixed_entry_differentially() -> Made<()> {
    let (mut tables, library, comb, struct_name, prop) = setup_base(LIMITS)?;
    let other_name = tables.intern_name("Other").ok_or("Other")?;
    let prop_term = term_of(&tables, prop)?;
    let cases = build_fits_mixed_cases(&mut tables, comb, struct_name, prop)?;
    for (label, wanted) in cases {
        check_fits_mixed_case(
            &tables,
            &library,
            label,
            wanted,
            prop_term,
            struct_name,
            other_name,
        )?;
    }
    Ok(())
}

fn check_app_proj_oversized_arg_visits(depth: usize) -> Made<()> {
    use super::super::super::constant::{
        FIT_SIZE, expect_val_entry, fits_mixed_guarded_for_test, proj_probe,
    };

    let (mut tables, library, _comb, struct_name, prop) = setup_base(LIMITS)?;
    let v0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let v1 = push_node(&mut tables, ExportNode::BVar(1))?;
    let proj_d = *pure_proj_spine(&mut tables, struct_name, v0, depth)?
        .last()
        .ok_or("proj_d")?;
    let mut oversized_x = v1;
    for _ in 0..usize::try_from(FIT_SIZE).unwrap_or(9) {
        oversized_x = push_node(&mut tables, ExportNode::App(oversized_x, v1))?;
    }
    let wanted_id = push_node(&mut tables, ExportNode::App(proj_d, oversized_x))?;
    let wanted = term_of(&tables, wanted_id)?;
    let oversized_term = term_of(&tables, oversized_x)?;
    let prop_term = term_of(&tables, prop)?;
    let limits = Limits {
        max_steps: 20_000_000,
        max_depth: 8_000,
        max_nodes: 1 << 21,
    };
    let mut core = make_core(&tables, &library, limits, Switches::ALL);
    let scope = wrapped_scope(&mut core, prop_term, 2)?;
    let warmed = core
        .eval(wanted, &scope)
        .map_err(|e| format!("d={depth} warm: {e:?}"))?;
    let arg_val = core
        .eval(oversized_term, &scope)
        .map_err(|e| format!("d={depth} arg: {e:?}"))?;
    let local0 = core.heap.peek(&scope, 0);
    let local1 = core.heap.peek(&scope, 1);
    let mismatch_arg = core
        .heap
        .apply(local1, &[local0])
        .map_err(|e| format!("d={depth} mismatch: {e:?}"))?;
    let match_arg = core
        .heap
        .apply(local1, &[arg_val])
        .map_err(|e| format!("d={depth} match_arg: {e:?}"))?;

    for (label, actual) in [
        ("warmed", warmed),
        ("mismatch_arg", mismatch_arg),
        ("match_arg", match_arg),
    ] {
        let (guarded_res, guarded_visits) = proj_probe::with(|| {
            fits_mixed_guarded_for_test(&mut core, wanted, &scope, actual, FIT_SIZE)
        });
        assert_eq!(guarded_res, Ok(false), "d={depth} {label} guarded");
        assert_eq!(guarded_visits, 0, "d={depth} {label} guarded proj visits");
    }

    let (expect_res, expect_visits) = proj_probe::with(|| -> Res<()> {
        for _ in 0..depth {
            expect_val_entry(&mut core, warmed, wanted, &scope, FIT_SIZE)?;
        }
        Ok(())
    });
    assert_eq!(expect_res, Ok(()), "d={depth} expect_val_entry");
    assert_eq!(expect_visits, 0, "d={depth} expect_val_entry proj visits");
    Ok(())
}

fn check_app_proj_small_arg_bounded_visits(depth: usize) -> Made<()> {
    use super::super::super::constant::{
        FIT_PRECHECK_VISITS, FIT_SIZE, fits_mixed_guarded_for_test, proj_probe,
    };

    let (mut tables, library, _comb, struct_name, prop) = setup_base(LIMITS)?;
    let v0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let v1 = push_node(&mut tables, ExportNode::BVar(1))?;
    let proj_d = *pure_proj_spine(&mut tables, struct_name, v0, depth)?
        .last()
        .ok_or("proj_d")?;
    let wanted_id = push_node(&mut tables, ExportNode::App(proj_d, v1))?;
    let wanted = term_of(&tables, wanted_id)?;
    let prop_term = term_of(&tables, prop)?;
    let limits = Limits {
        max_steps: 20_000_000,
        max_depth: 8_000,
        max_nodes: 1 << 21,
    };
    let mut core = make_core(&tables, &library, limits, Switches::ALL);
    let scope = wrapped_scope(&mut core, prop_term, 2)?;
    let local0 = core.heap.peek(&scope, 0);
    let local1 = core.heap.peek(&scope, 1);
    let mismatch = core
        .heap
        .apply(local1, &[local0])
        .map_err(|e| format!("d={depth} mismatch: {e:?}"))?;
    let cap = depth.saturating_mul(usize::try_from(FIT_PRECHECK_VISITS).unwrap_or(18));
    let (res, visits) = proj_probe::with(|| -> Res<bool> {
        let mut any = false;
        for _ in 0..depth {
            any |= fits_mixed_guarded_for_test(&mut core, wanted, &scope, mismatch, FIT_SIZE)?;
        }
        Ok(any)
    });
    assert_eq!(res, Ok(false), "d={depth} small_arg");
    assert!(
        visits <= cap,
        "d={depth} small_arg proj visits {visits} > {cap}"
    );
    Ok(())
}

#[test]
fn expect_val_entry_app_proj_spine_oversized_arg_does_not_scan_projections() -> Made<()> {
    for depth in [800_usize, 1600, 3200] {
        check_app_proj_oversized_arg_visits(depth)?;
        check_app_proj_small_arg_bounded_visits(depth)?;
    }
    Ok(())
}
