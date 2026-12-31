use alloc::format;

use super::super::super::library::Library;
use super::super::super::model::script::{LIMITS, Made};
use super::super::super::state::Switches;
use super::super::super::tables::Tables;
use super::super::super::term::TermId;
use super::super::super::value::Cell;
use super::helpers_test::{build_proj_chain, pure_proj_spine, push_mixed_big_term, wrapped_scope};
use super::{make_core, push_node, setup_base, term_of};
use crate::expr::ExportNode;

#[test]
fn expect_val_entry_keeps_zero_step_fit_for_proj_spines() -> Made<()> {
    use super::super::super::constant::{FIT_SIZE, expect_val_entry};

    let (mut tables, library, comb, struct_name, prop) = setup_base(LIMITS)?;
    let other_name = tables.intern_name("Other").ok_or("Other")?;
    let empty = tables.intern_levels(&[]).ok_or("empty")?;
    let f = push_node(&mut tables, ExportNode::Const(comb, empty))?;
    let v0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let v1 = push_node(&mut tables, ExportNode::BVar(1))?;
    let prop_term = term_of(&tables, prop)?;
    let mut big_inner = v0;
    for _ in 0..5 {
        let a = push_node(&mut tables, ExportNode::App(f, big_inner))?;
        big_inner = push_node(&mut tables, ExportNode::App(a, v1))?;
    }
    let big_proj9 = pure_proj_spine(&mut tables, struct_name, big_inner, 9)?;
    let big_term = term_of(&tables, *big_proj9.last().ok_or("big_proj9")?)?;
    for switches in [Switches::ALL, Switches::NONE] {
        for depth in [8_usize, 9, 10, 16] {
            let spine = pure_proj_spine(&mut tables, struct_name, v0, depth)?;
            let wanted = term_of(&tables, *spine.last().ok_or("tip")?)?;
            let mut core = make_core(&tables, &library, LIMITS, switches);
            let scope = wrapped_scope(&mut core, prop_term, 2)?;
            let local0 = core.heap.peek(&scope, 0);
            let local1 = core.heap.peek(&scope, 1);
            let mut matching = local0;
            let mut wrong_inner = local1;
            let mut wrong_name = local0;
            let mut wrong_idx = local0;
            for step in 0..depth {
                matching = core
                    .heap
                    .make(Cell::Proj {
                        name: struct_name,
                        idx: 0,
                        value: matching,
                    })
                    .map_err(|e| format!("{e:?}"))?;
                wrong_inner = core
                    .heap
                    .make(Cell::Proj {
                        name: struct_name,
                        idx: 0,
                        value: wrong_inner,
                    })
                    .map_err(|e| format!("{e:?}"))?;
                wrong_name = core
                    .heap
                    .make(Cell::Proj {
                        name: if step == 0 { other_name } else { struct_name },
                        idx: 0,
                        value: wrong_name,
                    })
                    .map_err(|e| format!("{e:?}"))?;
                wrong_idx = core
                    .heap
                    .make(Cell::Proj {
                        name: struct_name,
                        idx: u32::from(step == depth.saturating_sub(1)),
                        value: wrong_idx,
                    })
                    .map_err(|e| format!("{e:?}"))?;
            }
            let before = core.steps;
            expect_val_entry(&mut core, matching, wanted, &scope, FIT_SIZE)
                .map_err(|e| format!("fit depth={depth} {switches:?}: {e:?}"))?;
            assert_eq!(
                core.steps.saturating_sub(before),
                0,
                "expected 0 steps for Proj^{depth}(BVar(0)) under {switches:?}"
            );
            for (label, bad) in [
                ("inner", wrong_inner),
                ("name", wrong_name),
                ("idx", wrong_idx),
                ("short", local0),
            ] {
                assert!(
                    expect_val_entry(&mut core, bad, wanted, &scope, FIT_SIZE).is_err(),
                    "false match on {label} for Proj^{depth} under {switches:?}"
                );
            }
        }
        let mut core = make_core(&tables, &library, LIMITS, switches);
        let scope = wrapped_scope(&mut core, prop_term, 2)?;
        let big_val = core
            .eval(big_term, &scope)
            .map_err(|e| format!("big eval {switches:?}: {e:?}"))?;
        let before = core.steps;
        expect_val_entry(&mut core, big_val, big_term, &scope, FIT_SIZE)
            .map_err(|e| format!("big expect {switches:?}: {e:?}"))?;
        assert!(
            core.steps > before,
            "oversized inner Proj^9 should not bypass eval under {switches:?}"
        );
    }
    Ok(())
}

#[test]
fn expect_val_entry_keeps_zero_step_fit_for_astra_mixed_repro() -> Made<()> {
    use super::super::super::constant::{FIT_SIZE, expect_val_entry};

    let (mut tables, library, _comb, struct_name, prop) = setup_base(LIMITS)?;
    let other_name = tables.intern_name("Other").ok_or("Other")?;
    let v0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let v1 = push_node(&mut tables, ExportNode::BVar(1))?;
    let prop_term = term_of(&tables, prop)?;
    let p7_v0 = pure_proj_spine(&mut tables, struct_name, v0, 7)?;
    let p7_v0_id = *p7_v0.last().ok_or("p7_v0")?;
    let astra_exp = push_node(&mut tables, ExportNode::App(v1, p7_v0_id))?;
    let astra_term = term_of(&tables, astra_exp)?;

    for switches in [Switches::ALL, Switches::NONE] {
        let mut core = make_core(&tables, &library, LIMITS, switches);
        let scope = wrapped_scope(&mut core, prop_term, 2)?;
        let local0 = core.heap.peek(&scope, 0);
        let local1 = core.heap.peek(&scope, 1);
        assert_eq!(core.heap.terms.get(astra_term).size(), 10);

        let arg_ok = build_proj_chain(&mut core, local0, struct_name, other_name, 7, None, None)
            .map_err(|e| format!("{e:?}"))?;
        let val_ok = core
            .heap
            .apply(local1, &[arg_ok])
            .map_err(|e| format!("{e:?}"))?;
        let before = core.steps;
        expect_val_entry(&mut core, val_ok, astra_term, &scope, FIT_SIZE)
            .map_err(|e| format!("astra {switches:?}: {e:?}"))?;
        assert_eq!(
            core.steps.saturating_sub(before),
            0,
            "expected 0 steps for App(BVar(1), Proj^7(BVar(0))) under {switches:?}"
        );

        let bad_head = core
            .heap
            .apply(local0, &[arg_ok])
            .map_err(|e| format!("{e:?}"))?;
        let arg_inner = build_proj_chain(&mut core, local1, struct_name, other_name, 7, None, None)
            .map_err(|e| format!("{e:?}"))?;
        let bad_inner = core
            .heap
            .apply(local1, &[arg_inner])
            .map_err(|e| format!("{e:?}"))?;
        let arg_idx =
            build_proj_chain(&mut core, local0, struct_name, other_name, 7, None, Some(3))
                .map_err(|e| format!("{e:?}"))?;
        let bad_idx = core
            .heap
            .apply(local1, &[arg_idx])
            .map_err(|e| format!("{e:?}"))?;
        let arg_name =
            build_proj_chain(&mut core, local0, struct_name, other_name, 7, Some(0), None)
                .map_err(|e| format!("{e:?}"))?;
        let bad_name = core
            .heap
            .apply(local1, &[arg_name])
            .map_err(|e| format!("{e:?}"))?;
        let bad_arity = core
            .heap
            .apply(local1, &[local0, arg_ok])
            .map_err(|e| format!("{e:?}"))?;
        for (label, bad) in [
            ("head", bad_head),
            ("inner", bad_inner),
            ("idx", bad_idx),
            ("name", bad_name),
            ("arity", bad_arity),
            ("non_app", local0),
        ] {
            assert!(
                expect_val_entry(&mut core, bad, astra_term, &scope, FIT_SIZE).is_err(),
                "false match on {label} for astra reproducer under {switches:?}"
            );
        }
    }
    Ok(())
}

fn check_lam_and_oversized_fit(
    tables: &Tables,
    library: &Library,
    prop_term: TermId,
    lam_term: TermId,
    big_term: TermId,
    switches: Switches,
) -> Made<()> {
    use super::super::super::constant::{FIT_SIZE, expect_val_entry};

    let mut core = make_core(tables, library, LIMITS, switches);
    let scope = wrapped_scope(&mut core, prop_term, 2)?;
    let local0 = core.heap.peek(&scope, 0);
    assert_eq!(core.heap.terms.get(lam_term).size(), 12);
    let lam_ok = core
        .eval(lam_term, &scope)
        .map_err(|e| format!("lam eval {switches:?}: {e:?}"))?;
    let before = core.steps;
    expect_val_entry(&mut core, lam_ok, lam_term, &scope, FIT_SIZE)
        .map_err(|e| format!("lam fit {switches:?}: {e:?}"))?;
    assert_eq!(core.steps.saturating_sub(before), 0);
    assert!(expect_val_entry(&mut core, local0, lam_term, &scope, FIT_SIZE).is_err());

    let big_val = core
        .eval(big_term, &scope)
        .map_err(|e| format!("big eval {switches:?}: {e:?}"))?;
    let before = core.steps;
    expect_val_entry(&mut core, big_val, big_term, &scope, FIT_SIZE)
        .map_err(|e| format!("big fit {switches:?}: {e:?}"))?;
    assert!(core.steps > before);
    Ok(())
}

#[test]
fn expect_val_entry_keeps_zero_step_fit_for_deep_mixed_and_lam() -> Made<()> {
    use super::super::super::constant::{FIT_SIZE, expect_val_entry};

    let (mut tables, library, _comb, struct_name, prop) = setup_base(LIMITS)?;
    let other_name = tables.intern_name("Other").ok_or("Other")?;
    let v0 = push_node(&mut tables, ExportNode::BVar(0))?;
    let v1 = push_node(&mut tables, ExportNode::BVar(1))?;
    let prop_term = term_of(&tables, prop)?;
    let p6_v0 = *pure_proj_spine(&mut tables, struct_name, v0, 6)?
        .last()
        .ok_or("p6_v0")?;
    let inner_app = push_node(&mut tables, ExportNode::App(v1, p6_v0))?;
    let p5_inner = *pure_proj_spine(&mut tables, struct_name, inner_app, 5)?
        .last()
        .ok_or("p5_inner")?;
    let p8_v0 = *pure_proj_spine(&mut tables, struct_name, v0, 8)?
        .last()
        .ok_or("p8_v0")?;
    let deep_exp = push_node(&mut tables, ExportNode::App(p5_inner, p8_v0))?;
    let deep_term = term_of(&tables, deep_exp)?;
    let p9_v0 = *pure_proj_spine(&mut tables, struct_name, v0, 9)?
        .last()
        .ok_or("p9_v0")?;
    let lam_exp = push_node(&mut tables, ExportNode::Lam(v0, p9_v0))?;
    let lam_term = term_of(&tables, lam_exp)?;
    let p7_v0 = *pure_proj_spine(&mut tables, struct_name, v0, 7)?
        .last()
        .ok_or("p7_v0")?;
    let (_, big_term) = push_mixed_big_term(&mut tables, v0, v1, p7_v0)?;

    for switches in [Switches::ALL, Switches::NONE] {
        let mut core = make_core(&tables, &library, LIMITS, switches);
        let scope = wrapped_scope(&mut core, prop_term, 2)?;
        let local0 = core.heap.peek(&scope, 0);
        let local1 = core.heap.peek(&scope, 1);
        assert_eq!(core.heap.terms.get(deep_term).size(), 24);
        let inner_arg = build_proj_chain(&mut core, local0, struct_name, other_name, 6, None, None)
            .map_err(|e| format!("{e:?}"))?;
        let inner_val = core
            .heap
            .apply(local1, &[inner_arg])
            .map_err(|e| format!("{e:?}"))?;
        let head_ok =
            build_proj_chain(&mut core, inner_val, struct_name, other_name, 5, None, None)
                .map_err(|e| format!("{e:?}"))?;
        let arg_ok = build_proj_chain(&mut core, local0, struct_name, other_name, 8, None, None)
            .map_err(|e| format!("{e:?}"))?;
        let deep_ok = core
            .heap
            .apply(head_ok, &[arg_ok])
            .map_err(|e| format!("{e:?}"))?;
        let before = core.steps;
        expect_val_entry(&mut core, deep_ok, deep_term, &scope, FIT_SIZE)
            .map_err(|e| format!("deep {switches:?}: {e:?}"))?;
        assert_eq!(core.steps.saturating_sub(before), 0);
        let bad_outer =
            build_proj_chain(&mut core, local0, struct_name, other_name, 8, None, Some(7))
                .map_err(|e| format!("{e:?}"))?;
        let bad_mid = build_proj_chain(
            &mut core,
            inner_val,
            struct_name,
            other_name,
            5,
            Some(2),
            None,
        )
        .map_err(|e| format!("{e:?}"))?;
        let bad_leaf =
            build_proj_chain(&mut core, local0, struct_name, other_name, 6, None, Some(1))
                .map_err(|e| format!("{e:?}"))?;
        let bad_inner_val = core
            .heap
            .apply(local1, &[bad_leaf])
            .map_err(|e| format!("{e:?}"))?;
        let bad_inner_head = build_proj_chain(
            &mut core,
            bad_inner_val,
            struct_name,
            other_name,
            5,
            None,
            None,
        )
        .map_err(|e| format!("{e:?}"))?;
        for (label, h, a) in [
            ("outer_idx", head_ok, bad_outer),
            ("mid_name", bad_mid, arg_ok),
            ("inner_idx", bad_inner_head, arg_ok),
        ] {
            let bad = core.heap.apply(h, &[a]).map_err(|e| format!("{e:?}"))?;
            assert!(
                expect_val_entry(&mut core, bad, deep_term, &scope, FIT_SIZE).is_err(),
                "false match on {label} under {switches:?}"
            );
        }
        check_lam_and_oversized_fit(&tables, &library, prop_term, lam_term, big_term, switches)?;
    }
    Ok(())
}
