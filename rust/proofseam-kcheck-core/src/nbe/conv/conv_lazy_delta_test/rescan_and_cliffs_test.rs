use alloc::format;

use super::super::super::fail::{Code, Fail};
use super::super::super::model::script::Made;
use super::super::super::state::Switches;
use super::harness_test::{
    assert_parity_and_monotone, find_min_depth, find_min_nodes, measure_delta,
    measure_with_core_limits,
};
use super::{TEST_LIMITS, build_rescan_script, on_big_stack, spine_spec};
use crate::limits::Limits;

#[test]
fn lazy_delta_rescan_preserves_exact_steps_and_parity() -> Made<()> {
    let script_4000 = build_rescan_script(200, 400, 200, 1, true, &[], "g")?;
    let spec_200 = spine_spec("f0", 200, true, &[], "g");
    let _ = assert_parity_and_monotone("small_200x400", &script_4000, &spec_200, "c399", true)?;
    let _ = assert_parity_and_monotone("small_200x400_rev", &script_4000, "c399", &spec_200, true)?;
    for chain in [200_usize, 400, 800] {
        let script = build_rescan_script(1000, chain, 0, 1, true, &[], "g")?;
        let spec_1000 = spine_spec("f0", 1000, false, &[], "g");
        let _ = assert_parity_and_monotone(
            &format!("scale_1000x{chain}"),
            &script,
            &spec_1000,
            &format!("c{}", chain.saturating_sub(1)),
            true,
        )?;
    }
    Ok(())
}

#[test]
fn lazy_delta_preserves_late_alignment_and_boundaries() -> Made<()> {
    on_big_stack(|| {
        let over_4096 = build_rescan_script(4200, 20, 0, 2, true, &[4199], "c5")?;
        let spec_4200 = spine_spec("f1", 4200, false, &[4199], "c5");
        let _ =
            assert_parity_and_monotone("late_arg_at_index_0", &over_4096, &spec_4200, "c19", true)?;

        let script_4095 = build_rescan_script(4096, 15, 0, 2, true, &[1], "c5")?;
        let spec_4096_1 = spine_spec("f1", 4096, false, &[1], "c5");
        let _ =
            assert_parity_and_monotone("late_arg_4094", &script_4095, &spec_4096_1, "c14", true)?;

        let script_dup = build_rescan_script(4096, 12, 0, 1, true, &[10, 4085], "c5")?;
        let spec_dup = spine_spec("f0", 4096, false, &[10, 4085], "c5");
        let (_, dup_head) =
            assert_parity_and_monotone("dup_keeps_smallest", &script_dup, &spec_dup, "c11", true)?;
        let spec_small_only = spine_spec("f0", 4096, false, &[4085], "c5");
        let (_, small_head) = assert_parity_and_monotone(
            "dup_small_only",
            &script_dup,
            &spec_small_only,
            "c11",
            true,
        )?;
        let spec_large_only = spine_spec("f0", 4096, false, &[10], "c5");
        let (_, large_head) = assert_parity_and_monotone(
            "dup_large_only",
            &script_dup,
            &spec_large_only,
            "c11",
            true,
        )?;
        assert_eq!(dup_head.steps, small_head.steps);
        assert!(
            small_head.steps < large_head.steps,
            "expected smallest duplicate index to cost fewer steps: small={} large={}",
            small_head.steps,
            large_head.steps
        );

        let script_boundary_miss = build_rescan_script(4100, 12, 0, 1, true, &[0], "c5")?;
        let spec_miss = spine_spec("f0", 4100, false, &[0], "c5");
        let _ = assert_parity_and_monotone(
            "boundary_over_align",
            &script_boundary_miss,
            &spec_miss,
            "c11",
            true,
        )?;

        let script_miss_inside_4096 = build_rescan_script(3000, 25, 0, 1, true, &[500], "c5")?;
        let spec_3000 = spine_spec("f0", 3000, false, &[500], "c5");
        let _ = assert_parity_and_monotone(
            "late_align_3000x25",
            &script_miss_inside_4096,
            &spec_3000,
            "c24",
            true,
        )?;
        Ok(())
    })
}

#[test]
fn lazy_delta_enforces_constrained_heap_and_depth_cliffs() -> Made<()> {
    let script = build_rescan_script(120, 16, 0, 2, true, &[10, 110], "c5")?;
    let spec = spine_spec("f1", 120, false, &[10, 110], "c5");
    for switches in [Switches::ALL, Switches::NONE] {
        let base = measure_delta(&script, switches, TEST_LIMITS, None, &spec, "c15", true)?
            .map_err(|err| format!("cliff base {switches:?} failed: {err:?}"))?;
        let head = measure_delta(&script, switches, TEST_LIMITS, None, &spec, "c15", false)?
            .map_err(|err| format!("cliff head {switches:?} failed: {err:?}"))?;
        assert_eq!(base, head);
        let exact_nodes = find_min_nodes(
            &script,
            switches,
            base.steps,
            TEST_LIMITS.max_depth,
            &spec,
            "c15",
        )?;
        let ok_nodes = Limits {
            max_steps: base.steps,
            max_nodes: exact_nodes,
            max_depth: 16,
        };
        assert_eq!(
            measure_with_core_limits(&script, switches, ok_nodes, &spec, "c15", false)?
                .map(|s| s.ok),
            Ok(true)
        );
        let fail_nodes = Limits {
            max_nodes: exact_nodes.saturating_sub(1),
            ..ok_nodes
        };
        let node_ref = measure_with_core_limits(&script, switches, fail_nodes, &spec, "c15", true)?;
        let node_head =
            measure_with_core_limits(&script, switches, fail_nodes, &spec, "c15", false)?;
        let nodes_code = Code::from(Fail::Nodes);
        assert_eq!(node_ref, Err(nodes_code));
        assert_eq!(node_head, Err(nodes_code));
        let fail_steps = Limits {
            max_steps: base.steps.saturating_sub(1),
            ..ok_nodes
        };
        let step_ref = measure_with_core_limits(&script, switches, fail_steps, &spec, "c15", true)?;
        let step_head =
            measure_with_core_limits(&script, switches, fail_steps, &spec, "c15", false)?;
        assert_eq!(step_ref, Err(Code::STEPS));
        assert_eq!(step_head, Err(Code::STEPS));
        let min_depth = find_min_depth(&script, switches, exact_nodes, base.steps, &spec, "c15")?;
        let fail_depth = Limits {
            max_depth: min_depth.saturating_sub(1),
            ..ok_nodes
        };
        let depth_ref =
            measure_with_core_limits(&script, switches, fail_depth, &spec, "c15", true)?;
        let depth_head =
            measure_with_core_limits(&script, switches, fail_depth, &spec, "c15", false)?;
        assert_eq!(depth_ref, Err(Code::DEPTH));
        assert_eq!(depth_head, Err(Code::DEPTH));
        let ok_depth = Limits {
            max_depth: min_depth,
            ..ok_nodes
        };
        assert_eq!(
            measure_with_core_limits(&script, switches, ok_depth, &spec, "c15", true)?
                .map(|s| s.ok),
            Ok(true)
        );
        assert_eq!(
            measure_with_core_limits(&script, switches, ok_depth, &spec, "c15", false)?
                .map(|s| s.ok),
            Ok(true)
        );
    }
    Ok(())
}
