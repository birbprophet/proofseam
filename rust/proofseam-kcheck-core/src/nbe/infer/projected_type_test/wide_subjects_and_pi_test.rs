use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use super::super::super::model::script::{Made, Random, Script, Setup};
use super::super::super::state::Switches;
use super::harness_test::{StructSpec, open_and_run, run_sequence, struct_script_ex};

fn assert_sample_matrix(
    script: &Script,
    name: &str,
    field_count: usize,
    names: &[String],
    deep_limits: crate::limits::Limits,
) -> Made<()> {
    let mut sample_queries = Vec::new();
    let mut rng = Random::new(0x0691_425b);
    let sample_fields: Vec<u32> = [
        0_usize,
        1,
        16,
        128,
        129,
        256,
        field_count.wrapping_shr(1),
        field_count.saturating_sub(1),
    ]
    .into_iter()
    .filter(|&i| i < field_count)
    .filter_map(|i| u32::try_from(i).ok())
    .collect();
    for &idx in &sample_fields {
        for _ in 0..4 {
            let s = rng.below(names.len());
            if let Some(sn) = names.get(s) {
                sample_queries.push((sn.as_str(), idx));
            }
        }
    }
    let full = Setup {
        limits: deep_limits,
        ..Setup::PLAIN
    };
    let none = Setup {
        limits: deep_limits,
        switches: Switches::NONE,
        ..Setup::PLAIN
    };
    let mut fast_sample = open_and_run(script, full)?;
    let mut ref_sample = open_and_run(script, full)?;
    let mut none_sample = open_and_run(script, none)?;
    let f_s = run_sequence(
        &mut fast_sample,
        name,
        &sample_queries,
        true,
        deep_limits.max_steps,
        deep_limits.max_nodes,
    )?;
    let r_s = run_sequence(
        &mut ref_sample,
        name,
        &sample_queries,
        false,
        deep_limits.max_steps,
        deep_limits.max_nodes,
    )?;
    let n_s = run_sequence(
        &mut none_sample,
        name,
        &sample_queries,
        true,
        deep_limits.max_steps,
        deep_limits.max_nodes,
    )?;
    for (k, (((f, f_steps, ..), (r, r_steps, ..)), (n, n_steps, ..))) in
        f_s.iter().zip(r_s.iter()).zip(n_s.iter()).enumerate()
    {
        assert!(f.is_ok(), "{name} sample {k} unexpectedly failed: {f:?}");
        assert_eq!(f, r, "{name} sample {k} mismatch vs ref");
        assert_eq!(f, n, "{name} sample {k} mismatch vs Switches::NONE");
        let _ = (f_steps, r_steps, n_steps);
    }
    Ok(())
}

fn check_subjects_and_fields_parity(
    name: &str,
    field_count: usize,
    subject_count: usize,
    pi_domains: bool,
    with_param: bool,
    deep_limits: crate::limits::Limits,
) -> Made<u64> {
    let field_tys: Vec<String> = (0..field_count)
        .map(|i| {
            if i == 0 {
                String::from("A")
            } else if pi_domains {
                if with_param && i.wrapping_rem(7) == 0 {
                    String::from("(-> X ((@ UBox 1) (P f0)))")
                } else if with_param && i.wrapping_rem(5) == 0 {
                    String::from("(-> X (P f0))")
                } else {
                    String::from("(-> A (P f0))")
                }
            } else {
                String::from("(P f0)")
            }
        })
        .collect();
    let param_binders: Vec<(String, String)> = if with_param {
        vec![(String::from("X"), String::from("Type"))]
    } else {
        Vec::new()
    };
    let script = struct_script_ex(&StructSpec {
        name,
        universe_params: "",
        param_binders: &param_binders,
        field_tys: &field_tys,
        target: "Type",
        large_elim: true,
        subject_args: if with_param { "A" } else { "" },
        v320: false,
        subject_count,
    })?;
    let names: Vec<String> = (0..subject_count).map(|i| format!("s{i}")).collect();
    let mut queries = Vec::new();
    for i in 0..field_count {
        let idx = u32::try_from(i).map_err(|_| "idx")?;
        for sn in &names {
            queries.push((sn.as_str(), idx));
        }
    }
    let mut fast = open_and_run(
        &script,
        Setup {
            limits: deep_limits,
            ..Setup::PLAIN
        },
    )?;
    let fast_out = run_sequence(
        &mut fast,
        name,
        &queries,
        true,
        deep_limits.max_steps,
        deep_limits.max_nodes,
    )?;
    let fast_steps: u64 = fast_out.iter().map(|(_, s, _, _, _)| *s).sum();
    for (k, (res, _, _, _, _)) in fast_out.iter().enumerate() {
        assert!(res.is_ok(), "{name} query {k} failed: {res:?}");
    }
    assert_sample_matrix(&script, name, field_count, &names, deep_limits)?;
    Ok(fast_steps)
}

#[test]
fn wide_subject_sets_large_telescopes_and_pi_domains_scale_without_thrashing() -> Made<()> {
    let deep_limits = crate::limits::Limits {
        max_depth: 1 << 14,
        max_steps: 200_000_000,
        max_nodes: 2_000_000,
    };
    for (name, n, k, pi, param) in [
        ("Thrash33", 200, 33, false, false),
        ("Thrash64", 160, 64, false, false),
        ("Wide1600", 1600, 32, false, false),
        ("PiDom", 220, 33, true, false),
        ("PiParam", 220, 12, true, true),
    ] {
        let steps = check_subjects_and_fields_parity(name, n, k, pi, param, deep_limits)?;
        let expected_linear_cap =
            u64::try_from(n.saturating_mul(k).saturating_mul(24)).unwrap_or(u64::MAX);
        assert!(
            steps < expected_linear_cap,
            "{name} (N={n}, K={k}, pi={pi}) took {steps} steps (cap {expected_linear_cap})"
        );
    }
    Ok(())
}

fn assert_pi_prop_pair(
    bad_script: &Script,
    good_script: &Script,
    queries: &[(&str, u32)],
    setup: Setup,
    deep_limits: crate::limits::Limits,
) -> Made<()> {
    let mut bad_fast = open_and_run(bad_script, setup)?;
    let mut bad_ref = open_and_run(bad_script, setup)?;
    let bf = run_sequence(
        &mut bad_fast,
        "PiBadProp",
        queries,
        true,
        deep_limits.max_steps,
        deep_limits.max_nodes,
    )?;
    let br = run_sequence(
        &mut bad_ref,
        "PiBadProp",
        queries,
        false,
        deep_limits.max_steps,
        deep_limits.max_nodes,
    )?;
    for (k, ((f, ..), (r, ..))) in bf.iter().zip(br.iter()).enumerate() {
        let expected_err = matches!(queries.get(k), Some(&(_, 10 | 150 | 160 | 179)));
        let expected_ok = matches!(queries.get(k), Some(&("s1", 0)));
        if expected_err {
            assert!(
                f.is_err(),
                "PiBadProp query {k} ({:?}) must fail closed, got {f:?}",
                queries.get(k)
            );
        } else if expected_ok {
            assert!(
                f.is_ok(),
                "PiBadProp query {k} ({:?}) must succeed, got {f:?}",
                queries.get(k)
            );
        }
        assert_eq!(f, r, "PiBadProp query {k} mismatch");
    }
    let mut good_fast = open_and_run(good_script, setup)?;
    let mut good_ref = open_and_run(good_script, setup)?;
    let gf = run_sequence(
        &mut good_fast,
        "PiGoodProp",
        queries,
        true,
        deep_limits.max_steps,
        deep_limits.max_nodes,
    )?;
    let gr = run_sequence(
        &mut good_ref,
        "PiGoodProp",
        queries,
        false,
        deep_limits.max_steps,
        deep_limits.max_nodes,
    )?;
    for (k, ((f, fs, ..), (r, rs, ..))) in gf.iter().zip(gr.iter()).enumerate() {
        assert!(f.is_ok(), "PiGoodProp query {k} must succeed, got {f:?}");
        assert_eq!(f, r, "PiGoodProp query {k} mismatch");
        assert!(
            fs <= rs,
            "PiGoodProp query {k} overcharged: head={fs} > ref={rs}"
        );
    }
    Ok(())
}

#[test]
fn pi_domain_backward_hit_and_prop_strict_negative_control() -> Made<()> {
    let deep_limits = crate::limits::Limits {
        max_depth: 1 << 14,
        max_steps: 20_000_000,
        max_nodes: 500_000,
    };
    let mut bad_tys: Vec<String> = (0..180_usize)
        .map(|i| {
            if i == 0 {
                String::from("HP")
            } else if i == 10 {
                String::from("A")
            } else if i == 150 {
                String::from("(-> HP (QP f10))")
            } else {
                String::from("(-> HP (HQ f0))")
            }
        })
        .collect();
    if let Some(slot) = bad_tys.get_mut(179) {
        *slot = String::from("(-> HP (HQ f0))");
    }
    let bad_script = struct_script_ex(&StructSpec {
        name: "PiBadProp",
        universe_params: "",
        param_binders: &[],
        field_tys: &bad_tys,
        target: "Prop",
        large_elim: false,
        subject_args: "",
        v320: false,
        subject_count: 2,
    })?;
    let mut good_tys: Vec<String> = (0..180_usize)
        .map(|i| {
            if i == 0 {
                String::from("HP")
            } else {
                String::from("(-> HP (HQ f0))")
            }
        })
        .collect();
    if let Some(slot) = good_tys.get_mut(10) {
        *slot = String::from("HP");
    }
    let good_script = struct_script_ex(&StructSpec {
        name: "PiGoodProp",
        universe_params: "",
        param_binders: &[],
        field_tys: &good_tys,
        target: "Prop",
        large_elim: true,
        subject_args: "",
        v320: false,
        subject_count: 2,
    })?;
    let queries = [
        ("s0", 179),
        ("s0", 150),
        ("s0", 10),
        ("s0", 140),
        ("s1", 0),
        ("s1", 179),
        ("s1", 160),
    ];
    for switches in [Switches::ALL, Switches::NONE] {
        assert_pi_prop_pair(
            &bad_script,
            &good_script,
            &queries,
            Setup {
                limits: deep_limits,
                switches,
                ..Setup::PLAIN
            },
            deep_limits,
        )?;
    }
    Ok(())
}
