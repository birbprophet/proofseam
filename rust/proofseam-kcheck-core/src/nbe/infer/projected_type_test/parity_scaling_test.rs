use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use super::super::super::model::script::{LIMITS, Made, Random, Script, Setup};
use super::super::super::state::Switches;
use super::harness_test::{
    StructSpec, apply_v320_flags, assert_seq_parity, open_and_run, run_sequence, struct_script_ex,
};

const fn without(bit: u32) -> Switches {
    Switches(Switches::ALL.0 & !(1_u32.wrapping_shl(bit)))
}

fn check_count_parity(
    count: usize,
    setups: &[Setup],
    deep_limits: crate::limits::Limits,
) -> Made<()> {
    let count_u32 = u32::try_from(count).map_err(|_| "count")?;
    let nondep_tys = vec![String::from("A"); count];
    let nondep = struct_script_ex(&StructSpec {
        name: "ND",
        universe_params: "",
        param_binders: &[],
        field_tys: &nondep_tys,
        target: "Type",
        large_elim: true,
        subject_args: "",
        v320: false,
        subject_count: 2,
    })?;
    let param_tys = vec![String::from("X"); count];
    let param_binders = [(String::from("X"), String::from("Type"))];
    let param = struct_script_ex(&StructSpec {
        name: "NP",
        universe_params: "",
        param_binders: &param_binders,
        field_tys: &param_tys,
        target: "Type",
        large_elim: true,
        subject_args: "A",
        v320: false,
        subject_count: 2,
    })?;
    let param_app_tys = vec![String::from("(Q X)"); count];
    let param_app = struct_script_ex(&StructSpec {
        name: "NPA",
        universe_params: "",
        param_binders: &param_binders,
        field_tys: &param_app_tys,
        target: "Type",
        large_elim: true,
        subject_args: "A",
        v320: false,
        subject_count: 2,
    })?;
    let dep_tys: Vec<String> = (0..count)
        .map(|i| {
            if i == 0 {
                String::from("A")
            } else {
                String::from("(P f0)")
            }
        })
        .collect();
    let dep = struct_script_ex(&StructSpec {
        name: "Dep",
        universe_params: "",
        param_binders: &[],
        field_tys: &dep_tys,
        target: "Type",
        large_elim: true,
        subject_args: "",
        v320: false,
        subject_count: 2,
    })?;
    let probes = build_probes(count, count_u32);
    for &setup in setups {
        let _ = assert_seq_parity(&nondep, "ND", &probes, setup)?;
        let _ = assert_seq_parity(&param, "NP", &probes, setup)?;
        if count <= 512 || setup.switches == Switches::ALL {
            let _ = assert_seq_parity(&param_app, "NPA", &probes, setup)?;
            let _ = assert_seq_parity(&dep, "Dep", &probes, setup)?;
        }
    }
    if count == 2048 {
        assert_linear_2048(&dep, count, count_u32, deep_limits)?;
    }
    Ok(())
}

fn build_probes(count: usize, count_u32: u32) -> Vec<(&'static str, u32)> {
    if count == 2048 {
        return vec![
            ("s0", 0),
            ("s0", 1),
            ("s0", 2),
            ("s0", 127),
            ("s0", 128),
            ("s0", 512),
            ("s0", 1024),
            ("s0", 2047),
            ("s1", 2047),
            ("s1", 1024),
            ("s1", 0),
        ];
    }
    let mut rng = Random::new(u64::try_from(count).unwrap_or(0));
    let mut q = Vec::new();
    for i in 0..count_u32 {
        q.push(("s0", i));
    }
    for _ in 0..32 {
        let idx = u32::try_from(rng.below(count)).unwrap_or(0);
        q.push(("s1", idx));
    }
    q.push(("s0", count_u32));
    q
}

fn assert_linear_2048(
    dep: &Script,
    count: usize,
    count_u32: u32,
    deep_limits: crate::limits::Limits,
) -> Made<()> {
    let mut session = open_and_run(
        dep,
        Setup {
            limits: deep_limits,
            ..Setup::PLAIN
        },
    )?;
    let forward_q: Vec<(&str, u32)> = (0..count_u32).map(|i| ("s0", i)).collect();
    let forward_out = run_sequence(
        &mut session,
        "Dep",
        &forward_q,
        true,
        deep_limits.max_steps,
        deep_limits.max_nodes,
    )?;
    let forward_steps: u64 = forward_out.iter().map(|(_, s, _, _, _)| *s).sum();
    assert!(
        forward_steps < 50_000,
        "2048-field dependent forward scan took {forward_steps} steps (expected linear)"
    );
    let reverse_q: Vec<(&str, u32)> = (0..count_u32).rev().map(|i| ("s1", i)).collect();
    let reverse_out = run_sequence(
        &mut session,
        "Dep",
        &reverse_q,
        true,
        deep_limits.max_steps,
        deep_limits.max_nodes,
    )?;
    let reverse_steps: u64 = reverse_out.iter().map(|(_, s, _, _, _)| *s).sum();
    assert!(
        reverse_steps < 50_000,
        "2048-field dependent reverse scan took {reverse_steps} steps (expected linear)"
    );
    assert_eq!(forward_out.len(), count);
    for (i, ((f_res, _, _, _, _), (r_res, _, _, _, _))) in
        forward_out.iter().zip(reverse_out.iter().rev()).enumerate()
    {
        assert!(f_res.is_ok(), "forward {i} failed: {f_res:?}");
        assert!(r_res.is_ok(), "reverse {i} failed: {r_res:?}");
    }
    Ok(())
}

#[test]
fn large_structures_match_reference_and_scale_linearly() -> Made<()> {
    let deep_limits = crate::limits::Limits {
        max_depth: 1 << 14,
        max_steps: 200_000_000,
        max_nodes: 2_000_000,
    };
    let setups = [
        Setup {
            limits: deep_limits,
            ..Setup::PLAIN
        },
        Setup {
            limits: deep_limits,
            switches: without(0),
            ..Setup::PLAIN
        },
        Setup {
            limits: deep_limits,
            switches: without(8),
            ..Setup::PLAIN
        },
        Setup {
            limits: deep_limits,
            switches: Switches::NONE,
            ..Setup::PLAIN
        },
    ];
    for count in [150_usize, 512, 2048] {
        check_count_parity(count, &setups, deep_limits)?;
    }
    Ok(())
}

fn check_v320_prop_variants() -> Made<()> {
    let mut v320_type_tys = vec![String::from("HP"); 8];
    if let Some(slot) = v320_type_tys.get_mut(7) {
        *slot = String::from("A");
    }
    let v320_type = struct_script_ex(&StructSpec {
        name: "V320T",
        universe_params: "",
        param_binders: &[],
        field_tys: &v320_type_tys,
        target: "Type",
        large_elim: true,
        subject_args: "",
        v320: true,
        subject_count: 1,
    })?;
    let v320_setup = Setup {
        v320: true,
        ..Setup::PLAIN
    };
    let _ = assert_seq_parity(
        &v320_type,
        "V320T",
        &[("s0", 0), ("s0", 7), ("s0", 8)],
        v320_setup,
    )?;
    let mut v320_prop = struct_script_ex(&StructSpec {
        name: "V320P",
        universe_params: "",
        param_binders: &[],
        field_tys: &v320_type_tys,
        target: "Prop",
        large_elim: false,
        subject_args: "",
        v320: true,
        subject_count: 1,
    })?;
    apply_v320_flags(&mut v320_prop, false, false);
    let _ = assert_seq_parity(
        &v320_prop,
        "V320P",
        &[("s0", 0), ("s0", 7), ("s0", 8)],
        v320_setup,
    )?;
    Ok(())
}

#[test]
fn prop_restrictions_and_mixed_dependencies_match_reference() -> Made<()> {
    let mut mixed_tys = vec![String::from("HP"); 16];
    if let Some(slot) = mixed_tys.get_mut(3) {
        *slot = String::from("A");
    }
    if let Some(slot) = mixed_tys.get_mut(8) {
        *slot = String::from("(HQ f0)");
    }
    let mixed = struct_script_ex(&StructSpec {
        name: "Mixed",
        universe_params: "",
        param_binders: &[],
        field_tys: &mixed_tys,
        target: "Prop",
        large_elim: false,
        subject_args: "",
        v320: false,
        subject_count: 2,
    })?;
    let queries = [
        ("s0", 8),
        ("s0", 3),
        ("s0", 0),
        ("s0", 15),
        ("s0", 8),
        ("s1", 3),
        ("s1", 8),
        ("s1", 0),
    ];
    for setup in [
        Setup::PLAIN,
        Setup {
            switches: Switches::NONE,
            ..Setup::PLAIN
        },
    ] {
        let _ = assert_seq_parity(&mixed, "Mixed", &queries, setup)?;
    }
    let mut bad_dep_tys = vec![String::from("HP"); 16];
    if let Some(slot) = bad_dep_tys.get_mut(2) {
        *slot = String::from("A");
    }
    if let Some(slot) = bad_dep_tys.get_mut(10) {
        *slot = String::from("(QP f2)");
    }
    let bad_dep = struct_script_ex(&StructSpec {
        name: "BadDep",
        universe_params: "",
        param_binders: &[],
        field_tys: &bad_dep_tys,
        target: "Prop",
        large_elim: false,
        subject_args: "",
        v320: false,
        subject_count: 2,
    })?;
    let bad_queries = [
        ("s0", 0),
        ("s0", 2),
        ("s0", 3),
        ("s0", 15),
        ("s0", 10),
        ("s0", 1),
        ("s0", 12),
    ];
    for setup in [
        Setup::PLAIN,
        Setup {
            switches: Switches::NONE,
            ..Setup::PLAIN
        },
    ] {
        let _ = assert_seq_parity(&bad_dep, "BadDep", &bad_queries, setup)?;
    }
    check_v320_prop_variants()
}

fn check_cache_eviction_and_hygiene() -> Made<()> {
    let dep_tys: Vec<String> = (0..64)
        .map(|i| {
            if i == 0 {
                String::from("A")
            } else {
                String::from("(P f0)")
            }
        })
        .collect();
    let many_subj = struct_script_ex(&StructSpec {
        name: "Evict",
        universe_params: "",
        param_binders: &[],
        field_tys: &dep_tys,
        target: "Type",
        large_elim: true,
        subject_args: "",
        v320: false,
        subject_count: 48,
    })?;
    let mut rng = Random::new(2026);
    let mut queries = Vec::with_capacity(240);
    let names: Vec<String> = (0..48).map(|i| format!("s{i}")).collect();
    let mut session = open_and_run(&many_subj, Setup::PLAIN)?;
    let mut ref_session = open_and_run(&many_subj, Setup::PLAIN)?;
    for _ in 0..240 {
        let s = rng.below(48);
        let idx = u32::try_from(rng.below(64)).unwrap_or(0);
        if let Some(sn) = names.get(s) {
            queries.push((sn.as_str(), idx));
        }
    }
    let fast_out = run_sequence(
        &mut session,
        "Evict",
        &queries,
        true,
        LIMITS.max_steps,
        LIMITS.max_nodes,
    )?;
    let slow_out = run_sequence(
        &mut ref_session,
        "Evict",
        &queries,
        false,
        LIMITS.max_steps,
        LIMITS.max_nodes,
    )?;
    for (k, ((f, _, _, _, _), (s, _, _, _, _))) in fast_out.iter().zip(slow_out.iter()).enumerate()
    {
        assert_eq!(f, s, "eviction probe {k} mismatch");
    }
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.caches.begin_pending();
            assert_eq!(core.caches.held().iter().sum::<usize>(), 0);
            core.caches.end_pending();
            assert_eq!(core.caches.held().iter().sum::<usize>(), 0);
            core.reset();
            assert_eq!(core.caches.held().iter().sum::<usize>(), 0);
        })
        .map_err(|err| format!("{err:?}"))?;
    Ok(())
}

#[test]
fn universe_polymorphic_alias_telescope_and_eviction_match_reference() -> Made<()> {
    let poly_text = "\
        (axiom A () Type)\n\
        (axiom Pu (u) (-> (S (s u)) (S (s u))))\n\
        (data Poly (u) 1 0 0 - (! (X (S (s u))) (S (s u)))\n\
          ((Poly.mk 4 (! (X (S (s u))) (f0 X) (f1 ((@ Pu u) X)) (f2 X) (f3 ((@ Pu u) X)) ((@ Poly u) X))))\n\
          ((Poly.rec (v u) n 1 1 ((X (S (s u))) (m (-> ((@ Poly u) X) (S v)))\n\
            (i (! (f0 X) (f1 ((@ Pu u) X)) (f2 X) (f3 ((@ Pu u) X)) (m ((@ Poly.mk u) X f0 f1 f2 f3)))))\n\
            (! (t ((@ Poly u) X)) (m t))\n\
            ((Poly.mk 4 (\\ (f0 X) (f1 ((@ Pu u) X)) (f2 X) (f3 ((@ Pu u) X)) (i f0 f1 f2 f3)))))))\n\
        (axiom s0 () ((@ Poly 0) A))\n\
        (axiom s1 () ((@ Poly 1) (S 1)))\n";
    let poly = Script::parse(poly_text)?;
    let _ = assert_seq_parity(
        &poly,
        "Poly",
        &[
            ("s0", 0),
            ("s0", 1),
            ("s0", 2),
            ("s0", 3),
            ("s1", 0),
            ("s1", 1),
            ("s1", 2),
            ("s1", 3),
            ("s0", 1),
            ("s0", 4),
        ],
        Setup::PLAIN,
    )?;

    let alias_tail_text = "\
        (axiom A () Type)\n\
        (axiom P () (-> A Type))\n\
        (def Wrap () (-> Type Type) (\\ (T Type) T))\n\
        (data Alias () 0 0 0 - Type\n\
          ((Alias.mk 3 (! (f0 A) (f1 (P f0)) (Wrap (-> A Alias)))))\n\
          ((Alias.rec (u) n 1 1 ((m (-> Alias (S u)))\n\
            (i (! (f0 A) (f1 (P f0)) (f2 A) (m (Alias.mk f0 f1 f2)))))\n\
            (! (t Alias) (m t))\n\
            ((Alias.mk 3 (\\ (f0 A) (f1 (P f0)) (f2 A) (i f0 f1 f2)))))))\n\
        (axiom s0 () Alias)\n";
    let alias_tail = Script::parse(alias_tail_text)?;
    let _ = assert_seq_parity(
        &alias_tail,
        "Alias",
        &[("s0", 0), ("s0", 1), ("s0", 2), ("s0", 3)],
        Setup::PLAIN,
    )?;
    check_cache_eviction_and_hygiene()
}
