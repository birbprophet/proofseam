use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use super::super::super::fail::{Code, Fail, Res};
use super::super::super::model::script::{LIMITS, Made, Script, Setup};
use super::super::super::state::Switches;
use super::super::super::value::Val;
use super::harness_test::{
    StructSpec, lookup_const, open_and_run, probe_proj_held, run_sequence, run_sequence_with_after,
    struct_script_ex,
};

fn verify_isolated_anchor_cap() -> Made<()> {
    let tight_limits = crate::limits::Limits {
        max_steps: 20_000_000,
        max_depth: 1 << 14,
        max_nodes: 100,
    };
    let mut headroom_session = open_and_run(
        &Script::parse("(axiom A () Type)")?,
        Setup {
            limits: tight_limits,
            ..Setup::PLAIN
        },
    )?;
    let mut check_err: Option<String> = None;
    headroom_session
        .checker
        .inside(&mut headroom_session.own.store, |core| {
            core.reset();
            core.steps = 0;
            core.ceiling = tight_limits.max_steps;
            core.limits = tight_limits;
            let cap = core.heap.anchor_context_cap();
            let Ok(cap_u32) = u32::try_from(cap) else {
                check_err = Some(String::from("cap overflow"));
                return;
            };
            assert_eq!(cap, 1 << 16);
            let Ok((_, a_val)) = lookup_const(core, "A") else {
                check_err = Some(String::from("lookup A failed"));
                return;
            };
            let Ok(b_val) = core.heap.local(1, a_val) else {
                check_err = Some(String::from("local b failed"));
                return;
            };
            let past_half = vec![a_val; 50];
            let Ok(Some(prefix)) = core.heap.extend_chain(0, &past_half) else {
                check_err = Some(String::from("expected Ok(Some) beyond max_nodes / 2"));
                return;
            };
            assert_eq!(core.heap.anchor_contexts(), 50);
            let mut at = prefix;
            let mut remaining = cap.saturating_sub(50);
            let mut toggle = false;
            while remaining > 0 {
                let chunk = remaining.min(1024);
                let vals: Vec<Val> = (0..chunk)
                    .map(|_| {
                        toggle = !toggle;
                        if toggle { b_val } else { a_val }
                    })
                    .collect();
                let Ok(Some(next)) = core.heap.extend_chain(at, &vals) else {
                    check_err = Some(format!(
                        "expected Ok(Some) before cap, remaining={remaining}"
                    ));
                    return;
                };
                at = next;
                remaining = remaining.saturating_sub(chunk);
            }
            assert_eq!(core.heap.anchor_contexts(), cap_u32);
            assert_eq!(core.heap.extend_chain(at, &[b_val]), Ok(None));
            assert_eq!(core.heap.anchor_contexts(), cap_u32);
            core.heap.clear();
            assert_eq!(core.heap.anchor_contexts(), 0);
        })
        .map_err(|err| format!("{err:?}"))?;
    check_err.map_or(Ok(()), Err)
}

fn find_proj_cliff(script: &Script, queries: &[(&str, u32)], switches: Switches, kind: u8) -> u64 {
    let run_cap = |max_steps: u64, max_nodes: u32, max_depth: u32| -> Res<bool> {
        let lim = crate::limits::Limits {
            max_steps,
            max_depth,
            max_nodes,
        };
        let Ok(mut s) = open_and_run(
            script,
            Setup {
                limits: lim,
                switches,
                ..Setup::PLAIN
            },
        ) else {
            return Err(Fail::Nodes.into());
        };
        let out = run_sequence(&mut s, "LetDeep", queries, true, max_steps, max_nodes)
            .map_err(|_| Code::from(Fail::Nodes))?;
        for (res, ..) in out {
            res?;
        }
        Ok(true)
    };
    let (mut lo, mut hi) = (
        0_u64,
        if kind == 0 {
            2_000_000_u64
        } else if kind == 1 {
            200_000
        } else {
            4_096
        },
    );
    while lo < hi {
        let mid = lo.midpoint(hi);
        let ok = match kind {
            0 => run_cap(mid, 200_000, 4_096),
            1 => run_cap(2_000_000, u32::try_from(mid).unwrap_or(u32::MAX), 4_096),
            _ => run_cap(2_000_000, 200_000, u32::try_from(mid).unwrap_or(u32::MAX)),
        }
        .is_ok();
        if ok {
            hi = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    lo
}

fn verify_let_deep_equivalence(script: &Script, queries: &[(&str, u32)]) -> Made<()> {
    let mut fast = open_and_run(script, Setup::PLAIN)?;
    let mut ref_s = open_and_run(script, Setup::PLAIN)?;
    let fo = run_sequence(
        &mut fast,
        "LetDeep",
        queries,
        true,
        LIMITS.max_steps,
        LIMITS.max_nodes,
    )?;
    let ro = run_sequence(
        &mut ref_s,
        "LetDeep",
        queries,
        false,
        LIMITS.max_steps,
        LIMITS.max_nodes,
    )?;
    for (k, ((f, fs, ..), (r, rs, ..))) in fo.iter().zip(ro.iter()).enumerate() {
        assert!(f.is_ok(), "LetDeep query {k} failed: {f:?}");
        assert_eq!(f, r, "LetDeep query {k} mismatch");
        assert!(fs <= rs, "LetDeep query {k} overcharged: {fs} > {rs}");
    }
    let mut none_s = open_and_run(
        script,
        Setup {
            switches: Switches::NONE,
            ..Setup::PLAIN
        },
    )?;
    let mut none_proj_held = usize::MAX;
    let mut none_anchor_contexts = u32::MAX;
    let no = run_sequence_with_after(
        &mut none_s,
        "LetDeep",
        queries,
        true,
        LIMITS.max_steps,
        LIMITS.max_nodes,
        |core| {
            none_proj_held = core.caches.proj.held();
            none_anchor_contexts = core.heap.anchor_contexts();
        },
    )?;
    for (k, ((f, fs, ..), (n, ns, ..))) in fo.iter().zip(no.iter()).enumerate() {
        assert_eq!(f, n, "LetDeep query {k} mismatch vs Switches::NONE");
        assert!(fs <= ns, "LetDeep query {k} ALL={fs} > NONE={ns}");
    }
    assert_eq!(none_proj_held, 0);
    assert_eq!(none_anchor_contexts, 0);
    let mut check_err: Option<String> = None;
    fast.checker
        .inside(&mut fast.own.store, |core| {
            core.reset();
            core.steps = 0;
            core.ceiling = LIMITS.max_steps;
            core.limits = LIMITS;
            if let Err(err) = probe_proj_held(core, "LetDeep", "s0", 179) {
                check_err = Some(err);
                return;
            }
            core.reset();
            assert_eq!(core.caches.proj.held(), 0);
        })
        .map_err(|err| format!("{err:?}"))?;
    check_err.map_or(Ok(()), Err)
}

#[test]
fn extend_chain_headroom_fallback_and_unanchored_let_cli_budget() -> Made<()> {
    let mut field_tys: Vec<String> = (0..180_usize)
        .map(|i| {
            if i == 0 {
                String::from("A")
            } else if i % 4 == 1 {
                String::from("(let y A f0 (P f0))")
            } else if i % 4 == 2 {
                String::from("(P f0)")
            } else if i % 4 == 3 {
                String::from("(-> A (P f0))")
            } else {
                String::from("(let y A f0 (P y))")
            }
        })
        .collect();
    if let Some(slot) = field_tys.get_mut(179) {
        *slot = String::from("(let y A f0 (P f0))");
    }
    let script = struct_script_ex(&StructSpec {
        name: "LetDeep",
        universe_params: "",
        param_binders: &[],
        field_tys: &field_tys,
        target: "Type",
        large_elim: true,
        subject_args: "",
        v320: false,
        subject_count: 2,
    })?;
    verify_isolated_anchor_cap()?;
    let queries = [
        ("s0", 130_u32),
        ("s0", 145),
        ("s0", 179),
        ("s0", 150),
        ("s0", 131),
        ("s0", 178),
        ("s1", 179),
    ];
    let (all_steps, none_steps) = (
        find_proj_cliff(&script, &queries, Switches::ALL, 0),
        find_proj_cliff(&script, &queries, Switches::NONE, 0),
    );
    let (all_nodes, none_nodes) = (
        find_proj_cliff(&script, &queries, Switches::ALL, 1),
        find_proj_cliff(&script, &queries, Switches::NONE, 1),
    );
    let (all_depth, none_depth) = (
        find_proj_cliff(&script, &queries, Switches::ALL, 2),
        find_proj_cliff(&script, &queries, Switches::NONE, 2),
    );
    assert!(
        all_steps < 2_000_000 && all_nodes < 200_000 && all_depth < 4_096,
        "LetDeep cliff hit upper bound: ALL=({all_steps},{all_nodes},{all_depth})"
    );
    assert!(
        all_steps <= none_steps && all_nodes <= none_nodes && all_depth <= none_depth,
        "LetDeep budget regression: ALL=({all_steps},{all_nodes},{all_depth}) > NONE=({none_steps},{none_nodes},{none_depth})"
    );
    verify_let_deep_equivalence(&script, &queries)
}

#[test]
fn unanchored_pure_let_deep_chain_extends_rewinds_and_isolates_epochs() -> Made<()> {
    let mut field_tys: Vec<String> = (0..200_usize)
        .map(|i| {
            if i == 0 {
                String::from("A")
            } else {
                String::from("(let y A f0 (P f0))")
            }
        })
        .collect();
    if let Some(slot) = field_tys.get_mut(199) {
        *slot = String::from("(let y A f0 (P y))");
    }
    let script = struct_script_ex(&StructSpec {
        name: "PureLetDeep",
        universe_params: "",
        param_binders: &[],
        field_tys: &field_tys,
        target: "Type",
        large_elim: true,
        subject_args: "",
        v320: false,
        subject_count: 2,
    })?;
    let deep_limits = crate::limits::Limits {
        max_depth: 1 << 14,
        max_steps: 20_000_000,
        max_nodes: 500_000,
    };
    let queries = [
        ("s0", 129_u32),
        ("s0", 130),
        ("s0", 145),
        ("s0", 170),
        ("s0", 199),
        ("s0", 150),
        ("s0", 130),
        ("s0", 195),
        ("s1", 199),
    ];
    let setup = Setup {
        limits: deep_limits,
        ..Setup::PLAIN
    };
    let mut fast = open_and_run(&script, setup)?;
    let mut slow = open_and_run(&script, setup)?;
    let fo = run_sequence(
        &mut fast,
        "PureLetDeep",
        &queries,
        true,
        deep_limits.max_steps,
        deep_limits.max_nodes,
    )?;
    let so = run_sequence(
        &mut slow,
        "PureLetDeep",
        &queries,
        false,
        deep_limits.max_steps,
        deep_limits.max_nodes,
    )?;
    for (k, ((f, fs, ..), (s, ss, ..))) in fo.iter().zip(so.iter()).enumerate() {
        assert!(f.is_ok(), "PureLetDeep query {k} failed: {f:?}");
        assert_eq!(f, s, "PureLetDeep query {k} mismatch");
        assert!(fs <= ss, "PureLetDeep query {k} overcharged: {fs} > {ss}");
    }
    let mut check_err: Option<String> = None;
    fast.checker
        .inside(&mut fast.own.store, |core| {
            core.reset();
            core.steps = 0;
            core.ceiling = deep_limits.max_steps;
            core.limits = deep_limits;
            if let Err(err) = probe_proj_held(core, "PureLetDeep", "s0", 195) {
                check_err = Some(err);
                return;
            }
            core.caches.begin_pending();
            assert_eq!(core.caches.proj.held(), 0);
            core.caches.end_pending();
            assert_eq!(core.caches.proj.held(), 0);
            if let Err(err) = probe_proj_held(core, "PureLetDeep", "s1", 150) {
                check_err = Some(err);
                return;
            }
            core.reset();
            assert_eq!(core.caches.proj.held(), 0);
            assert_eq!(core.heap.anchor_contexts(), 0);
            if let Err(err) = probe_proj_held(core, "PureLetDeep", "s0", 199) {
                check_err = Some(err);
            }
        })
        .map_err(|err| format!("{err:?}"))?;
    check_err.map_or(Ok(()), Err)
}
