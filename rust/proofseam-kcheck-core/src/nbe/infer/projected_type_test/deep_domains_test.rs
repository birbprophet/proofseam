use alloc::format;
use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::super::model::script::{LIMITS, Made, Random, Script, Setup};
use super::super::super::state::Switches;
use super::harness_test::{open_and_run, probe_proj_held, run_sequence};

fn check_reset_isolation(script: &Script, deep_limits: crate::limits::Limits) -> Made<()> {
    let mut session = open_and_run(script, Setup::PLAIN)?;
    let mut check_err: Option<String> = None;
    session
        .checker
        .inside(&mut session.own.store, |core| {
            core.reset();
            core.steps = 0;
            core.ceiling = deep_limits.max_steps;
            core.limits = deep_limits;
            if let Err(err) = probe_proj_held(core, "PolyPi", "s0", 150) {
                check_err = Some(err);
                return;
            }
            core.reset();
            assert_eq!(core.caches.proj.held(), 0);
            if let Err(err) = probe_proj_held(core, "PolyPi", "s1", 150) {
                check_err = Some(err);
                return;
            }
            core.caches.begin_pending();
            assert_eq!(core.caches.proj.held(), 0);
            core.caches.end_pending();
            assert_eq!(core.caches.proj.held(), 0);
        })
        .map_err(|err| format!("{err:?}"))?;
    check_err.map_or(Ok(()), Err)
}

#[test]
fn proj_cache_reset_isolation_and_poly_param_root_guard() -> Made<()> {
    let mut text = String::from(
        "(axiom A () Type)\n\
         (axiom Pu (u) (-> (S (s u)) (S (s u))))\n\
         (data PolyPi (u) 1 0 0 - (! (X (S (s u))) (S (s u)))\n\
           ((PolyPi.mk 160 (! (X (S (s u))) ",
    );
    let mut mk_args = String::new();
    let mut mk_binders = String::new();
    for i in 0..160_usize {
        if i == 0 {
            let _ = write!(mk_binders, "(f0 X) ");
        } else if i & 1 == 0 {
            let _ = write!(mk_binders, "(f{i} (-> X ((@ Pu u) X))) ");
        } else {
            let _ = write!(mk_binders, "(f{i} (-> A X)) ");
        }
        let _ = write!(mk_args, " f{i}");
    }
    let _ = writeln!(
        text,
        "{mk_binders}((@ PolyPi u) X))))\n\
         ((PolyPi.rec (v u) n 1 1 ((X (S (s u))) (m (-> ((@ PolyPi u) X) (S v)))\n\
           (i (! {mk_binders}(m ((@ PolyPi.mk u) X{mk_args})))))\n\
           (! (t ((@ PolyPi u) X)) (m t))\n\
           ((PolyPi.mk 160 (\\ {mk_binders}(i{mk_args})))))))\n\
         (axiom s0 () ((@ PolyPi 0) A))\n\
         (axiom s1 () ((@ PolyPi 1) (S 1)))"
    );
    let script = Script::parse(&text)?;
    let deep_limits = crate::limits::Limits {
        max_depth: 1 << 14,
        max_steps: 20_000_000,
        max_nodes: 500_000,
    };
    let queries = [
        ("s0", 0),
        ("s0", 130),
        ("s0", 145),
        ("s0", 159),
        ("s1", 130),
        ("s1", 145),
        ("s1", 159),
        ("s0", 158),
    ];
    for switches in [Switches::ALL, Switches::NONE] {
        let mut fast = open_and_run(
            &script,
            Setup {
                limits: deep_limits,
                switches,
                ..Setup::PLAIN
            },
        )?;
        let mut slow = open_and_run(
            &script,
            Setup {
                limits: deep_limits,
                switches,
                ..Setup::PLAIN
            },
        )?;
        let fo = run_sequence(
            &mut fast,
            "PolyPi",
            &queries,
            true,
            deep_limits.max_steps,
            deep_limits.max_nodes,
        )?;
        let so = run_sequence(
            &mut slow,
            "PolyPi",
            &queries,
            false,
            deep_limits.max_steps,
            deep_limits.max_nodes,
        )?;
        for (k, ((f, fs, ..), (s, ss, ..))) in fo.iter().zip(so.iter()).enumerate() {
            assert!(f.is_ok(), "PolyPi query {k} must succeed, got {f:?}");
            assert_eq!(f, s, "PolyPi query {k} mismatch (switches={switches:?})");
            assert!(
                fs <= ss,
                "PolyPi query {k} overcharged: head={fs} > ref={ss}"
            );
        }
    }
    check_reset_isolation(&script, deep_limits)
}

fn review_decl_script(second_idx: u32) -> Made<Script> {
    let mut field_tys = vec![String::from("A"); 131];
    if let Some(slot) = field_tys.get_mut(129) {
        *slot = String::from("(let y A f0 (-> A (P f0)))");
    }
    if let Some(slot) = field_tys.get_mut(130) {
        *slot = String::from("(-> A (P f128))");
    }
    let mut full = String::from("(axiom A () Type) (axiom P () (-> A Type))\n");
    let (mut mk_binders, mut mk_args) = (String::new(), String::new());
    for (idx, ty) in field_tys.iter().enumerate() {
        let _ = write!(mk_binders, " (f{idx} {ty})");
        let _ = write!(mk_args, " f{idx}");
    }
    let _ = writeln!(
        full,
        "(data Review () 0 0 0 - Type ((Review.mk 131 (!{mk_binders} Review)))\n\
         ((Review.rec (u) n 1 1 ((m (-> Review (S u))) (i (!{mk_binders} (m (Review.mk{mk_args})))))\n\
         (! (t Review) (m t)) ((Review.mk 131 (\\{mk_binders} (i{mk_args})))))))\n\
         (axiom s0 () Review)\n\
         (axiom use () (-> (-> A (P (. Review 0 s0))) (-> (-> A (P (. Review {second_idx} s0))) A)))\n\
         (def probe () A (use (. Review 129 s0) (. Review 130 s0)))"
    );
    Script::parse(&full)
}

#[test]
fn deep_let_domain_does_not_corrupt_proj_anchor() -> Made<()> {
    let valid_script = review_decl_script(128)?;
    let invalid_script = review_decl_script(0)?;
    for switches in [Switches::ALL, Switches::NONE] {
        let setup = Setup {
            switches,
            ..Setup::PLAIN
        };
        let valid_res = open_and_run(&valid_script, setup);
        assert_eq!(
            valid_res.err(),
            None,
            "Review valid j=128 rejected (switches={switches:?})"
        );
        let invalid_res = open_and_run(&invalid_script, setup);
        assert!(
            invalid_res.is_err(),
            "Review invalid j=0 falsely accepted (switches={switches:?})"
        );
    }
    let mut normal = open_and_run(&valid_script, Setup::PLAIN)?;
    let mut nocache = open_and_run(
        &valid_script,
        Setup {
            switches: Switches::NONE,
            ..Setup::PLAIN
        },
    )?;
    let mut normal_steps = 0_u64;
    let mut nocache_steps = 0_u64;
    normal
        .checker
        .inside(&mut normal.own.store, |core| {
            normal_steps = core.steps;
        })
        .map_err(|err| format!("{err:?}"))?;
    nocache
        .checker
        .inside(&mut nocache.own.store, |core| {
            nocache_steps = core.steps;
        })
        .map_err(|err| format!("{err:?}"))?;
    assert!(
        normal_steps <= nocache_steps,
        "Review budget regression: normal={normal_steps} > none={nocache_steps}"
    );
    Ok(())
}

fn check_mixed_deep_domains(switches: Switches) -> Made<()> {
    let mut full = String::from(
        "(axiom A () Type) (axiom P () (-> A Type))\n\
         (data Wrap () 0 0 0 - Type ((Wrap.mk 1 (! (x A) Wrap)))\n\
         ((Wrap.rec (u) n 1 1 ((m (-> Wrap (S u))) (i (! (x A) (m (Wrap.mk x)))))\n\
         (! (t Wrap) (m t)) ((Wrap.mk 1 (\\ (x A) (i x)))))))\n",
    );
    let field_tys: Vec<String> = (0..160_usize)
        .map(|i| match i {
            0 | 128 => String::from("A"),
            129 => String::from("(let y A f0 (-> A (P f0)))"),
            130 => String::from("(-> A (P f128))"),
            135 => String::from("(let y A f128 (-> A (P y)))"),
            140 => String::from("(let y A f0 (P y))"),
            145 => String::from("(-> A (P f0))"),
            150 => String::from("(let y A f128 (-> A (P f0)))"),
            155 => String::from("(-> A (P (. Wrap 0 (Wrap.mk f0))))"),
            _ if i.trailing_zeros() >= 2 => String::from("(-> A (P f0))"),
            _ if i & 3 == 1 => String::from("(let y A f0 (-> A (P f0)))"),
            _ => String::from("(P f0)"),
        })
        .collect();
    let (mut mk_binders, mut mk_args) = (String::new(), String::new());
    for (idx, ty) in field_tys.iter().enumerate() {
        let _ = write!(mk_binders, " (f{idx} {ty})");
        let _ = write!(mk_args, " f{idx}");
    }
    let _ = writeln!(
        full,
        "(data MixDeep () 0 0 0 - Type ((MixDeep.mk 160 (!{mk_binders} MixDeep)))\n\
         ((MixDeep.rec (u) n 1 1 ((m (-> MixDeep (S u))) (i (!{mk_binders} (m (MixDeep.mk{mk_args})))))\n\
         (! (t MixDeep) (m t)) ((MixDeep.mk 160 (\\{mk_binders} (i{mk_args})))))))\n\
         (axiom s0 () MixDeep) (axiom s1 () MixDeep)"
    );
    let script = Script::parse(&full)?;
    let mut rng = Random::new(0x1357_2468);
    let mut queries = vec![
        ("s0", 129_u32),
        ("s0", 130),
        ("s0", 135),
        ("s0", 140),
        ("s0", 145),
        ("s0", 150),
        ("s0", 155),
        ("s0", 159),
        ("s0", 158),
        ("s0", 130),
        ("s0", 129),
    ];
    for _ in 0..40 {
        let idx = u32::try_from(rng.below(160)).unwrap_or(0);
        let subj = if rng.below(2) == 0 { "s0" } else { "s1" };
        queries.push((subj, idx));
    }
    let setup = Setup {
        switches,
        ..Setup::PLAIN
    };
    let mut fast = open_and_run(&script, setup)?;
    let mut slow = open_and_run(&script, setup)?;
    let fo = run_sequence(
        &mut fast,
        "MixDeep",
        &queries,
        true,
        LIMITS.max_steps,
        LIMITS.max_nodes,
    )?;
    let so = run_sequence(
        &mut slow,
        "MixDeep",
        &queries,
        false,
        LIMITS.max_steps,
        LIMITS.max_nodes,
    )?;
    for (k, ((f, fs, ..), (s, ss, ..))) in fo.iter().zip(so.iter()).enumerate() {
        assert!(f.is_ok(), "MixDeep query {k} must succeed, got {f:?}");
        assert_eq!(f, s, "MixDeep query {k} mismatch (switches={switches:?})");
        assert!(
            fs <= ss,
            "MixDeep query {k} overcharged: head={fs} > ref={ss}"
        );
    }
    Ok(())
}

#[test]
fn mixed_deep_let_app_proj_pi_domains_preserve_exact_semantics() -> Made<()> {
    for switches in [Switches::ALL, Switches::NONE] {
        check_mixed_deep_domains(switches)?;
    }
    Ok(())
}
