use alloc::format;
use alloc::vec::Vec;

use super::super::super::constant::TelCache;
use super::super::super::fail::{Code, Fail};
use super::super::super::model::script::{LIMITS, Made, Random, Script, Session, Setup};
use super::super::super::state::{Core, Switches};
use super::super::super::term::{Node, TermId};
use super::{FailTag, Verdict, check_core_parity, check_script_parity, run_core_check, without};

#[test]
fn opt_param_auto_param_and_let_domains_match_reference() -> Made<()> {
    let text = "\
        (axiom A () Type) (axiom B () Type) (axiom a0 () A) (axiom a1 () A) (axiom b0 () B)\n\
        (axiom P () (-> A Type)) (axiom pa0 () (P a0)) (axiom pa1 () (P a1))\n\
        (def optParam (u) (! (T (S u)) (d T) (S u)) (\\ (T (S u)) (d T) T))\n\
        (def autoParam (u) (! (T (S u)) (tac A) (S u)) (\\ (T (S u)) (tac A) T))\n\
        (axiom fOpt () (! (x ((@ optParam (s 0)) A a0)) (y ((@ autoParam (s 0)) (P x) a0)) (P x)))\n\
        (axiom fLet () (! (x (let T Type A T)) (y (let T Type (P x) T)) (P x)))\n\
        (axiom fOptLam () (! (g ((@ optParam (s 0)) (-> A A) (\\ (x A) x))) (x A) A))\n\
        (axiom fLetLam () (! (g (let T Type (-> A A) T)) (x A) A))\n\
        (def okOpt () (P a0) (fOpt a0 pa0))\n\
        (def okLet () (P a0) (fLet a0 pa0))\n\
        (def okOptLam () A (fOptLam (\\ (x A) x) a1))\n\
        (def okLetLam () A (fLetLam (\\ (x A) x) a1))\n";
    let _ = check_script_parity(text)?;
    let script = Script::parse(text)?;
    for (label, head_name, arg1, arg2, expected_ok) in [
        ("opt-bad-dom1", "fOpt", "b0", "pa0", false),
        ("opt-bad-dom2", "fOpt", "a0", "pa1", false),
        ("opt-good", "fOpt", "a0", "pa0", true),
        ("let-bad-dom1", "fLet", "b0", "pa0", false),
        ("let-bad-dom2", "fLet", "a0", "pa1", false),
        ("let-good", "fLet", "a0", "pa0", true),
    ] {
        let (verdict, ..) = check_core_parity(&script, label, true, |core| {
            let h = core.names.lookup(head_name).ok_or(Fail::Invalid)?;
            let x = core.names.lookup(arg1).ok_or(Fail::Invalid)?;
            let y = core.names.lookup(arg2).ok_or(Fail::Invalid)?;
            let ht = core.con(h, &[])?;
            let xt = core.con(x, &[])?;
            let yt = core.con(y, &[])?;
            core.apps(ht, &[xt, yt])
        })?;
        if expected_ok {
            assert!(matches!(verdict, Verdict::Ok(_)), "{label}: {verdict:?}");
        } else {
            assert_eq!(verdict, Verdict::Err(FailTag::Mismatch), "{label}");
        }
    }
    Ok(())
}

#[test]
fn negative_controls_and_arity_guards_match_reference() -> Made<()> {
    let text = "\
        (axiom A () Type) (axiom B () Type) (axiom a0 () A) (axiom b0 () B)\n\
        (axiom P () (-> A Type)) (axiom pa0 () (P a0)) (axiom a1 () A) (axiom pa1 () (P a1))\n\
        (axiom fClosed () (-> A A A))\n\
        (axiom fDep () (! (x A) (p (P x)) A))\n\
        (axiom fPoly (u v) (! (T (S u)) (U (S v)) (x T) (y U) T))\n\
        (axiom fLam () (! (g (-> A B)) A))\n";
    let script = Script::parse(text)?;
    let (v1, ..) = check_core_parity(&script, "closed-mismatch", true, |core| {
        let f = core.con(core.names.lookup("fClosed").ok_or(Fail::Invalid)?, &[])?;
        let a0 = core.con(core.names.lookup("a0").ok_or(Fail::Invalid)?, &[])?;
        let b0 = core.con(core.names.lookup("b0").ok_or(Fail::Invalid)?, &[])?;
        core.apps(f, &[a0, b0])
    })?;
    assert_eq!(v1, Verdict::Err(FailTag::Mismatch));
    let (v2, ..) = check_core_parity(&script, "dep-app-mismatch", true, |core| {
        let f = core.con(core.names.lookup("fDep").ok_or(Fail::Invalid)?, &[])?;
        let a0 = core.con(core.names.lookup("a0").ok_or(Fail::Invalid)?, &[])?;
        let pa1 = core.con(core.names.lookup("pa1").ok_or(Fail::Invalid)?, &[])?;
        core.apps(f, &[a0, pa1])
    })?;
    assert_eq!(v2, Verdict::Err(FailTag::Mismatch));
    let (v3, ..) = check_core_parity(&script, "poly-bvar-mismatch", true, |core| {
        let one = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
        let f = core.con(
            core.names.lookup("fPoly").ok_or(Fail::Invalid)?,
            &[one, one],
        )?;
        let a = core.con(core.names.lookup("A").ok_or(Fail::Invalid)?, &[])?;
        let b = core.con(core.names.lookup("B").ok_or(Fail::Invalid)?, &[])?;
        let a0 = core.con(core.names.lookup("a0").ok_or(Fail::Invalid)?, &[])?;
        let b0 = core.con(core.names.lookup("b0").ok_or(Fail::Invalid)?, &[])?;
        core.apps(f, &[a, b, b0, a0])
    })?;
    assert_eq!(v3, Verdict::Err(FailTag::Mismatch));
    let (v4, ..) = check_core_parity(&script, "lam-mismatch", true, |core| {
        let f = core.con(core.names.lookup("fLam").ok_or(Fail::Invalid)?, &[])?;
        let a = core.con(core.names.lookup("A").ok_or(Fail::Invalid)?, &[])?;
        let bv = core.make(Node::BVar(0))?;
        let id = core.make(Node::lam(a, bv))?;
        core.app(f, id)
    })?;
    assert_eq!(v4, Verdict::Err(FailTag::Mismatch));
    let (v5, ..) = check_core_parity(&script, "bad-level-arity", true, |core| {
        let one = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
        let f = core.con(core.names.lookup("fPoly").ok_or(Fail::Invalid)?, &[one])?;
        let a = core.con(core.names.lookup("A").ok_or(Fail::Invalid)?, &[])?;
        core.app(f, a)
    })?;
    assert_eq!(v5, Verdict::Err(FailTag::Arity));
    Ok(())
}

fn check_tight_max_nodes(
    script: &Script,
    build: impl Fn(&mut Core<'_>) -> Result<TermId, Code>,
) -> Made<()> {
    for max_nodes in [1_u32, 2, 4, 8, 16, 64, LIMITS.max_nodes] {
        let fast_setup = Setup {
            switches: Switches::ALL,
            limits: crate::limits::Limits {
                max_nodes,
                ..LIMITS
            },
            ..Setup::PLAIN
        };
        let slow_setup = Setup {
            switches: without(0),
            limits: crate::limits::Limits {
                max_nodes,
                ..LIMITS
            },
            ..Setup::PLAIN
        };
        let fast_res = Session::open(script, fast_setup).and_then(|mut s| s.run(script));
        let slow_res = Session::open(script, slow_setup).and_then(|mut s| s.run(script));
        if max_nodes == 1 {
            assert!(
                matches!(fast_res, Err(crate::check::KernelError::ArenaExhausted)),
                "max_nodes=1: expected ArenaExhausted, got {fast_res:?}"
            );
            assert!(
                matches!(slow_res, Err(crate::check::KernelError::ArenaExhausted)),
                "max_nodes=1: expected ArenaExhausted on slow, got {slow_res:?}"
            );
        } else {
            let faster_under_node_limit = fast_res.is_ok()
                && matches!(slow_res, Err(crate::check::KernelError::ArenaExhausted));
            if !faster_under_node_limit {
                assert_eq!(
                    fast_res.is_ok(),
                    slow_res.is_ok(),
                    "max_nodes={max_nodes}: fast={fast_res:?} vs slow={slow_res:?}"
                );
            }
            if let Err(err) = &fast_res {
                assert!(
                    matches!(err, crate::check::KernelError::ArenaExhausted),
                    "max_nodes={max_nodes}: unexpected error {err:?}"
                );
            }
            if max_nodes == LIMITS.max_nodes {
                assert!(
                    fast_res.is_ok(),
                    "expected Ok at full max_nodes: {fast_res:?}"
                );
            }
        }
    }
    let (fast_full, ..) = run_core_check(
        script,
        Switches::ALL,
        LIMITS.max_steps,
        LIMITS.max_nodes,
        true,
        build,
    )?;
    assert!(matches!(fast_full, Verdict::Ok(_)));
    Ok(())
}

#[test]
fn tight_limits_and_cache_hygiene_never_leak() -> Made<()> {
    let text = "\
        (axiom A () Type) (axiom a0 () A) (axiom P () (-> A Type)) (axiom pa0 () (P a0))\n\
        (def DynTy () (-> A Type) (\\ (x A) (-> A (P x))))\n\
        (axiom f () (! (x A) (p (P x)) (DynTy x)))\n";
    let script = Script::parse(text)?;
    let build = |core: &mut Core<'_>| -> Result<TermId, Code> {
        let f = core.con(core.names.lookup("f").ok_or(Fail::Invalid)?, &[])?;
        let a0 = core.con(core.names.lookup("a0").ok_or(Fail::Invalid)?, &[])?;
        let pa0 = core.con(core.names.lookup("pa0").ok_or(Fail::Invalid)?, &[])?;
        core.apps(f, &[a0, pa0, a0])
    };
    for max_steps in [1_u64, 2, 3, 5, 8, 12, 16, 24, 40, LIMITS.max_steps] {
        let (fast, fast_steps, ..) = run_core_check(
            &script,
            Switches::ALL,
            max_steps,
            LIMITS.max_nodes,
            true,
            build,
        )?;
        let (slow, slow_steps, ..) = run_core_check(
            &script,
            without(0),
            max_steps,
            LIMITS.max_nodes,
            true,
            build,
        )?;
        if matches!(fast, Verdict::Ok(_)) && matches!(slow, Verdict::Ok(_)) {
            assert!(fast_steps <= slow_steps);
        }
        if matches!(slow, Verdict::Ok(_)) {
            assert_eq!(fast, slow, "max_steps={max_steps}");
        }
    }
    check_tight_max_nodes(&script, build)?;

    let mut session = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let mut cache = TelCache::new();
            assert_eq!(cache.held(), 0);
            assert_eq!(cache.size(), 0);
            let f_id = core.names.lookup("f").unwrap_or(crate::level::NameId(0));
            let dummy_ty = core.constant(f_id).map_or(TermId(0), |c| c.ty);
            for i in 0..12_000_u32 {
                let _ = cache.ensure(&core.heap.terms, crate::level::NameId(i), dummy_ty, 2);
            }
            assert!(cache.held() <= 1 << 13);
            assert!(cache.size() > 0);
            cache.clear();
            assert_eq!(cache.held(), 0);
            assert_eq!(cache.size(), 0);

            core.caches.begin_pending();
            assert_eq!(core.caches.telescopes.held(), 0);
            core.caches.end_pending();
            assert_eq!(core.caches.held().iter().sum::<usize>(), 0);
        })
        .map_err(|err| format!("{err:?}"))?;
    Ok(())
}

#[test]
fn randomized_property_differential_matrix() -> Made<()> {
    let text = "\
        (axiom A () Type) (axiom B () Type) (axiom a0 () A) (axiom a1 () A) (axiom b0 () B)\n\
        (axiom P () (-> A Type)) (axiom pa0 () (P a0)) (axiom pa1 () (P a1))\n\
        (axiom h0 () (-> A A A A))\n\
        (axiom h1 () (! (x A) (p (P x)) (-> A A)))\n\
        (axiom h2 (u) (! (T (S u)) (x T) (y T) T))\n\
        (def Dyn () (-> A Type) (\\ (x A) (-> A (P x))))\n\
        (axiom h3 () (! (x A) (Dyn x)))\n";
    let script = Script::parse(text)?;
    let mut rng = Random::new(0x5eed_c0de_cafe_babe);
    let heads = ["h0", "h1", "h2", "h3"];
    let atoms = ["a0", "a1", "b0", "pa0", "pa1", "A", "B"];
    for case in 0..160_usize {
        let pick_head = rng.below(heads.len());
        let arity = rng.below(5);
        let want = rng.below(2) == 0;
        let mut arg_idx = Vec::with_capacity(arity);
        for _ in 0..arity {
            arg_idx.push(rng.below(atoms.len()));
        }
        let head_name = heads.get(pick_head).copied().unwrap_or("h0");
        let _ = check_core_parity(&script, &format!("rand-{case}"), want, |core| {
            let hid = core.names.lookup(head_name).ok_or(Fail::Invalid)?;
            let mut acc = if head_name == "h2" {
                let one = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
                core.con(hid, &[one])?
            } else {
                core.con(hid, &[])?
            };
            for &ai in &arg_idx {
                let aname = atoms.get(ai).copied().unwrap_or("a0");
                let aid = core.names.lookup(aname).ok_or(Fail::Invalid)?;
                let at = core.con(aid, &[])?;
                acc = core.app(acc, at)?;
            }
            Ok(acc)
        })?;
    }
    Ok(())
}
