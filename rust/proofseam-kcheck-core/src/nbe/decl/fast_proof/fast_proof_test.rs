use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::super::import::{Checker, Entry};
use super::super::super::model::script::{LIMITS, Made, Random, Script, Session, Setup};
use super::super::super::state::Switches;
use super::super::super::tables::Tables;
use super::FAST_PROOF_BIT;
use crate::check::KernelError;
use crate::env::{Declaration, DeclarationHeader, ReducibilityHint};
use crate::expr::ExportNode;
use crate::level::Level;
use crate::limits::Limits;
use crate::policy::AxiomPolicy;

const FAST_OFF: Switches = Switches(Switches::ALL.0 & !(1_u32.wrapping_shl(FAST_PROOF_BIT)));
const FAMILIES: &str = include_str!("../../model/families.tape");

fn run_script(
    script: &Script,
    switches: Switches,
    limits: Limits,
) -> Made<(Result<(), String>, u64)> {
    let mut session = Session::open(
        script,
        Setup {
            switches,
            limits,
            v320: false,
            ..Setup::PLAIN
        },
    )
    .map_err(|err| format!("{err:?}"))?;
    let mut steps = 0_u64;
    for item in &script.items {
        if let Err(err) = session.admit(item) {
            return Ok((Err(format!("{err:?}")), session.checker.steps));
        }
        steps = steps.saturating_add(session.checker.steps);
    }
    Ok((Ok(()), steps))
}

fn assert_prelude_ok(base: &str) -> Made<()> {
    let script = Script::parse(base)?;
    let (on_res, _) = run_script(&script, Switches::ALL, LIMITS)?;
    let (off_res, _) = run_script(&script, FAST_OFF, LIMITS)?;
    assert!(on_res.is_ok(), "prelude fast_on failed: {on_res:?}");
    assert!(off_res.is_ok(), "prelude fast_off failed: {off_res:?}");
    Ok(())
}

fn assert_parity(label: &str, text: &str, expect_ok: bool) -> Made<(u64, u64)> {
    let script = Script::parse(text)?;
    let (on_res, on_steps) = run_script(&script, Switches::ALL, LIMITS)?;
    let (off_res, off_steps) = run_script(&script, FAST_OFF, LIMITS)?;
    let (none_res, _) = run_script(&script, Switches::NONE, LIMITS)?;
    assert_eq!(
        on_res.is_ok(),
        off_res.is_ok(),
        "{label}: fast_on={on_res:?} fast_off={off_res:?}"
    );
    assert_eq!(
        on_res.is_ok(),
        none_res.is_ok(),
        "{label}: fast_on={on_res:?} none={none_res:?}"
    );
    assert_eq!(
        on_res.is_ok(),
        expect_ok,
        "{label}: expected ok={expect_ok}, got {on_res:?}"
    );
    Ok((on_steps, off_steps))
}

fn assert_reject_on_last(label: &str, base: &str, thm: &str) -> Made<String> {
    let text = format!("{base}\n{thm}");
    let script = Script::parse(&text)?;
    let last = script.items.len().saturating_sub(1);
    let mut last_err = String::new();
    for switches in [Switches::ALL, FAST_OFF, Switches::NONE] {
        let mut session = Session::open(
            &script,
            Setup {
                switches,
                limits: LIMITS,
                v320: false,
                ..Setup::PLAIN
            },
        )
        .map_err(|err| format!("{err:?}"))?;
        for item in script.items.get(..last).unwrap_or_default() {
            session
                .admit(item)
                .map_err(|err| format!("{label} prelude {switches:?}: {err:?}"))?;
        }
        let target = script.items.get(last).ok_or("missing target")?;
        let res = session.admit(target);
        match res {
            Ok(()) => {
                return Err(format!(
                    "{label}: expected reject under {switches:?}, got Ok(())"
                ));
            }
            Err(err) => {
                if switches == Switches::ALL {
                    last_err = format!("{err:?}");
                }
            }
        }
    }
    Ok(last_err)
}

fn prelude() -> String {
    format!(
        "{FAMILIES}\n\
         (data Empty () 0 0 0 - Type ()\n\
           ((Empty.rec (u) n 1 0 ((m (-> Empty (S u)))) (! (h Empty) (m h)) ())))\n\
         (data WrapType () 1 0 0 - (-> Type Prop) ((WrapType.mk 1 (! (A Type) (x A) (WrapType A))))\n\
           ((WrapType.rec () n 1 1 ((A Type) (m (-> (WrapType A) Prop)) (f (! (x A) (m (WrapType.mk A x))))) (! (t (WrapType A)) (m t)) ((WrapType.mk 1 (\\ (x A) (f x)))))))\n\
         (axiom P () Prop)\n\
         (axiom Q () Prop)\n\
         (axiom R () Prop)\n\
         (axiom S () Prop)\n\
         (axiom p0 () P)\n\
         (axiom q0 () Q)\n\
         (axiom r0 () R)\n\
         (axiom pq () (-> P Q))\n\
         (axiom qr () (-> Q R))\n\
         (axiom rs () (-> R S))\n\
         (axiom pairP () (-> P P P))\n\
         (axiom a0 () Nat)\n\
         (axiom b0 () Nat)\n\
         (axiom c0 () Nat)\n\
         (axiom d0 () Nat)\n\
         (axiom e0 () Nat)\n\
         (axiom f_nat () (-> Nat Nat))\n\
         (axiom g_prop () (-> P Nat))\n\
         (axiom h_prop_dep () (! (h P) (-> ((@ Eq 1) Nat (g_prop h) (g_prop h)) Q)))\n\
         (axiom my_dep_prop_elim () (! (h P) ((@ Eq 1) Nat (g_prop h) (g_prop p0))))\n\
         (axiom hab () ((@ Eq 1) Nat a0 b0))\n\
         (axiom hbc () ((@ Eq 1) Nat b0 c0))\n\
         (axiom hcd () ((@ Eq 1) Nat c0 d0))\n\
         (axiom hde () ((@ Eq 1) Nat d0 e0))\n\
         (axiom rel_eq () (-> Nat Nat Prop))\n\
         (axiom rel_eq_refl () (! (a Nat) (rel_eq a a)))\n\
         (thm eq_symm (u) (! (A (S u)) (a A) (b A) (-> ((@ Eq u) A a b) ((@ Eq u) A b a)))\n\
           (\\ (A (S u)) (a A) (b A) (h ((@ Eq u) A a b))\n\
             ((@ Eq.rec 0 u) A a (\\ (x A) (_ ((@ Eq u) A a x)) ((@ Eq u) A x a))\n\
               ((@ Eq.refl u) A a) b h)))\n\
         (thm eq_trans (u) (! (A (S u)) (a A) (b A) (c A) (-> ((@ Eq u) A a b) ((@ Eq u) A b c) ((@ Eq u) A a c)))\n\
           (\\ (A (S u)) (a A) (b A) (c A) (h1 ((@ Eq u) A a b)) (h2 ((@ Eq u) A b c))\n\
             ((@ Eq.rec 0 u) A b (\\ (x A) (_ ((@ Eq u) A b x)) ((@ Eq u) A a x)) h1 c h2)))\n\
         (thm congr_arg (u v) (! (A (S u)) (B (S v)) (f (-> A B)) (a A) (b A) (-> ((@ Eq u) A a b) ((@ Eq v) B (f a) (f b))))\n\
           (\\ (A (S u)) (B (S v)) (f (-> A B)) (a A) (b A) (h ((@ Eq u) A a b))\n\
             ((@ Eq.rec 0 u) A a (\\ (x A) (_ ((@ Eq u) A a x)) ((@ Eq v) B (f a) (f x)))\n\
               ((@ Eq.refl v) B (f a)) b h)))\n\
         (def false_elim (u) (! (C (S u)) (-> False C))\n\
           (\\ (C (S u)) (h False) ((@ False.rec u) (\\ (_ False) C) h)))\n\
         (def empty_elim (u) (! (C (S u)) (-> Empty C))\n\
           (\\ (C (S u)) (h Empty) ((@ Empty.rec u) (\\ (_ Empty) C) h)))\n"
    )
}

#[test]
fn valid_proof_chains_lets_lams_and_dependent_props_match_reference() -> Made<()> {
    let base = prelude();
    assert_prelude_ok(&base)?;
    let cases = [
        (
            "nondep_let_chain",
            "(thm t1 () ((@ Eq 1) Nat a0 e0)\n\
               (let h1 ((@ Eq 1) Nat a0 c0) ((@ eq_trans 1) Nat a0 b0 c0 hab hbc)\n\
               (let h2 ((@ Eq 1) Nat c0 e0) ((@ eq_trans 1) Nat c0 d0 e0 hcd hde)\n\
               ((@ eq_trans 1) Nat a0 c0 e0 h1 h2))))\n",
        ),
        (
            "deep_have_prop_chain",
            "(thm t2 () S\n\
               (let h1 Q (pq p0)\n\
               (let h2 R (qr h1)\n\
               (let h3 S (rs h2)\n\
               (let _ ((@ Eq 1) Nat a0 c0) ((@ eq_trans 1) Nat a0 b0 c0 hab hbc)\n\
               (let _ Q (pq p0)\n\
               h3))))))\n",
        ),
        (
            "nested_lam_proofs",
            "(thm t3 () (-> P Q R S)\n\
               (\\ (hp P) (hq Q) (hr R)\n\
                 (let h1 Q (pq hp)\n\
                 (let h2 R (qr h1)\n\
                 (let _ Q hq\n\
                 (let _ R hr\n\
                 (rs h2)))))))\n",
        ),
        (
            "congr_arg_chain",
            "(thm t4 () ((@ Eq 1) Nat (f_nat a0) (f_nat e0))\n\
               (let h1 ((@ Eq 1) Nat a0 c0) ((@ eq_trans 1) Nat a0 b0 c0 hab hbc)\n\
               (let h2 ((@ Eq 1) Nat a0 d0) ((@ eq_trans 1) Nat a0 c0 d0 h1 hcd)\n\
               (let h3 ((@ Eq 1) Nat a0 e0) ((@ eq_trans 1) Nat a0 d0 e0 h2 hde)\n\
               ((@ congr_arg 1 1) Nat Nat f_nat a0 e0 h3)))))\n",
        ),
        (
            "both_proj_prop",
            "(thm t5 () (-> (Both P Q) (Both Q P))\n\
               (\\ (h (Both P Q))\n\
                 (let hp P (. Both 0 h)\n\
                 (let hq Q (. Both 1 h)\n\
                 (Both.mk Q P hq hp)))))\n",
        ),
        (
            "dependent_let_proof_in_eq",
            "(thm t6 () Q\n\
               (let h P p0\n\
               (h_prop_dep h ((@ Eq.refl 1) Nat (g_prop h)))))\n",
        ),
        (
            "dependent_let_proof_irrel_eq",
            "(thm t7 () ((@ Eq 1) Nat (g_prop p0) (g_prop p0))\n\
               (let h P p0\n\
               (my_dep_prop_elim h)))\n",
        ),
        (
            "unused_let_proof_and_data",
            "(thm t8 () Triv\n\
               (let _ Nat a0\n\
               (let _ P p0\n\
               (let _ ((@ Eq 1) Nat a0 e0) ((@ eq_trans 1) Nat a0 b0 e0 hab ((@ eq_trans 1) Nat b0 c0 e0 hbc ((@ eq_trans 1) Nat c0 d0 e0 hcd hde)))\n\
               Triv.mk))))\n",
        ),
        (
            "prop_struct_eta_via_fallback",
            "(thm t9 () ((@ Eq 0) (Both P Q) (Both.mk P Q p0 q0) (Both.mk P Q p0 q0))\n\
               ((@ Eq.refl 0) (Both P Q) (Both.mk P Q p0 q0)))\n",
        ),
    ];
    for (label, thm) in cases {
        let text = format!("{base}\n{thm}");
        assert_parity(label, &text, true)?;
    }
    Ok(())
}

fn valid_extra_cases() -> [(&'static str, &'static str); 4] {
    [
        (
            "subsingleton_false_elim",
            "(thm t10 () (-> False ((@ Eq 1) Nat a0 b0))\n\
               (\\ (h False) ((@ false_elim 0) ((@ Eq 1) Nat a0 b0) h)))\n",
        ),
        (
            "either_rec_prop_elim",
            "(thm t11 () (-> (Either P Q) R)\n\
               (\\ (h (Either P Q))\n\
                 (Either.rec P Q (\\ (_ (Either P Q)) R)\n\
                   (\\ (hp P) (qr (pq hp)))\n\
                   (\\ (hq Q) (qr hq))\n\
                   h)))\n",
        ),
        (
            "quot_ind_prop_elim",
            "(thm t12 () (! (q ((@ Quot 1) Nat rel_eq)) Triv)\n\
               (\\ (q ((@ Quot 1) Nat rel_eq))\n\
                 ((@ Quot.ind 1) Nat rel_eq (\\ (_ ((@ Quot 1) Nat rel_eq)) Triv)\n\
                   (\\ (_ Nat) Triv.mk)\n\
                   q)))\n",
        ),
        (
            "quot_lift_inside_eq",
            "(thm t13 () ((@ Eq 1) Nat ((@ Quot.lift 1 1) Nat rel_eq Nat (\\ (_ Nat) Nat.zero) (\\ (a Nat) (b Nat) (e (rel_eq a b)) ((@ Eq.refl 1) Nat Nat.zero)) ((@ Quot.mk 1) Nat rel_eq a0)) Nat.zero)\n\
               ((@ Eq.refl 1) Nat Nat.zero))\n",
        ),
    ]
}

#[test]
fn valid_extra_proof_eliminators_match_reference() -> Made<()> {
    let base = prelude();
    assert_prelude_ok(&base)?;
    for (label, thm) in valid_extra_cases() {
        let text = format!("{base}\n{thm}");
        assert_parity(label, &text, true)?;
    }
    Ok(())
}

#[test]
fn adversarial_invalid_theorems_never_false_accept() -> Made<()> {
    let base = prelude();
    assert_prelude_ok(&base)?;
    let cases = [
        ("ill_typed_prop_arg_nondep", "(thm bad1 () Q (pq q0))\n"),
        (
            "ill_typed_prop_arg_in_eq_trans",
            "(thm bad2 () ((@ Eq 1) Nat a0 c0) ((@ eq_trans 1) Nat a0 b0 c0 hab hcd))\n",
        ),
        (
            "opaque_unread_let_arg",
            "(thm bad3 () Triv (let _ P q0 Triv.mk))\n",
        ),
        (
            "opaque_unread_lam_arg",
            "(thm bad4 () Triv ((\\ (_ P) Triv.mk) q0))\n",
        ),
        (
            "opaque_unread_let_deep",
            "(thm bad5 () S (let h1 Q (pq p0) (let _ P q0 (rs (qr h1)))))\n",
        ),
        (
            "opaque_unread_nested_app",
            "(thm bad6 () Triv (let _ ((@ Eq 1) Nat a0 c0) ((@ eq_trans 1) Nat a0 b0 c0 hab hde) Triv.mk))\n",
        ),
        (
            "poly_sort_non_prop_masquerade",
            "(thm bad7 (u) (! (A (S u)) (x A) Triv) (\\ (A (S u)) (x A) (let h A q0 Triv.mk)))\n",
        ),
        (
            "poly_sort_let_bad_value",
            "(thm bad8 (u) (! (A (S u)) Triv) (\\ (A (S u)) (let _ A q0 Triv.mk)))\n",
        ),
        ("wrong_prop_returned", "(thm bad9 () Q p0)\n"),
        (
            "bad_eq_rec_major",
            "(thm bad10 () ((@ Eq 1) Nat a0 c0)\n\
               ((@ Eq.rec 0 1) Nat b0 (\\ (x Nat) (_ ((@ Eq 1) Nat b0 x)) ((@ Eq 1) Nat a0 x)) hab c0 hcd))\n",
        ),
        (
            "bad_prop_struct_proj_into_type",
            "(thm bad11 () Triv\n\
               (let h (WrapType Nat) (WrapType.mk Nat a0) (let _ Nat (. WrapType 0 h) Triv.mk)))\n",
        ),
        (
            "bad_prop_struct_proj_wrong_index",
            "(thm bad12 () Q (let h (Both P Q) (Both.mk P Q p0 q0) (. Both 0 h)))\n",
        ),
        (
            "bad_false_elim_arg",
            "(thm bad13 () Q ((@ false_elim 0) Q p0))\n",
        ),
        (
            "bad_empty_elim_arg",
            "(thm bad14 () Q ((@ empty_elim 0) Q a0))\n",
        ),
        (
            "bad_either_rec_branch",
            "(thm bad15 () (-> (Either P Q) R)\n\
               (\\ (h (Either P Q))\n\
                 (Either.rec P Q (\\ (_ (Either P Q)) R)\n\
                   (\\ (hp P) hp)\n\
                   (\\ (hq Q) (qr hq))\n\
                   h)))\n",
        ),
        (
            "bad_quot_lift_proof",
            "(thm bad16 () ((@ Eq 1) Nat a0 a0)\n\
               (let _ Nat ((@ Quot.lift 1 1) Nat rel_eq Nat f_nat (\\ (a Nat) (b Nat) (e (rel_eq a b)) p0) ((@ Quot.mk 1) Nat rel_eq a0))\n\
               ((@ Eq.refl 1) Nat a0)))\n",
        ),
        (
            "bad_let_val_wrong_type_under_prop_binder",
            "(thm bad17 () (-> P Q) (\\ (hp P) (let h1 Q (qr hp) h1)))\n",
        ),
        (
            "bad_ill_typed_inner_lam_domain",
            "(thm bad18 () (-> P Q) (\\ (hp Q) (pq hp)))\n",
        ),
        (
            "bad_unused_type_let",
            "(thm bad19 () Triv (let _ Nat p0 Triv.mk))\n",
        ),
        (
            "bad_eq_refl_mismatch",
            "(thm bad20 () ((@ Eq 1) Nat a0 b0) ((@ Eq.refl 1) Nat a0))\n",
        ),
    ];
    for (label, thm) in cases {
        let err = assert_reject_on_last(label, &base, thm)?;
        if label == "bad_prop_struct_proj_into_type" {
            assert!(
                !err.contains("TheoremNotProp"),
                "{label}: expected projection check error, got {err}"
            );
        }
    }
    Ok(())
}

#[test]
fn shared_proof_dag_dramatically_reduces_steps_and_matches_reference() -> Made<()> {
    let mut text = String::from(
        "(axiom P () Prop)\n\
         (axiom p0 () P)\n\
         (axiom pairP () (-> P P P))\n\
         (thm dag_thm () P ",
    );
    for i in 0..24_usize {
        if i == 0 {
            text.push_str("(let h0 P (pairP p0 p0) ");
        } else {
            let prev = i.saturating_sub(1);
            let _ = write!(text, "(let h{i} P (pairP h{prev} h{prev}) ");
        }
    }
    text.push_str("h23");
    for _ in 0..24_usize {
        text.push(')');
    }
    text.push_str(")\n");

    let (on_steps, off_steps) = assert_parity("shared_proof_dag", &text, true)?;
    assert!(
        on_steps < off_steps,
        "expected fast_proof to spend fewer steps: on={on_steps} off={off_steps}"
    );
    Ok(())
}

fn check_fallback_budget(label: &str, script: &Script) -> Made<()> {
    let last = script.items.len().saturating_sub(1);
    let measure_last = |switches: Switches| -> Made<(u64, u64)> {
        let mut session = Session::open(
            script,
            Setup {
                switches,
                limits: LIMITS,
                v320: false,
                ..Setup::PLAIN
            },
        )
        .map_err(|err| format!("{err:?}"))?;
        let mut max_seen = 0_u64;
        for item in script.items.get(..last).unwrap_or_default() {
            session.admit(item).map_err(|err| format!("{err:?}"))?;
            max_seen = max_seen.max(session.checker.steps);
        }
        let target = script.items.get(last).ok_or("target")?;
        session.admit(target).map_err(|err| format!("{err:?}"))?;
        Ok((session.checker.steps, max_seen.max(session.checker.steps)))
    };
    let (off_last, off_max) = measure_last(FAST_OFF)?;
    let (on_last, _) = measure_last(Switches::ALL)?;
    assert!(
        on_last <= off_last,
        "{label}: fast+fallback steps {on_last} exceeded reference {off_last}"
    );
    let tight_steps = find_min_steps(script, off_max)?;
    let limits = Limits {
        max_steps: tight_steps,
        ..LIMITS
    };
    let (on_res, _) = run_script(script, Switches::ALL, limits)?;
    let (off_res, _) = run_script(script, FAST_OFF, limits)?;
    assert!(
        off_res.is_ok(),
        "{label}: reference should pass at tight max_steps={tight_steps}: {off_res:?}"
    );
    assert!(
        on_res.is_ok(),
        "{label}: fast_proof+fallback failed at tight max_steps={tight_steps}: {on_res:?}"
    );
    for (kind, extra) in [
        (
            "depth",
            Limits {
                max_depth: 64,
                ..LIMITS
            },
        ),
        (
            "node",
            Limits {
                max_nodes: 2048,
                ..LIMITS
            },
        ),
    ] {
        let (on_lim, _) = run_script(script, Switches::ALL, extra)?;
        let (off_lim, _) = run_script(script, FAST_OFF, extra)?;
        assert_eq!(on_lim.is_ok(), off_lim.is_ok(), "{label}: {kind} parity");
    }
    Ok(())
}

fn find_min_steps(script: &Script, start: u64) -> Made<u64> {
    let mut lo = start;
    let mut hi = start.saturating_mul(64).max(4096);
    while run_script(
        script,
        FAST_OFF,
        Limits {
            max_steps: hi,
            ..LIMITS
        },
    )?
    .0
    .is_err()
    {
        hi = hi.saturating_mul(2);
    }
    while lo < hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo).wrapping_shr(1));
        if run_script(
            script,
            FAST_OFF,
            Limits {
                max_steps: mid,
                ..LIMITS
            },
        )?
        .0
        .is_ok()
        {
            hi = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    Ok(lo)
}

#[test]
fn fallback_preserves_tight_step_node_and_depth_budgets() -> Made<()> {
    let base = prelude();
    assert_prelude_ok(&base)?;
    let fallback_thms = [
        (
            "fallback_dep_prop_in_type",
            "(thm fb1 () Q (let h P p0 (h_prop_dep h ((@ Eq.refl 1) Nat (g_prop h)))))\n",
        ),
        (
            "fallback_prop_struct_eta",
            "(thm fb2 () ((@ Eq 0) (Both P Q) (Both.mk P Q p0 q0) (Both.mk P Q p0 q0))\n\
               ((@ Eq.refl 0) (Both P Q) (Both.mk P Q p0 q0)))\n",
        ),
        (
            "fallback_let_proj_on_prop_pair",
            "(thm fb3 () P (let h (Both P Q) (Both.mk P Q p0 q0) (. Both 0 h)))\n",
        ),
        (
            "fallback_after_long_proof_chain",
            "(thm fb4 () Q\n\
               (let c0_p ((@ Eq 1) Nat a0 c0) ((@ eq_trans 1) Nat a0 b0 c0 hab hbc)\n\
               (let c1_p ((@ Eq 1) Nat a0 d0) ((@ eq_trans 1) Nat a0 c0 d0 c0_p hcd)\n\
               (let c2_p ((@ Eq 1) Nat a0 e0) ((@ eq_trans 1) Nat a0 d0 e0 c1_p hde)\n\
               (let c3_p ((@ Eq 1) Nat a0 c0) ((@ eq_trans 1) Nat a0 b0 c0 hab hbc)\n\
               (let c4_p ((@ Eq 1) Nat a0 d0) ((@ eq_trans 1) Nat a0 c0 d0 c3_p hcd)\n\
               (let c5_p ((@ Eq 1) Nat a0 e0) ((@ eq_trans 1) Nat a0 d0 e0 c4_p hde)\n\
               (let c6_p ((@ Eq 1) Nat a0 c0) ((@ eq_trans 1) Nat a0 b0 c0 hab hbc)\n\
               (let c7_p ((@ Eq 1) Nat a0 d0) ((@ eq_trans 1) Nat a0 c0 d0 c6_p hcd)\n\
               (let c8_p ((@ Eq 1) Nat a0 e0) ((@ eq_trans 1) Nat a0 d0 e0 c7_p hde)\n\
               (let h P p0\n\
               (h_prop_dep h ((@ Eq.refl 1) Nat (g_prop h))))))))))))))\n",
        ),
    ];
    for (label, thm) in fallback_thms {
        let text = format!("{base}\n{thm}");
        let script = Script::parse(&text)?;
        check_fallback_budget(label, &script)?;
    }
    Ok(())
}

#[test]
fn random_theorem_bodies_match_reference_kernel() -> Made<()> {
    let base = prelude();
    assert_prelude_ok(&base)?;
    let atoms_p = ["p0", "q0", "r0", "a0", "b0"];
    let mut rng = Random::new(0xfa57_900f_4000_0302);
    for case in 0..80_usize {
        let mut body = String::new();
        let depth = 1 + rng.below(5);
        for d in 0..depth {
            let ty = match rng.below(4) {
                0 => "P",
                1 => "Q",
                2 => "R",
                _ => "Nat",
            };
            let val = match rng.below(8) {
                0 => String::from("p0"),
                1 => String::from("q0"),
                2 => String::from("r0"),
                3 => String::from("a0"),
                4 => format!("(pq {})", rng.pick(&atoms_p)?),
                5 => format!("(qr {})", rng.pick(&atoms_p)?),
                6 => format!("(rs {})", rng.pick(&atoms_p)?),
                _ => {
                    if d > 0 {
                        format!("h{}", rng.below(d))
                    } else {
                        String::from("p0")
                    }
                }
            };
            let _ = write!(body, "(let h{d} {ty} {val} ");
        }
        let goal = match rng.below(3) {
            0 => "P",
            1 => "Q",
            _ => "S",
        };
        let tail = match rng.below(5) {
            0 => String::from("p0"),
            1 => String::from("q0"),
            2 => String::from("(rs (qr (pq p0)))"),
            3 => format!("h{}", rng.below(depth)),
            _ => format!("(pq h{})", rng.below(depth)),
        };
        body.push_str(&tail);
        for _ in 0..depth {
            body.push(')');
        }
        let text = format!("{base}\n(thm rand_{case} () {goal} {body})\n");
        let script = Script::parse(&text)?;
        let (on_res, _) = run_script(&script, Switches::ALL, LIMITS)?;
        let (off_res, _) = run_script(&script, FAST_OFF, LIMITS)?;
        assert_eq!(
            on_res.is_ok(),
            off_res.is_ok(),
            "rand_{case}: on={on_res:?} off={off_res:?} text={body}"
        );
    }
    Ok(())
}

#[test]
fn wide_diamond_dag_avoids_exponential_blowup() -> Made<()> {
    let mut text = String::from(
        "(axiom P () Prop)\n\
         (axiom p0 () P)\n\
         (axiom pairP () (-> P P P))\n",
    );
    text.push_str("(thm diamond () P ");
    for i in 0..32_usize {
        if i == 0 {
            text.push_str("(let h0 P (pairP p0 p0) ");
        } else {
            let prev = i.saturating_sub(1);
            let _ = write!(text, "(let h{i} P (pairP h{prev} h{prev}) ");
        }
    }
    text.push_str("h31");
    for _ in 0..32_usize {
        text.push(')');
    }
    text.push_str(")\n");
    let (on_steps, off_steps) = assert_parity("wide_diamond_dag", &text, true)?;
    assert!(
        on_steps < off_steps,
        "expected wide diamond to reduce steps: on={on_steps} off={off_steps}"
    );
    Ok(())
}

#[test]
fn astra_r1_step_budget_fallback_and_lam_let_repros() -> Made<()> {
    let repro1 = Script::parse(
        "(axiom F () (-> (-> Prop Prop Prop Prop) Prop))\n\
         (axiom g () (! (x (-> Prop Prop Prop Prop)) (F x)))\n\
         (thm t () (F (\\ (x Prop) (y Prop) (p Prop) p)) (g (\\ (x Prop) (y Prop) (p Prop) p)))\n",
    )?;
    let lim1 = Limits {
        max_steps: find_min_steps(&repro1, 1)?,
        ..LIMITS
    };
    let (on1, _) = run_script(&repro1, Switches::ALL, lim1)?;
    let (off1, _) = run_script(&repro1, FAST_OFF, lim1)?;
    assert!(off1.is_ok(), "repro1 base failed at {lim1:?}: {off1:?}");
    assert!(on1.is_ok(), "repro1 head failed at {lim1:?}: {on1:?}");

    let repro2 = Script::parse(
        "(axiom P () Prop)\n\
         (axiom Q () Prop)\n\
         (axiom p0 () P)\n\
         (thm warm () P p0)\n\
         (thm t () (-> P P) (\\ (p P) (let h P p h)))\n",
    )?;
    let lim2 = Limits {
        max_steps: find_min_steps(&repro2, 1)?,
        ..LIMITS
    };
    let (on2, _) = run_script(&repro2, Switches::ALL, lim2)?;
    let (off2, _) = run_script(&repro2, FAST_OFF, lim2)?;
    assert!(off2.is_ok(), "repro2 base failed at {lim2:?}: {off2:?}");
    assert!(on2.is_ok(), "repro2 head failed at {lim2:?}: {on2:?}");

    let mut repro2_direct = Session::open(
        &repro2,
        Setup {
            switches: Switches::ALL,
            limits: LIMITS,
            v320: false,
            ..Setup::PLAIN
        },
    )
    .map_err(|err| format!("{err:?}"))?;
    for item in &repro2.items {
        repro2_direct
            .admit(item)
            .map_err(|err| format!("{err:?}"))?;
    }
    let repro2_steps_on = repro2_direct.checker.steps;
    let mut repro2_off = Session::open(
        &repro2,
        Setup {
            switches: FAST_OFF,
            limits: LIMITS,
            v320: false,
            ..Setup::PLAIN
        },
    )
    .map_err(|err| format!("{err:?}"))?;
    for item in &repro2.items {
        repro2_off.admit(item).map_err(|err| format!("{err:?}"))?;
    }
    assert!(
        repro2_steps_on <= repro2_off.checker.steps,
        "repro2 fell back? on={repro2_steps_on} off={}",
        repro2_off.checker.steps
    );
    Ok(())
}

fn run_cross_decl_batch(switches: Switches, max_steps: u64) -> Made<Result<(), KernelError>> {
    let limits = Limits {
        max_steps,
        ..LIMITS
    };
    let mut t_tables = Tables::new(limits, LIMITS.max_nodes);
    let z = t_tables.push_level(Level::Zero).ok_or("z")?;
    let pr = t_tables.push_export(ExportNode::Sort(z)).ok_or("pr")?;
    let pp = t_tables
        .push_export(ExportNode::Forall(pr, pr))
        .ok_or("pp")?;
    let pn = t_tables.intern_name("P").ok_or("pn")?;
    let fn_ = t_tables.intern_name("f").ok_or("fn")?;
    let kn = t_tables.intern_name("k").ok_or("kn")?;
    let tn = t_tables.intern_name("t").ok_or("tn")?;
    let un = t_tables.intern_name("u").ok_or("un")?;
    let el = t_tables.intern_levels(&[]).ok_or("el")?;
    let pt = t_tables
        .push_export(ExportNode::Const(pn, el))
        .ok_or("pt")?;
    let ft = t_tables
        .push_export(ExportNode::Forall(pp, pt))
        .ok_or("ft")?;
    let kt = t_tables
        .push_export(ExportNode::Forall(pt, pt))
        .ok_or("kt")?;
    let fc = t_tables
        .push_export(ExportNode::Const(fn_, el))
        .ok_or("fc")?;
    let kc = t_tables
        .push_export(ExportNode::Const(kn, el))
        .ok_or("kc")?;
    let bv = t_tables.push_export(ExportNode::BVar(0)).ok_or("bv")?;
    let il = t_tables.push_export(ExportNode::Lam(pr, bv)).ok_or("il")?;
    let sf = t_tables.push_export(ExportNode::App(fc, il)).ok_or("sf")?;
    let mut kv = sf;
    for _ in 0..8_usize {
        kv = t_tables.push_export(ExportNode::App(kc, kv)).ok_or("kv")?;
    }
    let mut checker = Checker::new(
        &mut t_tables,
        AxiomPolicy::custom([String::from("P"), String::from("f"), String::from("k")]),
        limits,
        switches,
        false,
    )
    .map_err(|err| format!("{err:?}"))?;
    let axioms = [
        ("P", t_tables.resolve_export(pr).ok_or("pr_e")?),
        ("f", t_tables.resolve_export(ft).ok_or("ft_e")?),
        ("k", t_tables.resolve_export(kt).ok_or("kt_e")?),
    ]
    .map(|(name, ty)| Declaration::Axiom {
        header: DeclarationHeader {
            name: String::from(name),
            level_params: Vec::new(),
            ty,
        },
        is_unsafe: false,
    });
    if let Err(err) = checker.admit(&mut t_tables, &axioms) {
        return Ok(Err(err));
    }
    for (name, value, hints) in [(tn, sf, None), (un, kv, Some(ReducibilityHint::Regular(0)))] {
        checker
            .enlist_entry(
                &mut t_tables,
                &Entry {
                    name,
                    params: &[],
                    ty: pt,
                    value,
                    hints,
                },
            )
            .map_err(|err| format!("{err:?}"))?;
    }
    let mut worker = checker
        .worker(&t_tables)
        .map_err(|err| format!("{err:?}"))?;
    Ok(worker
        .verify(0..checker.len())
        .map(|_| ())
        .map_err(|(_, e)| e))
}

#[test]
fn astra_r1_cross_decl_recalled_memo_is_preserved() -> Made<()> {
    let mut lo = 1_u64;
    let mut hi = 64_u64;
    while lo < hi {
        let mid = lo.saturating_add(hi.saturating_sub(lo).wrapping_shr(1));
        if run_cross_decl_batch(FAST_OFF, mid)?.is_ok() {
            hi = mid;
        } else {
            lo = mid.saturating_add(1);
        }
    }
    let off_res = run_cross_decl_batch(FAST_OFF, lo)?;
    let on_res = run_cross_decl_batch(Switches::ALL, lo)?;
    assert!(
        off_res.is_ok(),
        "base failed at min max_steps={lo}: {off_res:?}"
    );
    assert!(
        on_res.is_ok(),
        "head failed at base min max_steps={lo}: {on_res:?}"
    );
    Ok(())
}

#[test]
fn astra_r1_nested_let_value_respects_depth_limit_without_stack_overflow() -> Made<()> {
    let shallow = Script::parse(
        "(axiom P () Prop)\n\
         (axiom p () P)\n\
         (thm t () P (let _ P (let _ P (let _ P p p) p) p))\n",
    )?;
    let depth2 = Limits {
        max_depth: 2,
        ..LIMITS
    };
    let (on_d2, _) = run_script(&shallow, Switches::ALL, depth2)?;
    let (off_d2, _) = run_script(&shallow, FAST_OFF, depth2)?;
    assert!(
        off_d2.is_err() && off_d2.as_ref().is_err_and(|e| e.contains("DepthLimit")),
        "base should hit depth limit: {off_d2:?}"
    );
    assert!(
        on_d2.is_err() && on_d2.as_ref().is_err_and(|e| e.contains("DepthLimit")),
        "head should hit depth limit: {on_d2:?}"
    );

    let mut tables = Tables::new(LIMITS, LIMITS.max_nodes);
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let prop = tables.push_export(ExportNode::Sort(zero)).ok_or("prop")?;
    let p_name = tables.intern_name("P").ok_or("P")?;
    let witness_name = tables.intern_name("p").ok_or("p")?;
    let thm_name = tables.intern_name("deep_let").ok_or("deep_let")?;
    let empty_lvls = tables.intern_levels(&[]).ok_or("lvls")?;
    let p_ty = tables
        .push_export(ExportNode::Const(p_name, empty_lvls))
        .ok_or("p_ty")?;
    let witness_val = tables
        .push_export(ExportNode::Const(witness_name, empty_lvls))
        .ok_or("witness_val")?;
    let mut cur = witness_val;
    for _ in 0..16_384_usize {
        cur = tables
            .push_export(ExportNode::Let(p_ty, cur, witness_val))
            .ok_or("let")?;
    }
    let mut checker = Checker::new(
        &mut tables,
        AxiomPolicy::custom([String::from("P"), String::from("p")]),
        LIMITS,
        Switches::ALL,
        false,
    )
    .map_err(|err| format!("{err:?}"))?;
    let prop_expr = tables.resolve_export(prop).ok_or("prop_expr")?;
    let p_expr = tables.resolve_export(p_ty).ok_or("p_expr")?;
    let p_decl = Declaration::Axiom {
        header: DeclarationHeader {
            name: String::from("P"),
            level_params: Vec::new(),
            ty: prop_expr,
        },
        is_unsafe: false,
    };
    let witness_decl = Declaration::Axiom {
        header: DeclarationHeader {
            name: String::from("p"),
            level_params: Vec::new(),
            ty: p_expr,
        },
        is_unsafe: false,
    };
    checker
        .admit(&mut tables, &[p_decl, witness_decl])
        .map_err(|err| format!("{err:?}"))?;
    let res = checker.admit_entry(
        &mut tables,
        &Entry {
            name: thm_name,
            params: &[],
            ty: p_ty,
            value: cur,
            hints: None,
        },
    );
    assert_eq!(res, Err(KernelError::DepthLimitExceeded));
    Ok(())
}

fn check_shared_type_let(switches: Switches, with_erased_binder: bool) -> Made<()> {
    let mut tables = Tables::new(LIMITS, LIMITS.max_nodes);
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let one = tables.push_level(Level::Succ(zero)).ok_or("one")?;
    let prop = tables.push_export(ExportNode::Sort(zero)).ok_or("prop")?;
    let ty0 = tables.push_export(ExportNode::Sort(one)).ok_or("ty0")?;
    let el = tables.intern_levels(&[]).ok_or("el")?;
    let pair_ty = tables
        .push_export(ExportNode::Forall(ty0, ty0))
        .ok_or("pt1")?;
    let pair_ty = tables
        .push_export(ExportNode::Forall(ty0, pair_ty))
        .ok_or("pt2")?;
    let pn = tables.intern_name("P").ok_or("P")?;
    let pairn = tables.intern_name("Pair").ok_or("Pair")?;
    let unitn = tables.intern_name("Unit").ok_or("Unit")?;
    let tn = tables.intern_name("shared_let_thm").ok_or("t")?;
    let pt = tables.push_export(ExportNode::Const(pn, el)).ok_or("pt")?;
    let unit = tables
        .push_export(ExportNode::Const(unitn, el))
        .ok_or("unit")?;
    let pair = tables
        .push_export(ExportNode::Const(pairn, el))
        .ok_or("pair")?;
    let mut cur = unit;
    for _ in 0..32_usize {
        let app1 = tables.push_export(ExportNode::App(pair, cur)).ok_or("a1")?;
        let both = tables.push_export(ExportNode::App(app1, cur)).ok_or("a2")?;
        cur = tables
            .push_export(ExportNode::Let(ty0, both, both))
            .ok_or("l")?;
    }
    let bv0 = tables.push_export(ExportNode::BVar(0)).ok_or("bv0")?;
    let body = tables
        .push_export(ExportNode::Let(ty0, cur, bv0))
        .ok_or("body")?;
    let (thm_ty, thm_val) = if with_erased_binder {
        let inner_ty = tables.push_export(ExportNode::Forall(pt, pt)).ok_or("it")?;
        let bv1 = tables.push_export(ExportNode::BVar(1)).ok_or("bv1")?;
        let p_in_let = tables
            .push_export(ExportNode::Let(ty0, cur, bv1))
            .ok_or("pil")?;
        (
            inner_ty,
            tables
                .push_export(ExportNode::Lam(pt, p_in_let))
                .ok_or("lam")?,
        )
    } else {
        (
            pt,
            tables
                .push_export(ExportNode::Let(ty0, body, pt))
                .ok_or("wrap")?,
        )
    };
    let mut checker = Checker::new(
        &mut tables,
        AxiomPolicy::custom([
            String::from("P"),
            String::from("Unit"),
            String::from("Pair"),
        ]),
        LIMITS,
        switches,
        false,
    )
    .map_err(|err| format!("{err:?}"))?;
    let axioms = [
        ("P", tables.resolve_export(prop).ok_or("pe")?),
        ("Unit", tables.resolve_export(ty0).ok_or("ue")?),
        ("Pair", tables.resolve_export(pair_ty).ok_or("pae")?),
    ]
    .map(|(name, ty)| Declaration::Axiom {
        header: DeclarationHeader {
            name: String::from(name),
            level_params: Vec::new(),
            ty,
        },
        is_unsafe: false,
    });
    checker
        .admit(&mut tables, &axioms)
        .map_err(|err| format!("{err:?}"))?;
    let res = checker.admit_entry(
        &mut tables,
        &Entry {
            name: tn,
            params: &[],
            ty: thm_ty,
            value: thm_val,
            hints: None,
        },
    );
    if with_erased_binder {
        assert_eq!(res, Ok(()));
    } else {
        assert!(res.is_err());
    }
    Ok(())
}

#[test]
fn shared_type_let_dag_stays_linear() -> Made<()> {
    check_shared_type_let(Switches::ALL, true)?;
    check_shared_type_let(FAST_OFF, true)?;
    check_shared_type_let(Switches::ALL, false)?;
    check_shared_type_let(FAST_OFF, false)?;
    Ok(())
}

#[test]
fn far_telescope_and_nested_lam_let_stay_on_fast_path() -> Made<()> {
    let mut text = String::from("(axiom P () Prop)\n(axiom Q () Prop)\n(axiom p0 () P)\n");
    let mut ty = String::from("P");
    let mut val = String::from("p0");
    for i in (0..40_usize).rev() {
        if i == 0 {
            ty = format!("(! (x0 P) {ty})");
            val = format!("(\\ (x0 P) {val})");
        } else if i % 4 == 0 {
            ty = format!("(! (u{i} Q) {ty})");
            val = format!("(\\ (u{i} Q) {val})");
        } else {
            ty = format!("(! (x{i} P) {ty})");
            val = format!("(\\ (x{i} P) {val})");
        }
    }
    text.push_str("(thm far_tel () ");
    text.push_str(&ty);
    text.push(' ');
    text.push_str(&val);
    text.push_str(")\n");
    let script = Script::parse(&text)?;
    let (on_res, _) = run_script(&script, Switches::ALL, LIMITS)?;
    let (off_res, _) = run_script(&script, FAST_OFF, LIMITS)?;
    assert!(on_res.is_ok(), "far telescope fast failed: {on_res:?}");
    assert!(off_res.is_ok(), "far telescope ref failed: {off_res:?}");

    let nested = Script::parse(
        "(axiom P () Prop)\n\
         (axiom Q () Prop)\n\
         (thm lam_let () (-> P Q P) (\\ (p P) (let h1 P p (\\ (u Q) (let h2 P h1 h2)))))\n",
    )?;
    let (on_n, _) = run_script(&nested, Switches::ALL, LIMITS)?;
    let (off_n, _) = run_script(&nested, FAST_OFF, LIMITS)?;
    assert!(on_n.is_ok(), "nested lam/let fast failed: {on_n:?}");
    assert!(off_n.is_ok(), "nested lam/let ref failed: {off_n:?}");
    Ok(())
}

fn run_shared_body_batch(
    switches: Switches,
    max_steps: u64,
    use_let: bool,
) -> Made<Result<(), KernelError>> {
    let limits = Limits {
        max_steps,
        ..LIMITS
    };
    let mut tables = Tables::new(LIMITS, LIMITS.max_nodes);
    let zero = tables.push_level(Level::Zero).ok_or("zero")?;
    let prop = tables.push_export(ExportNode::Sort(zero)).ok_or("prop")?;
    let pn = tables.intern_name("P").ok_or("P")?;
    let p0n = tables.intern_name("p0").ok_or("p0")?;
    let kn = tables.intern_name("k").ok_or("k")?;
    let tn = tables.intern_name("t").ok_or("t")?;
    let un = tables.intern_name("u").ok_or("u")?;
    let el = tables.intern_levels(&[]).ok_or("el")?;
    let pt = tables.push_export(ExportNode::Const(pn, el)).ok_or("pt")?;
    let p0 = tables.push_export(ExportNode::Const(p0n, el)).ok_or("p0")?;
    let kc = tables.push_export(ExportNode::Const(kn, el)).ok_or("kc")?;
    let bv0 = tables.push_export(ExportNode::BVar(0)).ok_or("bv0")?;
    let (decl_ty, shared_val, u_val) = if use_let {
        let lv = tables
            .push_export(ExportNode::Let(pt, p0, bv0))
            .ok_or("lv")?;
        let mut kv = lv;
        for _ in 0..8_usize {
            kv = tables.push_export(ExportNode::App(kc, kv)).ok_or("kv")?;
        }
        (pt, lv, kv)
    } else {
        let pp = tables.push_export(ExportNode::Forall(pt, pt)).ok_or("pp")?;
        let lam = tables.push_export(ExportNode::Lam(pt, bv0)).ok_or("lam")?;
        (pp, lam, lam)
    };
    let kt = tables
        .push_export(ExportNode::Forall(decl_ty, decl_ty))
        .ok_or("kt")?;
    let mut checker = Checker::new(
        &mut tables,
        AxiomPolicy::custom([String::from("P"), String::from("p0"), String::from("k")]),
        limits,
        switches,
        false,
    )
    .map_err(|err| format!("{err:?}"))?;
    let axioms = [
        ("P", tables.resolve_export(prop).ok_or("pe")?),
        ("p0", tables.resolve_export(pt).ok_or("p0e")?),
        ("k", tables.resolve_export(kt).ok_or("ke")?),
    ]
    .map(|(name, ty)| Declaration::Axiom {
        header: DeclarationHeader {
            name: String::from(name),
            level_params: Vec::new(),
            ty,
        },
        is_unsafe: false,
    });
    if let Err(err) = checker.admit(&mut tables, &axioms) {
        return Ok(Err(err));
    }
    for (name, value, hints) in [
        (tn, shared_val, None),
        (un, u_val, Some(ReducibilityHint::Regular(0))),
    ] {
        checker
            .enlist_entry(
                &mut tables,
                &Entry {
                    name,
                    params: &[],
                    ty: decl_ty,
                    value,
                    hints,
                },
            )
            .map_err(|err| format!("{err:?}"))?;
    }
    let mut worker = checker.worker(&tables).map_err(|err| format!("{err:?}"))?;
    Ok(worker
        .verify(0..checker.len())
        .map(|_| ())
        .map_err(|(_, e)| e))
}

#[test]
fn astra_r2_shared_lambda_and_shared_let_preserve_memos_at_tight_steps() -> Made<()> {
    for use_let in [false, true] {
        let mut lo = 1_u64;
        let mut hi = 64_u64;
        while lo < hi {
            let mid = lo.saturating_add(hi.saturating_sub(lo).wrapping_shr(1));
            if run_shared_body_batch(FAST_OFF, mid, use_let)?.is_ok() {
                hi = mid;
            } else {
                lo = mid.saturating_add(1);
            }
        }
        let off_res = run_shared_body_batch(FAST_OFF, lo, use_let)?;
        let on_res = run_shared_body_batch(Switches::ALL, lo, use_let)?;
        assert!(
            off_res.is_ok(),
            "use_let={use_let} base failed at min max_steps={lo}: {off_res:?}"
        );
        assert!(
            on_res.is_ok(),
            "use_let={use_let} head failed at base min max_steps={lo}: {on_res:?}"
        );
    }
    Ok(())
}
