use alloc::format;
use alloc::string::String;
use core::fmt::Write as _;

use super::super::super::model::script::{LIMITS, Made, Random, Script, Session, Setup};
use super::super::super::state::Switches;
use super::FAST_PROOF_BIT;
use crate::limits::Limits;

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

fn assert_reject_on_last(label: &str, base: &str, thm: &str) -> Made<()> {
    let text = format!("{base}\n{thm}");
    let script = Script::parse(&text)?;
    let last = script.items.len().saturating_sub(1);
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
        assert!(
            res.is_err(),
            "{label}: expected reject under {switches:?}, got Ok(())"
        );
    }
    Ok(())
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
            "(thm bad11 () Nat\n\
               (let h (WrapType Nat) (WrapType.mk Nat a0) (. WrapType 0 h)))\n",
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
        assert_reject_on_last(label, &base, thm)?;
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
