use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::constant::{Kind, MET, known_entry};
use super::super::model::script::{
    LIMITS, Made, Random, Script, Session, Setup, Shape, Verdict, current, renewed,
};
use super::super::state::Switches;
use super::super::value::{Cell, Scope, Val};

const PRELUDE: &str = "\
(axiom A () Type) (axiom x () A) (axiom y () A) (axiom z () A) (axiom f () (-> A A))\n\
(data Eq (u) 2 1 0 - (! (T (S u)) (a T) (b T) Prop)\n\
 ((Eq.refl 0 (! (T (S u)) (a T) ((@ Eq u) T a a))))\n\
 ((Eq.rec (v u) k 1 1\n\
  ((T (S u)) (a T) (m (! (b T) (h ((@ Eq u) T a b)) (S v))) (r (m a ((@ Eq.refl u) T a))))\n\
  (! (b T) (h ((@ Eq u) T a b)) (m b h)) ((Eq.refl 0 r)))))\n\
(data False () 0 0 0 - Prop ()\n\
 ((False.rec (v) - 1 0 ((m (-> False (S v)))) (! (h False) (m h)) ())))\n\
(data Acc (u) 2 1 0 rx (! (T (S u)) (r (-> T T Prop)) (a T) Prop)\n\
 ((Acc.intro 2 (! (T (S u)) (r (-> T T Prop)) (a T) (h (! (b T) (l (r b a)) ((@ Acc u) T r b)))\n\
   ((@ Acc u) T r a))))\n\
 ((Acc.rec (v u) - 1 1\n\
  ((T (S u)) (r (-> T T Prop)) (m (! (a T) (t ((@ Acc u) T r a)) (S v)))\n\
   (s (! (a T) (h (! (b T) (l (r b a)) ((@ Acc u) T r b)))\n\
     (i (! (b T) (l (r b a)) (m b (h b l)))) (m a ((@ Acc.intro u) T r a h)))))\n\
  (! (a T) (t ((@ Acc u) T r a)) (m a t))\n\
  ((Acc.intro 2 (\\ (a T) (h (! (b T) (l (r b a)) ((@ Acc u) T r b)))\n\
    (s a h (\\ (b T) (l (r b a)) ((@ Acc.rec v u) T r m s b (h b l))))))))))\n\
(axiom hxy () ((@ Eq 1) A x y)) (axiom hyz () ((@ Eq 1) A y z))\n\
(axiom symm (u) (! (T (S u)) (a T) (b T) (h ((@ Eq u) T a b)) ((@ Eq u) T b a)))\n\
(axiom trans (u) (! (T (S u)) (a T) (b T) (c T) (h ((@ Eq u) T a b)) (k ((@ Eq u) T b c)) ((@ Eq u) T a c)))\n\
(axiom congr (u v) (! (T (S u)) (U (S v)) (g (-> T U)) (a T) (b T) (h ((@ Eq u) T a b)) ((@ Eq v) U (g a) (g b))))\n";

#[derive(Clone)]
struct Proven {
    proof: String,
    left: String,
    right: String,
}

fn equation(left: &str, right: &str) -> String {
    format!("((@ Eq 1) A {left} {right})")
}

fn proven(random: &mut Random, fuel: usize) -> Made<Proven> {
    if fuel == 0 {
        let (proof, left, right) = random.pick(&[
            ("hxy", "x", "y"),
            ("hyz", "y", "z"),
            ("((@ Eq.refl 1) A z)", "z", "z"),
        ])?;
        return Ok(Proven {
            proof: proof.into(),
            left: left.into(),
            right: right.into(),
        });
    }
    let inner = proven(random, fuel.saturating_sub(1))?;
    let Proven { proof, left, right } = &inner;
    Ok(match random.below(4) {
        0 => Proven {
            proof: format!("((@ symm 1) A {left} {right} {proof})"),
            left: right.clone(),
            right: left.clone(),
        },
        1 => Proven {
            proof: format!("((@ congr 1 1) A A f {left} {right} {proof})"),
            left: format!("(f {left})"),
            right: format!("(f {right})"),
        },
        2 => Proven {
            proof: format!(
                "((@ trans 1) A {left} {right} {left} {proof} ((@ symm 1) A {left} {right} {proof}))"
            ),
            left: left.clone(),
            right: left.clone(),
        },
        _ => Proven {
            proof: format!(
                "((@ trans 1) A {left} {left} {right} ((@ Eq.refl 1) A {left}) {proof})"
            ),
            left: left.clone(),
            right: right.clone(),
        },
    })
}

fn settings() -> impl Iterator<Item = Switches> {
    let single = (0..11).map(|bit| Switches(Switches::ALL.0 & !(1_u32.wrapping_shl(bit))));
    [Switches::ALL, Switches::NONE].into_iter().chain(single)
}

fn judged(text: &str) -> Made<Verdict> {
    let script = Script::parse(text)?;
    let oracle = current(&script, false).ok_or("oracle did not load")?;
    for switches in settings() {
        let setup = Setup {
            switches,
            ..Setup::PLAIN
        };
        let found = Verdict::from(&renewed(&script, setup));
        assert_eq!(found, oracle, "{switches:?}\n{text}");
    }
    Ok(oracle)
}

#[test]
fn marked_goals_always_intern_to_the_inferred_type() -> Made<()> {
    let mut random = Random::new(0x484);
    let mut text = String::from(PRELUDE);
    let mut names = Vec::new();
    for at in 0..48 {
        let fuel = random.below(5).saturating_add(1);
        let made = proven(&mut random, fuel)?;
        let goal = equation(&made.left, &made.right);
        let _ = writeln!(text, "(thm t{at} () {goal} {})", made.proof);
        names.push(format!("t{at}"));
    }
    let script = Script::parse(&text)?;
    let mut session = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let (mut met, mut refused) = (0_usize, 0_usize);
    let inside = session.checker.inside(&mut session.own.store, |core| {
        let mut parts = Vec::new();
        for at in 0..core.library.constants.len() {
            if let Some(found) = core.library.constants.get(at)
                && let Kind::Theorem { value } = found.kind
            {
                parts.push((found.ty, value));
            }
        }
        assert_eq!(parts.len(), names.len());
        let runs = [false, true].into_iter().flat_map(|warm| {
            let pairs = parts
                .iter()
                .flat_map(|own| parts.iter().map(move |at| (own.1, at.0)));
            pairs.map(move |(value, goal)| (warm, value, goal))
        });
        for (warm, value, goal) in runs {
            let scope = Scope::empty();
            core.reset();
            core.steps = 0;
            let known = core.check(value, &scope, false).map(|typed| typed.ty);
            let wanted = core.eval(goal, &scope);
            assert!(known.is_ok() && wanted.is_ok());
            if !warm {
                core.reset();
            }
            let found = core.check_fit(value, &scope, false, Some((goal, &scope)));
            let found = found.map(|typed| (typed.ty, typed.value));
            assert!(found.is_ok());
            if found == Ok((MET, Val::NONE)) {
                assert_eq!(known, wanted);
                met = met.saturating_add(1);
            } else {
                assert!(!warm || known != wanted);
                refused = refused.saturating_add(1);
            }
        }
    });
    inside.map_err(|err| format!("{err:?}"))?;
    assert!(met >= 48 && refused >= 1_000, "{met} {refused}");
    Ok(())
}

#[test]
fn random_proofs_and_their_tampered_forms_match_the_older_checker() -> Made<()> {
    let mut random = Random::new(0x302);
    let (mut accepted, mut rejected) = (0_usize, 0_usize);
    for _ in 0..40 {
        let fuel = random.below(5).saturating_add(1);
        let made = proven(&mut random, fuel)?;
        let goal = equation(&made.left, &made.right);
        let whole = format!("{PRELUDE}(thm t () {goal} {})", made.proof);
        assert_eq!(judged(&whole)?, Verdict::Accept);
        accepted = accepted.saturating_add(1);
        let opened = format!(
            "{PRELUDE}(thm t () (! (p A) (h {}) (q (-> A Prop)) {goal}) (\\ (p A) (h {}) (q (-> A Prop)) {}))",
            equation("p", "x"),
            equation("p", "x"),
            made.proof
        );
        assert_eq!(judged(&opened)?, Verdict::Accept);
        let (from, to) = random.pick(&[
            ("hxy", "hyz"),
            ("hyz", "hxy"),
            ("A x y", "A y x"),
            ("A y z", "A z y"),
            ("Eq.refl 1) A z", "Eq.refl 1) A y"),
        ])?;
        let wrong = made.proof.replacen(from, to, 1);
        if wrong != made.proof {
            let text = format!("{PRELUDE}(thm t () {goal} {wrong})");
            if judged(&text)? == Verdict::Reject {
                rejected = rejected.saturating_add(1);
            }
        }
        let text = format!(
            "{PRELUDE}(thm t () {} {})",
            equation(&made.left, &format!("(f (f {}))", made.right)),
            made.proof
        );
        assert_eq!(judged(&text)?, Verdict::Reject);
        rejected = rejected.saturating_add(1);
    }
    assert!(accepted == 40 && rejected >= 50, "{accepted} {rejected}");
    Ok(())
}

#[test]
fn eliminators_universes_and_shadowed_proofs_keep_their_verdicts() -> Made<()> {
    let eq = "(@ Eq 1) A";
    let moved = "((@ Eq.rec 0 1) A x (\\ (b A) (h ((@ Eq 1) A x b)) ((@ Eq 1) A b x)) ((@ Eq.refl 1) A x) y hxy)";
    let accessible = "(axiom r () (-> A A Prop)) (axiom w () ((@ Acc 1) A r x)) (axiom D () (! (a A) (t ((@ Acc 1) A r a)) Prop))\n\
        (axiom step () (! (a A) (h (! (b A) (l (r b a)) ((@ Acc 1) A r b))) (i (! (b A) (l (r b a)) (D b (h b l)))) (D a ((@ Acc.intro 1) A r a h))))\n";
    let folded = "((@ Acc.rec 0 1) A r D step x w)";
    let cases = [
        ("", format!("({eq} y x)"), moved.into(), true),
        ("", format!("({eq} x y)"), moved.into(), false),
        (accessible, "(D x w)".into(), folded.into(), true),
        (accessible, "(D y w)".into(), folded.into(), false),
        (
            "(axiom no () False)",
            format!("({eq} x z)"),
            format!("((@ symm 1) A z x ((@ False.rec 0) (\\ (h False) ({eq} z x)) no))"),
            true,
        ),
        (
            "(axiom no () False)",
            format!("({eq} x z)"),
            format!("((@ symm 1) A z x ((@ False.rec 0) (\\ (h False) ({eq} x z)) no))"),
            false,
        ),
        (
            "",
            "((@ Eq 2) Type A A)".into(),
            "((@ symm 2) Type A A ((@ Eq.refl 2) Type A))".into(),
            true,
        ),
        (
            "",
            "((@ Eq 2) Type A A)".into(),
            "((@ symm 2) Type A A ((@ Eq.refl 1) Type A))".into(),
            false,
        ),
        (
            "",
            format!("(! (x A) (h ({eq} x y)) (x A) (k ({eq} y x)) ({eq} x y))"),
            format!("(\\ (x A) (h ({eq} x y)) (x A) (k ({eq} y x)) ((@ symm 1) A y x k))"),
            true,
        ),
        (
            "",
            format!("(! (x A) (h ({eq} x y)) (x A) (k ({eq} y x)) ({eq} x y))"),
            format!("(\\ (x A) (h ({eq} x y)) (x A) (k ({eq} y x)) ((@ symm 1) A y x h))"),
            false,
        ),
    ];
    let phantom = "(axiom G () Prop) (axiom P (u) (-> A Prop)) (axiom H (w) (-> (S w) Prop))\n\
        (axiom mk (u) (! (n A) ((@ P u) n))) (axiom use (v) (! (n A) (h ((@ P v) n)) G))\n\
        (axiom sort (u) (! (n A) ((@ H (s u)) (S u)))) (axiom over (v) (! (n A) (h ((@ H (s v)) (S v))) G))\n";
    let levels = [("1", "1", true), ("1", "2", false), ("2", "1", false)]
        .into_iter()
        .flat_map(|(made, used, sound)| {
            [("use", "mk"), ("over", "sort")].map(|(take, give)| {
                let proof = format!("((@ {take} {used}) x ((@ {give} {made}) x))");
                (phantom, String::from("G"), proof, sound)
            })
        });
    for (extra, goal, proof, sound) in cases.into_iter().chain(levels) {
        let text = format!("{PRELUDE}{extra}(thm t () {goal} {proof})");
        let wanted = if sound {
            Verdict::Accept
        } else {
            Verdict::Reject
        };
        assert_eq!(judged(&text)?, wanted, "{text}");
    }
    Ok(())
}

#[test]
fn shared_result_types_never_expand_against_a_small_goal() -> Made<()> {
    let mut script = Script::parse(
        "(axiom A () Type) (axiom a () A) (axiom P () (-> A Prop)) (axiom both () (-> Prop Prop Prop))\n\
         (axiom G () Prop) (axiom take () (! (u Prop) (h (both u u)) G))\n\
         (axiom big () (! (v A) G)) (thm t () G (take G (big a)))",
    )?;
    let named =
        |script: &mut Script, name: &str| script.shape(Shape::Const(name.into(), Vec::new()));
    let pred = named(&mut script, "P")?;
    let both = named(&mut script, "both")?;
    let (var, point) = (script.shape(Shape::Var(0))?, named(&mut script, "a")?);
    let mut towers = Vec::new();
    for leaf in [var, point] {
        let mut whole = script.shape(Shape::App(pred, leaf))?;
        for _ in 0..60 {
            towers.push(whole);
            let half = script.shape(Shape::App(both, whole))?;
            whole = script.shape(Shape::App(half, whole))?;
        }
        towers.push(whole);
    }
    let (body, below) = (
        *towers.get(60).ok_or("open tower")?,
        *towers.get(120).ok_or("closed tower")?,
    );
    let domain = named(&mut script, "A")?;
    let ty = script.shape(Shape::Pi(domain, body))?;
    let take = named(&mut script, "take")?;
    let big = named(&mut script, "big")?;
    let proof = script.shape(Shape::App(big, point))?;
    let half = script.shape(Shape::App(take, below))?;
    let value = script.shape(Shape::App(half, proof))?;
    let count = script.items.len();
    let mut set = |at: usize, id: u32, first: bool| -> Made<()> {
        let decl = script.items.get_mut(at).and_then(|item| item.first_mut());
        let mut roots = super::super::model::script::roots(decl.ok_or("item")?);
        let root = if first {
            roots.first_mut()
        } else {
            roots.last_mut()
        };
        root.ok_or("root")?.0 = id;
        Ok(())
    };
    set(count.saturating_sub(2), ty, false)?;
    set(count.saturating_sub(1), value, true)?;
    let mut session = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    assert!(session.checker.steps < 4_000, "{}", session.checker.steps);
    assert!(session.checker.steps < LIMITS.max_steps);
    Ok(())
}

#[test]
fn known_values_match_a_template_exactly_when_it_evaluates_to_them() -> Made<()> {
    let mut text = String::from(
        "(axiom N () Type) (axiom o () N) (axiom i () N) (axiom q () (-> N N N)) (axiom p (u v) (-> (S u) (S v) N))\n",
    );
    for count in [1_usize, 2, 63, 64, 65, 66, 130] {
        let types = "N ".repeat(count);
        let _ = writeln!(text, "(axiom w{count} () (-> {types} N))");
        for (at, last) in ["o", "i"].into_iter().enumerate() {
            let same = "o ".repeat(count.saturating_sub(1));
            let _ = writeln!(text, "(def a{count}x{at} () N (w{count} {last} {same}))");
            let _ = writeln!(text, "(def b{count}x{at} () N (w{count} {same} {last}))");
        }
        let _ = writeln!(text, "(def c{count} () (-> {types} N) w{count})");
    }
    for (at, term) in [
        "q o i",
        "q i o",
        "q (q o i) i",
        "q (q o o) i",
        "q (w2 o i) o",
    ]
    .into_iter()
    .chain([
        "(@ p 1 1) N N",
        "q o ((@ p 1 1) N N)",
        "q o ((@ p 1 2) N Type)",
    ])
    .enumerate()
    {
        let _ = writeln!(text, "(def d{at} () N ({term}))");
    }
    text.push_str("(def e0 () (-> N N) (q o)) (def e1 () (-> N N N) q) (def e2 () N o)\n");
    let script = Script::parse(&text)?;
    let mut session = Session::open(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    session.run(&script).map_err(|err| format!("{err:?}"))?;
    let (mut equal, mut apart, mut wide) = (0_usize, 0_usize, 0_usize);
    let inside = session.checker.inside(&mut session.own.store, |core| {
        let bodies = core
            .library
            .constants
            .iter()
            .filter_map(|found| match found.kind {
                Kind::Definition { value, .. } => Some(value),
                _ => None,
            });
        let bodies: Vec<_> = bodies.collect();
        let scope = Scope::empty();
        for &actual in &bodies {
            for &term in &bodies {
                core.reset();
                let value = core.eval(actual, &scope);
                assert!(value.is_ok());
                let value = value.unwrap_or(Val::NONE);
                core.fixed.clear();
                core.steps = 0;
                let found = known_entry(core, term, &scope, value);
                assert_eq!(core.steps, 0);
                let same = core.eval(term, &scope) == Ok(value);
                if matches!(core.heap.cell(value), Cell::AppStep { .. }) {
                    assert!(!found);
                    wide = wide.saturating_add(1);
                    continue;
                }
                assert_eq!(found, same, "{actual:?} {term:?}");
                let count = if same { &mut equal } else { &mut apart };
                *count = count.saturating_add(1);
            }
        }
    });
    inside.map_err(|err| format!("{err:?}"))?;
    assert!(
        equal >= 25 && apart >= 1_000 && wide >= 400,
        "{equal} {apart} {wide}"
    );
    Ok(())
}
