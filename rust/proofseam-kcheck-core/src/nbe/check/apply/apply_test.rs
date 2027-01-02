mod direct_and_limits_test;
mod matcher_and_nesting_test;
mod warm_and_scopes_test;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::super::constant::Kind;
use super::super::super::fail::{Fail, Res};
use super::super::super::model::script::{Made, Random, Script, Session, Setup};
use super::super::super::state::Core;
use super::super::super::term::{Node, TermId};
use super::super::super::value::{DEEP as DEEP_RANGE, Scope, Shape, Val};
use super::super::Typed;
use super::super::inner_memo::{pair_reach, reach_from};

const HEADS: &str = "\
    (axiom A () Type) (axiom B () Type) (axiom a0 () A) (axiom b0 () B)\n\
    (axiom P () (-> A Type)) (axiom p () (! (x A) (P x)))\n\
    (axiom f1 () (-> A A)) (axiom f2 () (! (x A) (-> (P x) A)))\n\
    (axiom f3 () (! (x A) (-> A (! (y A) (-> (P x) (P y))))))\n\
    (axiom poly (u) (! (T (S u)) (-> T T T)))\n\
    (axiom pick (u v) (! (T (S u)) (U (S v)) (-> T U T)))\n\
    (axiom same (u) (! (T (S u)) (x T) (y T) Prop))\n\
    (axiom rfl (u) (! (T (S u)) (x T) ((@ same u) T x x)))\n\
    (axiom gen (u) (-> (! (T (S u)) (-> T T T)) A))\n\
    (axiom hof () (-> (-> A A) A)) (axiom dep () (-> (! (x A) (P x)) A))\n\
    (def Dyn () (-> A Type) (\\ (x A) (-> A (P x)))) (axiom late () (! (x A) (Dyn x)))\n\
    (axiom w12 () (-> A A A A A A A A A A A A A))\n\
    (axiom w13 () (-> A A A A A A A A A A A A A A))\n\
    (axiom w18 () (-> A A A A A A A A A A A A A A A A A A A))\n";

const CONTEXT: &str =
    "(x0 A) (x1 A) (x2 B) (x3 (P x0)) (x4 (-> A A)) (x5 (-> A A A)) (t (S u)) (t0 t) (t1 t)";

fn one_of(random: &mut Random, texts: &[&str]) -> String {
    let at = random.below(texts.len());
    texts.get(at).copied().unwrap_or_default().into()
}

fn wide(random: &mut Random, name: &str, width: usize, fuel: usize) -> String {
    let args: Vec<String> = (0..width).map(|_| typed(random, 0, fuel)).collect();
    format!("({name} {})", args.join(" "))
}

fn typed(random: &mut Random, want: usize, fuel: usize) -> String {
    let near = fuel == 0 || random.below(3) == 0;
    let next = fuel.saturating_sub(1);
    match want {
        0 if near => one_of(random, &["x0", "x1", "a0"]),
        0 => match random.below(12) {
            0 => format!("(f1 {})", typed(random, 0, next)),
            1 => format!("(f2 x0 {})", typed(random, 2, next)),
            2 => format!(
                "((@ poly 1) A {} {})",
                typed(random, 0, next),
                typed(random, 0, next)
            ),
            3 => format!(
                "((@ pick 1 1) A B {} {})",
                typed(random, 0, next),
                typed(random, 1, next)
            ),
            4 => format!("(hof {})", typed(random, 3, next)),
            5 => "(dep p)".into(),
            6 => format!("(x4 {})", typed(random, 0, next)),
            7 => wide(random, "w12", 12, next >> 1),
            8 => wide(random, "w13", 13, next >> 1),
            9 => wide(random, "w18", 18, next >> 1),
            10 => format!(
                "((@ poly 1) (-> A A) x4 (\\ (z A) z) {})",
                typed(random, 0, next)
            ),
            _ => format!("(x5 {} {})", typed(random, 0, next), typed(random, 0, next)),
        },
        1 if near => one_of(random, &["x2", "b0"]),
        1 => format!(
            "((@ poly 1) B {} {})",
            typed(random, 1, next),
            typed(random, 1, next)
        ),
        2 if near => one_of(random, &["x3", "(p x0)"]),
        2 => match random.below(3) {
            0 => format!(
                "(f3 x0 {} x0 {})",
                typed(random, 0, next),
                typed(random, 2, next)
            ),
            1 => format!("(late x0 {})", typed(random, 0, next)),
            _ => format!(
                "((@ poly 1) (P x0) {} {})",
                typed(random, 2, next),
                typed(random, 2, next)
            ),
        },
        _ => match random.below(4) {
            0 => "x4".into(),
            1 => "f1".into(),
            2 => format!("(x5 {})", typed(random, 0, next)),
            _ => format!("(\\ (z A) {})", typed(random, 0, next)),
        },
    }
}

fn spines(seed: u64, count: usize) -> Made<Script> {
    let mut random = Random::new(seed);
    let mut text = String::from(HEADS);
    for at in 0..count {
        let body = match random.below(19) {
            15 => "((@ gen u) (@ poly u))".into(),
            16 => "((@ gen 1) (@ poly u))".into(),
            17 => "((@ pick 1 1) ((@ same u) t t0 t1) ((@ same 2) t t0 t1) x0 x0)".into(),
            18 => "((@ gen u) (\\ (T (S u)) (y T) (z T) y))".into(),
            12 => wide(&mut random, "w12", 12, 1),
            13 => wide(&mut random, "w13", 13, 1),
            14 => wide(&mut random, "w18", 18, 1),
            8 => "((@ poly u) t t0 t1)".into(),
            9 => "((@ rfl u) t ((@ poly u) t t1 t0))".into(),
            10 => format!("((@ pick u 1) t A t1 {})", typed(&mut random, 0, 2)),
            11 => "((@ poly u) t t0 x0)".into(),
            0 => format!("(f1 {})", typed(&mut random, 1, 1)),
            1 => format!("(f2 x1 {})", typed(&mut random, 2, 2)),
            2 => format!("((@ poly 1) A {})", typed(&mut random, 0, 2)),
            3 => format!(
                "((@ same 1) A {} {})",
                typed(&mut random, 0, 2),
                typed(&mut random, 0, 2)
            ),
            4 => format!("((@ rfl 1) (P x0) {})", typed(&mut random, 2, 2)),
            5 => format!("(f1 x0 {})", typed(&mut random, 0, 1)),
            _ => {
                let kind = random.below(3);
                typed(&mut random, kind, 4)
            }
        };
        writeln!(text, "(def c{at} (u) A (\\ {CONTEXT} {body}))").map_err(|e| format!("{e}"))?;
    }
    Script::parse(&text)
}

fn root_scope(core: &mut Core<'_>, one: bool) -> Res<Scope> {
    if !one {
        return core.heap.scope(0);
    }
    let name = core.names.lookup("poly").ok_or(Fail::Invalid)?;
    let params = core.constant(name).ok_or(Fail::Invalid)?.params;
    let one = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
    let list = core.heap.terms.level_list(&[one])?;
    let root = core.root(params, list)?;
    core.heap.scope(root)
}

fn opened(core: &mut Core<'_>, mut term: TermId) -> Res<(TermId, Scope)> {
    let mut scope = root_scope(core, term.0 & 1 != 0)?;
    let mut level = 0;
    while let Node::Lam(ty, body, _) = core.node(term) {
        let ty = core.eval(ty, &scope)?;
        let local = core.heap.local(level, ty)?;
        scope = core.heap.deepen(&scope, local)?;
        (term, level) = (body, level.saturating_add(1));
    }
    Ok((term, scope))
}

fn bodies(core: &Core<'_>) -> Vec<TermId> {
    let named = |constant: &super::super::super::constant::Constant| match constant.kind {
        Kind::Definition { value, .. } => Some(value),
        _ => None,
    };
    core.library.constants.iter().filter_map(named).collect()
}

fn inside(script: &Script, work: impl FnOnce(&mut Core<'_>) -> Made<()>) -> Made<()> {
    let mut session = Session::open(script, Setup::PLAIN).map_err(|e| format!("{e:?}"))?;
    session.enlist(script).map_err(|e| format!("{e:?}"))?;
    let mut out = Err(String::from("not entered"));
    session
        .checker
        .inside(&mut session.own.store, |core| out = work(core))
        .map_err(|e| format!("{e:?}"))?;
    out
}

type Walk = fn(&mut Core<'_>, TermId, TermId, &Scope, bool) -> Res<Typed>;

fn direct(core: &mut Core<'_>, f: TermId, x: TermId, scope: &Scope, want: bool) -> Res<Typed> {
    core.check_app(f, x, scope, want).map(super::Held::typed)
}

fn general(core: &mut Core<'_>, f: TermId, x: TermId, scope: &Scope, want: bool) -> Res<Typed> {
    core.check_long(&[], Some(x), f, scope, want)
        .map(super::Held::typed)
}

type Seen = (Result<(Val, Val), Fail>, u64, u32, [usize; 4]);

fn tower(random: &mut Random, binder: &str, height: usize) -> String {
    let mut text = String::new();
    for at in 0..height {
        let back = random.below(at.saturating_add(2));
        let ty = match at.checked_sub(back) {
            _ if at & 1 == 0 || back == 0 => String::from("A"),
            Some(name) if name & 1 == 0 => format!("(P v{name})"),
            _ => String::from("(P a0)"),
        };
        text.extend(["(", binder, " (v", &format!("{at}"), " ", &ty, ") "]);
    }
    let last = height.saturating_sub(1) & !1;
    let body = format!("(f1 v{last})");
    text.push_str(if binder == "!" { "Prop" } else { &body });
    text.push_str(&")".repeat(height));
    text
}

#[test]
fn the_newest_local_bounds_exactly_what_a_binder_captures() -> Made<()> {
    let mut random = Random::new(11);
    let (mut short, mut walked, mut loose) = (0, 0, 0_usize);
    for height in [
        1_usize, 2, 3, 5, 9, 20, 30, 31, 32, 33, 40, 127, 128, 129, 140, 170, 200, 220, 240,
    ] {
        let mut text = String::from(HEADS);
        for at in 0..12 {
            let lam = tower(&mut random, "\\", height);
            let pi = tower(&mut random, "!", height);
            writeln!(text, "(def l{at} () A {lam})\n(def q{at} () Type {pi})")
                .map_err(|e| format!("{e}"))?;
        }
        inside(&Script::parse(&text)?, |core| {
            let towers = bodies(core);
            let (_, towers) = towers.split_first().ok_or("Dyn")?;
            let pairs = towers.as_chunks().0.iter();
            for (&[lam, pi], slots) in pairs.flat_map(|own| [(own, true), (own, false)]) {
                core.reset();
                core.heap.scatter(slots);
                let mut run = || -> Res<()> {
                    let mut term = lam;
                    let mut goal = pi;
                    let mut scope = core.heap.scope(0)?;
                    let mut frame = core.heap.scope(0)?;
                    let mut newest = Val::NONE;
                    let mut reopened = None;
                    while let (Node::Lam(ty, body, _), Node::Pi(domain, inner, _)) =
                        (core.node(term), core.node(goal))
                    {
                        let whole = core.heap.reach(term, &scope)?;
                        let both = whole.max(core.heap.reach(goal, &frame)?);
                        let used = [body, inner].map(|at| core.heap.terms.get(at).uses_bound());
                        let tops = [
                            core.heap.close(Shape::Lam, term, &scope)?,
                            core.heap.close(Shape::Pi, goal, &frame)?,
                        ];
                        let [lam_top, pi_top] = tops;
                        for (own, other) in [(newest, newest), (lam_top, pi_top)] {
                            let sides = ((term, &scope, own), (goal, &frame, other));
                            let quick = pair_reach(&core.heap, sides.0, sides.1)?;
                            let spread = [term, goal].map(|at| {
                                let info = core.heap.terms.get(at);
                                core.heap.terms.spread(at, info).is_some()
                            });
                            assert!(
                                quick == both || spread.contains(&true) && both.within(quick),
                                "{height} {term:?} {goal:?} {quick:?} {both:?}"
                            );
                        }
                        assert_eq!(reach_from(&core.heap, term, &scope, lam_top)?, whole);
                        if core.heap.terms.get(term).uses_bound() {
                            assert_eq!(reach_from(&core.heap, term, &scope, newest)?, whole);
                        }
                        let info = core.heap.terms.get(term);
                        if let Some(outer) = reopened {
                            let exact = core.heap.reach(term, &outer)?;
                            let top = core.heap.close(Shape::Lam, term, &outer)?;
                            assert_eq!(reach_from(&core.heap, term, &outer, top)?, exact);
                            loose = loose.wrapping_add(usize::from(core.heap.level(top) != exact));
                        } else if core.heap.terms.range(term, info) > DEEP_RANGE {
                            reopened = Some(core.heap.opened(lam_top)?);
                        }
                        short += usize::from(newest != Val::NONE);
                        walked += 1;
                        let own = core.eval(ty, &scope)?;
                        let _ = core.eval(domain, &frame)?;
                        let local = if used.contains(&true) {
                            core.heap.fresh(both.max(core.heap.level(own)), own)?
                        } else {
                            Val::NONE
                        };
                        scope = core.heap.deepen_pair(&scope, &mut frame, local)?;
                        if let Some(outer) = &mut reopened {
                            let high = core.heap.local(1_000, own)?;
                            *outer = core.heap.deepen(outer, high)?;
                        }
                        (newest, term, goal) = (local, body, inner);
                    }
                    Ok(())
                };
                run().map_err(|e| format!("{height}: {e:?}"))?;
            }
            Ok(())
        })?;
    }
    assert!(
        short > 500 && walked > short && loose > 20,
        "{short} of {walked}, {loose}"
    );
    Ok(())
}
