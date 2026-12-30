extern crate std;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::super::constant::{
    FIT_SIZE, Fit, Kind, Place, fits_from, fits_ready, fits_small,
};
use super::super::super::fail::{Code, Fail, Res};
use super::super::super::model::script::{LIMITS, Made, Random, Script, Session, Setup};
use super::super::super::state::{Core, Switches};
use super::super::super::tables::Tables;
use super::super::super::term::{Node, TermId};
use super::super::super::value::{DEEP as DEEP_RANGE, Scope, Shape, Val};
use super::super::Typed;
use super::super::inner_memo::{pair_reach, reach_from};
use super::{Callee, DIRECT, grow_spine, resolve_const_tel};
use crate::expr::{ExportId, ExportNode};
use crate::limits::Limits;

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
    while let Node::Lam(ty, body) = core.node(term) {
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

#[derive(Clone, Copy, Debug)]
struct Bounds {
    steps: u64,
    depth: u32,
    nodes: u32,
}

const OPEN: Bounds = Bounds {
    steps: LIMITS.max_steps,
    depth: LIMITS.max_depth,
    nodes: LIMITS.max_nodes,
};

type Seen = (Result<(Val, Val), Fail>, u64, u32, [usize; 4]);

fn observe(core: &mut Core<'_>, term: TermId, want: bool, at: Bounds, run: Walk) -> Option<Seen> {
    core.reset();
    core.heap.set_max_nodes_for_test(OPEN.nodes);
    (core.steps, core.ceiling, core.fault) = (0, OPEN.steps, 0);
    (core.limits.max_steps, core.limits.max_depth) = (OPEN.steps, OPEN.depth);
    let (body, scope) = opened(core, term).ok()?;
    let Node::App(f, x) = core.node(body) else {
        return None;
    };
    let vars = core.heap.vars_len();
    core.heap.set_max_nodes_for_test(at.nodes);
    (core.steps, core.ceiling) = (0, at.steps);
    (core.limits.max_steps, core.limits.max_depth) = (at.steps, at.depth);
    let found = core.nested(|core, _| run(core, f, x, &scope, want));
    let left = [
        core.heap.vars_len().wrapping_sub(vars),
        core.args.len(),
        core.spine.len(),
        core.heap.size(),
    ];
    let found = found
        .map(|found| (found.ty, found.value))
        .map_err(|code| code.fail(core.fault));
    Some((found, core.steps, core.depth, left))
}

fn width(core: &Core<'_>, mut term: TermId) -> (usize, Node) {
    let mut width = 0_usize;
    loop {
        match core.node(term) {
            Node::Lam(_, body) => term = body,
            Node::App(f, _) => (term, width) = (f, width.saturating_add(1)),
            node => return (width, node),
        }
    }
}

#[test]
fn direct_application_requires_storage_for_every_claimed_argument() -> Made<()> {
    let text = format!("{HEADS}(def full () A (w18{}))", " a0".repeat(18));
    inside(&Script::parse(&text)?, |core| {
        let mut head = *bodies(core).last().ok_or("missing application")?;
        let Node::App(_, arg) = core.node(head) else {
            return Err("missing argument".into());
        };
        let mut width = 0_usize;
        while let Node::App(f, x) = core.node(head) {
            assert_eq!(core.node(x), core.node(arg));
            head = f;
            width = width.saturating_add(1);
        }
        let Node::Const { name, levels } = core.node(head) else {
            return Err("missing constant".into());
        };
        assert!(width > DIRECT);
        let spine = [arg; DIRECT];
        for count in 1..=width {
            core.reset();
            let scope = root_scope(core, false).map_err(|e| format!("{e:?}"))?;
            let (span, arity) = resolve_const_tel(core, name, width).ok_or("missing telescope")?;
            let callee = Callee {
                head,
                name,
                levels,
                span,
                arity,
            };
            let result = core
                .check_direct(&callee, &spine, count, &scope, false)
                .map(|_| ())
                .map_err(|code| code.fail(core.fault));
            let expected = spine.get(..count).map(|_| ()).ok_or(Fail::Invalid);
            assert_eq!(result, expected, "claimed {count} arguments");
        }
        Ok(())
    })
}

#[test]
fn direct_applications_agree_with_the_general_path() -> Made<()> {
    let (mut wide, mut narrow, mut refused, mut accepted) = (0, 0, 0, 0);
    for seed in 1..=60 {
        inside(&spines(seed, 60)?, |core| {
            for term in bodies(core) {
                for want in [false, true] {
                    let Some(warm) = observe(core, term, want, OPEN, general) else {
                        continue;
                    };
                    let fast = observe(core, term, want, OPEN, direct);
                    let slow = observe(core, term, want, OPEN, general);
                    assert_eq!(fast, slow, "seed {seed} {term:?} {want}");
                    assert_eq!(
                        warm.0.is_ok(),
                        warm.0.is_ok_and(|found| found.0 != Val::NONE)
                    );
                    let (args, head) = width(core, term);
                    if matches!(head, Node::Const { .. }) {
                        wide += usize::from(args > DIRECT);
                        narrow += usize::from(args <= DIRECT);
                    }
                    refused += usize::from(warm.0.is_err());
                    accepted += usize::from(warm.0.is_ok());
                }
            }
            Ok(())
        })?;
    }
    let seen = (wide, narrow, refused, accepted);
    assert!(
        wide > 150 && narrow > 1500 && refused > 300 && accepted > 1500,
        "{seen:?}"
    );
    Ok(())
}

#[test]
fn direct_applications_meet_every_limit_where_the_general_path_does() -> Made<()> {
    let mut refused = [0_usize; 3];
    for seed in 70..=77 {
        inside(&spines(seed, 14)?, |core| {
            for term in bodies(core) {
                let Some(full) = observe(core, term, true, OPEN, general) else {
                    continue;
                };
                let steps = (0..=full.1.min(90)).map(|steps| (0, Bounds { steps, ..OPEN }));
                let depth = (0..=14).map(|depth| (1, Bounds { depth, ..OPEN }));
                let nodes = (0..=70).map(|nodes| {
                    (
                        2,
                        Bounds {
                            nodes: nodes * 2,
                            ..OPEN
                        },
                    )
                });
                for (kind, at) in steps.chain(depth).chain(nodes) {
                    let fast = observe(core, term, true, at, direct);
                    let slow = observe(core, term, true, at, general);
                    assert_eq!(fast, slow, "seed {seed} {term:?} {at:?}");
                    let failed = fast.is_some_and(|seen| seen.0.is_err());
                    if let Some(count) = refused.get_mut(kind) {
                        *count += usize::from(failed && full.0.is_ok());
                    }
                }
            }
            Ok(())
        })?;
    }
    assert!(refused.iter().all(|&count| count > 100), "{refused:?}");
    Ok(())
}

fn under(core: &mut Core<'_>, term: TermId, one: bool, run: Walk) -> Res<Option<Seen>> {
    let mut scope = root_scope(core, one)?;
    let mut body = term;
    let mut level = 0;
    while let Node::Lam(ty, inner) = core.node(body) {
        let ty = core.eval(ty, &scope)?;
        let local = core.heap.local(level, ty)?;
        scope = core.heap.deepen(&scope, local)?;
        (body, level) = (inner, level.saturating_add(1));
    }
    let Node::App(f, x) = core.node(body) else {
        return Ok(None);
    };
    let before = core.steps;
    let found = core.nested(|core, _| run(core, f, x, &scope, true));
    let found = found
        .map(|found| (found.ty, found.value))
        .map_err(|code| code.fail(core.fault));
    let left = [0, core.args.len(), core.spine.len(), core.heap.size()];
    Ok(Some((
        found,
        core.steps.wrapping_sub(before),
        core.depth,
        left,
    )))
}

#[test]
fn a_warm_core_keeps_universe_instantiations_apart() -> Made<()> {
    let (mut differ, mut accepted) = (0, 0);
    for seed in 120..=150 {
        inside(&spines(seed, 40)?, |core| {
            for term in bodies(core) {
                let mut transcript = |run: Walk| -> Made<Vec<Option<Seen>>> {
                    core.reset();
                    (core.steps, core.fault) = (0, 0);
                    [false, true, false, true]
                        .into_iter()
                        .map(|one| under(core, term, one, run).map_err(|e| format!("{e:?}")))
                        .collect()
                };
                let _ = transcript(general)?;
                let slow = transcript(general)?;
                assert_eq!(transcript(direct)?, slow, "seed {seed} {term:?}");
                if let [Some(plain), Some(one), ..] = slow.as_slice() {
                    differ += usize::from(plain.0.is_ok() != one.0.is_ok() || plain.0 != one.0);
                    accepted += usize::from(plain.0.is_ok() || one.0.is_ok());
                }
            }
            Ok(())
        })?;
    }
    assert!(differ > 200 && accepted > 200, "{differ} {accepted}");
    Ok(())
}

#[test]
fn universe_instances_get_their_own_verdicts_on_a_warm_core() -> Made<()> {
    let cases = [
        ("((@ poly u) t t0 t1)", [true, true]),
        ("((@ gen u) (@ poly u))", [true, true]),
        ("((@ rfl u) t ((@ poly u) t t1 t0))", [true, true]),
        ("((@ gen 1) (@ poly u))", [false, true]),
        ("((@ poly 1) t t0 t1)", [false, true]),
        ("((@ poly u) A a0 x0)", [false, true]),
        ("((@ rfl 2) t t0)", [false, false]),
        ("((@ poly u) t t0 x0)", [false, false]),
    ];
    let mut text = String::from(HEADS);
    for (at, (body, _)) in cases.iter().enumerate() {
        writeln!(text, "(def c{at} (u) A (\\ {CONTEXT} {body}))").map_err(|e| format!("{e}"))?;
    }
    inside(&Script::parse(&text)?, |core| {
        let terms = bodies(core);
        let (_, terms) = terms.split_first().ok_or("Dyn")?;
        let runs: [Walk; 2] = [direct, general];
        for run in runs {
            for order in [[0, 1, 0, 1], [1, 0, 1, 0]] {
                core.reset();
                for at in order {
                    for (&term, (body, verdicts)) in terms.iter().zip(&cases) {
                        let seen = under(core, term, at == 1, run)
                            .map_err(|e| format!("{e:?}"))?
                            .ok_or("application")?;
                        assert_eq!(Some(&seen.0.is_ok()), verdicts.get(at), "{body} {at}");
                    }
                }
            }
        }
        Ok(())
    })
}

#[test]
fn a_scope_from_before_a_reset_never_reads_what_replaced_it() -> Made<()> {
    let mut refused = 0;
    inside(&spines(9, 120)?, |core| {
        for term in bodies(core) {
            core.reset();
            let (body, stale) = opened(core, term).map_err(|e| format!("{e:?}"))?;
            let Node::App(f, x) = core.node(body) else {
                continue;
            };
            if core.heap.terms.get(body).closed() {
                continue;
            }
            core.reset();
            let (_, fresh) = opened(core, term).map_err(|e| format!("{e:?}"))?;
            let value = core.eval(body, &fresh).map_err(|e| format!("{e:?}"))?;
            let start = Place {
                term: body,
                actual: value,
                past: 0,
            };
            assert_eq!(fits_ready(core, body, &stale, value), Fit::Rest(start));
            let runs: [Walk; 2] = [direct, general];
            for run in runs {
                let found = core.nested(|core, _| run(core, f, x, &stale, true));
                assert!(found.is_err(), "{term:?}");
                refused += 1;
            }
        }
        Ok(())
    })?;
    assert!(refused > 100, "{refused}");
    Ok(())
}

#[test]
fn stale_scopes_and_loose_variables_are_refused_on_both_paths() -> Made<()> {
    let mut refused = 0;
    inside(&spines(7, 80)?, |core| {
        for term in bodies(core) {
            core.reset();
            let (body, scope) = opened(core, term).map_err(|e| format!("{e:?}"))?;
            let Node::App(f, x) = core.node(body) else {
                continue;
            };
            if core.heap.terms.get(body).closed() {
                continue;
            }
            core.reset();
            for scope in [scope, Scope::empty()] {
                let runs: [Walk; 2] = [direct, general];
                for run in runs {
                    let found = core.nested(|core, _| run(core, f, x, &scope, true));
                    assert!(found.is_err(), "{term:?} {scope:?}");
                    refused += 1;
                }
            }
        }
        Ok(())
    })?;
    assert!(refused > 100, "{refused}");
    Ok(())
}

fn small_parts(core: &Core<'_>, term: TermId, out: &mut Vec<TermId>) {
    if core.heap.terms.get(term).size() <= FIT_SIZE && !out.contains(&term) {
        out.push(term);
    }
    match core.node(term) {
        Node::App(f, x) => {
            small_parts(core, f, out);
            small_parts(core, x, out);
        }
        Node::Lam(ty, _) | Node::Pi(ty, _) => small_parts(core, ty, out),
        _ => {}
    }
}

type Match = (Result<bool, Code>, u64, usize);

fn matched(core: &mut Core<'_>, run: impl FnOnce(&mut Core<'_>) -> Res<bool>) -> Match {
    let before = core.steps;
    let found = run(core);
    (found, core.steps.wrapping_sub(before), core.heap.size())
}

#[test]
fn the_ready_matcher_answers_and_charges_like_the_full_one() -> Made<()> {
    let mut seen = [0_usize; 4];
    for seed in 80..=95 {
        inside(&spines(seed, 24)?, |core| {
            for (at, term) in bodies(core).into_iter().enumerate() {
                let other = (at * 7 + 3) % 24;
                let terms = bodies(core);
                let &twin = terms.get(other).ok_or("twin")?;
                let run = |core: &mut Core<'_>, split: bool| -> Res<Vec<(Match, Fit)>> {
                    core.reset();
                    core.steps = 0;
                    let (body, scope) = opened(core, term)?;
                    let (other, _) = opened(core, twin)?;
                    let (mut parts, mut values) = (Vec::new(), Vec::new());
                    small_parts(core, body, &mut parts);
                    small_parts(core, other, &mut values);
                    values.extend_from_slice(&parts);
                    values.truncate(24);
                    parts.truncate(12);
                    let mut out = Vec::new();
                    for (nth, &value) in values.iter().enumerate() {
                        let Ok(value) = core.eval(value, &scope) else {
                            continue;
                        };
                        for &part in parts.iter().skip(nth % 3) {
                            let guess = fits_ready(core, part, &scope, value);
                            let found = matched(core, |core| {
                                if split {
                                    fits_small(core, part, &scope, value)
                                } else {
                                    fits_from(
                                        core,
                                        &scope,
                                        Place {
                                            term: part,
                                            actual: value,
                                            past: 0,
                                        },
                                    )
                                }
                            });
                            out.push((found, guess));
                        }
                    }
                    Ok(out)
                };
                let _ = run(core, false).map_err(|e| format!("{e:?}"))?;
                let whole = run(core, false).map_err(|e| format!("{e:?}"))?;
                let split = run(core, true).map_err(|e| format!("{e:?}"))?;
                assert_eq!(whole, split, "seed {seed} {term:?}");
                for ((found, steps, _), guess) in whole {
                    let slot = match guess {
                        Fit::Yes => {
                            assert_eq!((found, steps), (Ok(true), 0));
                            0
                        }
                        Fit::No => {
                            assert_eq!((found, steps), (Ok(false), 0));
                            1
                        }
                        Fit::Rest(rest) => {
                            2 + usize::from(!matches!(core.node(rest.term), Node::App(..)))
                        }
                    };
                    if let Some(count) = seen.get_mut(slot) {
                        *count += 1;
                    }
                }
            }
            Ok(())
        })?;
    }
    assert!(
        seen.iter().take(2).all(|&count| count > 500) && seen[2] + seen[3] > 100,
        "{seen:?}"
    );
    Ok(())
}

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
            for &[lam, pi] in towers.as_chunks().0 {
                core.reset();
                let mut run = || -> Res<()> {
                    let mut term = lam;
                    let mut goal = pi;
                    let mut scope = core.heap.scope(0)?;
                    let mut frame = core.heap.scope(0)?;
                    let mut newest = Val::NONE;
                    let mut reopened = None;
                    while let (Node::Lam(ty, body), Node::Pi(domain, inner)) =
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
                            assert_eq!(quick, both, "{height} {term:?} {goal:?}");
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
                            core.heap.local(both.max(core.heap.level(own)), own)?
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

const DEEP: Limits = Limits {
    max_steps: 1 << 40,
    max_depth: 1 << 20,
    max_nodes: 1 << 24,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Nest {
    Closed,
    Open,
    Variable,
    Shared,
    Wide,
    Domain,
    Lambda,
    Let,
    Redex,
}

fn nested(tables: &mut Tables, nest: Nest, depth: usize) -> Made<(ExportId, [ExportId; 2])> {
    let none = tables.intern_levels(&[]).ok_or("levels")?;
    let constant = |tables: &mut Tables, name: &str| {
        let name = tables.intern_name(name).ok_or("name")?;
        push(tables, ExportNode::Const(name, none))
    };
    let kind = constant(tables, "A")?;
    let [atom, one, two, hof, wide] =
        ["a0", "f1", "f2", "hof", "w13"].map(|name| constant(tables, name));
    let (atom, one, two, hof, wide) = (atom?, one?, two?, hof?, wide?);
    let newest = push(tables, ExportNode::BVar(0))?;
    let callee = push(tables, ExportNode::BVar(1))?;
    let arrow = push(tables, ExportNode::Forall(kind, kind))?;
    let mut partial = wide;
    for _ in 0..12 {
        partial = push(tables, ExportNode::App(partial, atom))?;
    }
    let mut term = match nest {
        Nest::Open | Nest::Variable => newest,
        Nest::Domain => kind,
        _ => atom,
    };
    for _ in 0..depth {
        term = match nest {
            Nest::Closed | Nest::Open => push(tables, ExportNode::App(one, term))?,
            Nest::Variable => push(tables, ExportNode::App(callee, term))?,
            Nest::Shared => {
                let first = push(tables, ExportNode::App(two, term))?;
                push(tables, ExportNode::App(first, term))?
            }
            Nest::Wide => push(tables, ExportNode::App(partial, term))?,
            Nest::Domain => push(tables, ExportNode::Forall(term, kind))?,
            Nest::Lambda => {
                let body = push(tables, ExportNode::Lam(kind, term))?;
                push(tables, ExportNode::App(hof, body))?
            }
            Nest::Let => push(tables, ExportNode::Let(kind, term, newest))?,
            Nest::Redex => {
                let body = push(tables, ExportNode::Lam(kind, term))?;
                push(tables, ExportNode::App(body, atom))?
            }
        };
    }
    Ok((term, [arrow, kind]))
}

fn push(tables: &mut Tables, node: ExportNode) -> Made<ExportId> {
    tables.push_export(node).ok_or_else(|| String::from("push"))
}

fn check_nested(nest: Nest, depth: usize, switches: Switches) -> Made<()> {
    let heads = format!("{HEADS}(axiom f2 () (-> A A A))");
    let heads = heads.replace("(axiom f2 () (! (x A) (-> (P x) A)))", "");
    let script = Script::parse(&heads)?;
    let setup = Setup {
        limits: DEEP,
        switches,
        ..Setup::PLAIN
    };
    let mut session = Session::open(&script, setup).map_err(|e| format!("{e:?}"))?;
    session.enlist(&script).map_err(|e| format!("{e:?}"))?;
    let tables = &mut session.own.store;
    let (term, kinds) = nested(tables, nest, depth)?;
    let term = tables.resolve_export(term).ok_or("term")?;
    let kinds = kinds.map(|kind| tables.resolve_export(kind));
    let mut found = Err(String::from("not entered"));
    session
        .checker
        .inside(&mut session.own.store, |core| {
            let mut run = || -> Res<()> {
                let mut scope = core.heap.scope(0)?;
                if matches!(nest, Nest::Open | Nest::Variable) {
                    for (level, kind) in (0..).zip(kinds.into_iter().flatten()) {
                        let kind = core.eval(TermId(kind.0), &Scope::empty())?;
                        let local = core.heap.local(level, kind)?;
                        scope = core.heap.deepen(&scope, local)?;
                    }
                }
                core.check(TermId(term.0), &scope, false).map(|_| ())
            };
            found = run().map_err(|e| format!("{nest:?} {depth} {e:?}"));
        })
        .map_err(|e| format!("{e:?}"))?;
    found
}

#[test]
fn nested_terms_check_within_a_two_mebibyte_stack() -> Made<()> {
    for (nest, depth) in [
        (Nest::Closed, 2_100),
        (Nest::Open, 2_100),
        (Nest::Variable, 2_100),
        (Nest::Shared, 2_000),
        (Nest::Wide, 2_100),
        (Nest::Domain, 1_550),
        (Nest::Lambda, 1_000),
        (Nest::Let, 1_700),
        (Nest::Redex, 1_050),
    ] {
        for switches in [Switches::ALL, Switches::NONE] {
            if nest == Nest::Shared && switches == Switches::NONE {
                continue;
            }
            std::thread::Builder::new()
                .stack_size(2 << 20)
                .spawn(move || check_nested(nest, depth, switches))
                .map_err(|e| format!("{e}"))?
                .join()
                .map_err(|_| format!("{nest:?} {depth}"))??;
        }
    }
    Ok(())
}

#[test]
fn long_spines_reserve_like_single_pushes_and_refuse_cleanly() -> Made<()> {
    for held in 0..40_usize {
        for more in 1..=20_usize {
            let mut spine = Vec::new();
            for _ in 0..held {
                grow_spine_for(&mut spine, 1)?;
                spine.push(TermId(0));
            }
            let before = (spine.len(), spine.capacity());
            let refused = grow_spine(&mut spine, held.saturating_add(more), |_, _| None);
            assert_eq!(refused, Err(Code::from(Fail::Nodes)));
            assert_eq!((spine.len(), spine.capacity()), before);
            grow_spine_for(&mut spine, more)?;
            let mut single = Vec::new();
            (0..held.saturating_add(more)).for_each(|at| single.push(at));
            assert_eq!(spine.capacity(), single.capacity(), "{held} {more}");
        }
    }
    Ok(())
}

fn grow_spine_for(spine: &mut Vec<TermId>, more: usize) -> Made<()> {
    let need = spine.len().saturating_add(more);
    if need <= spine.capacity() {
        return Ok(());
    }
    grow_spine(spine, need, |spine, more| {
        spine.try_reserve_exact(more).ok()
    })
    .map_err(|e| format!("{e:?}"))
}
