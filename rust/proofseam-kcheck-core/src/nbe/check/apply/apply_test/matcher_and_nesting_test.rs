extern crate std;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use super::super::super::super::constant::{
    FIT_SIZE, Fit, Place, fits_from, fits_ready, fits_small,
};
use super::super::super::super::fail::{Code, Fail, Res};
use super::super::super::super::model::script::{Made, Script, Session, Setup};
use super::super::super::super::state::{Core, Switches};
use super::super::super::super::tables::Tables;
use super::super::super::super::term::{Node, TermId};
use super::super::super::super::value::Scope;
use super::super::grow_spine;
use super::{HEADS, bodies, inside, opened, spines};
use crate::expr::{ExportId, ExportNode};
use crate::limits::Limits;

fn small_parts(core: &Core<'_>, term: TermId, out: &mut Vec<TermId>) {
    if core.heap.terms.get(term).size() <= FIT_SIZE && !out.contains(&term) {
        out.push(term);
    }
    match core.node(term) {
        Node::App(f, x, _) => {
            small_parts(core, f, out);
            small_parts(core, x, out);
        }
        Node::Lam(ty, _, _) | Node::Pi(ty, _, _) => small_parts(core, ty, out),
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
