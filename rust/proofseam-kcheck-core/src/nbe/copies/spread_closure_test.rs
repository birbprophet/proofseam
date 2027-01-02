use alloc::collections::BTreeSet;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::constant::Kind;
use super::super::fail::{Fail, Res};
use super::super::model::script::{Made, Random, Script, Session, Setup};
use super::super::recall::Key;
use super::super::state::{Core, Switches};
use super::super::term::{Node, TermId};
use super::super::value::{Cell, DEEP, Scope, Shape, Val};
use super::step_cliff_test::folded;

const HEADS: &str = "(axiom A () Type) (axiom a0 () A) (axiom f () (-> A A A))\n\
     (axiom P () (-> A Type)) (axiom Q () (-> A A Type))\n";

fn tower(random: &mut Random, height: usize) -> String {
    let mut text = String::new();
    for at in 0..height {
        let mut older = || match random.below(at.wrapping_shr(1).saturating_add(1)) {
            0 => String::from("a0"),
            back => format!("v{}", back.saturating_sub(1).saturating_mul(2)),
        };
        let ty = match at & 3 {
            1 => format!("(P {})", older()),
            3 => format!("(Q (f {} {}) {})", older(), older(), older()),
            _ => String::from("A"),
        };
        text.extend(["(\\ (v", &format!("{at}"), " ", &ty, ") "]);
    }
    text.push_str("v0");
    text.push_str(&")".repeat(height));
    text
}

fn bodies(core: &Core<'_>) -> Vec<TermId> {
    let constants = core.library.constants.iter();
    let values = constants.filter_map(|constant| match constant.kind {
        Kind::Definition { value, .. } => Some(value),
        _ => None,
    });
    values.collect()
}

fn inside(
    script: &Script,
    switches: Switches,
    work: impl FnOnce(&mut Core<'_>) -> Made<()>,
) -> Made<()> {
    let setup = Setup {
        switches,
        ..Setup::PLAIN
    };
    let mut session = Session::open(script, setup).map_err(|e| format!("{e:?}"))?;
    session.enlist(script).map_err(|e| format!("{e:?}"))?;
    let mut out = Err(String::from("not entered"));
    let store = &mut session.own.store;
    let entered = session.checker.inside(store, |core| out = work(core));
    entered.map_err(|e| format!("{e:?}"))?;
    out
}

fn used(core: &Core<'_>, root: TermId) -> BTreeSet<u32> {
    let (mut free, mut seen) = (BTreeSet::new(), BTreeSet::new());
    let mut todo = Vec::from([(root, 0_u32)]);
    while let Some((term, depth)) = todo.pop() {
        if !seen.insert((term, depth)) {
            continue;
        }
        let inner = depth.saturating_add(1);
        match core.node(term) {
            Node::BVar(idx) => free.extend(idx.checked_sub(depth)),
            Node::App(a, b, _) => todo.extend([(a, depth), (b, depth)]),
            Node::Lam(a, b, _) | Node::Pi(a, b, _) => todo.extend([(a, depth), (b, inner)]),
            Node::Let(a, b, c) => todo.extend([(a, depth), (b, depth), (c, inner)]),
            Node::Proj { value, .. } => todo.push((value, depth)),
            _ => {}
        }
    }
    free
}

fn read(core: &Core<'_>, term: TermId, scope: &Scope) -> Vec<Val> {
    let free = used(core, term);
    free.iter().map(|&idx| core.heap.peek(scope, idx)).collect()
}

#[test]
fn a_reopened_far_closure_reads_what_its_scope_held() -> Made<()> {
    let mut random = Random::new(29);
    let (mut spread, mut moved, mut narrow) = (0_usize, 0_usize, 0_usize);
    for height in [20_usize, 31, 32, 33, 40, 64, 65, 96, 127, 128, 129, 140] {
        let mut text = String::from(HEADS);
        for at in 0..10 {
            let lam = tower(&mut random, height);
            writeln!(text, "(def l{at} () A {lam})").map_err(|e| format!("{e}"))?;
        }
        inside(&folded(&Script::parse(&text)?)?, Switches::ALL, |core| {
            let towers = bodies(core);
            let mut run = |core: &mut Core<'_>, root| -> Res<()> {
                let (mut term, mut scope) = (root, core.heap.scope(0)?);
                while let Node::Lam(ty, body, _) = core.node(term) {
                    let wanted = read(core, term, &scope);
                    for (term, shape) in [(term, Shape::Lam), (ty, Shape::Thunk)] {
                        let wanted = read(core, term, &scope);
                        let closure = core.heap.close(shape, term, &scope)?;
                        let (Cell::Lam { term: first, .. } | Cell::Thunk { term: first, .. }) =
                            core.heap.cell(closure)
                        else {
                            return Err(Fail::Invalid.into());
                        };
                        let opened = core.heap.opened(closure)?;
                        assert_eq!(read(core, first, &opened), wanted, "{height} {term:?}");
                        let again = core.heap.close(shape, first, &opened)?;
                        assert_eq!(read(core, first, &core.heap.opened(again)?), wanted);
                        let info = *core.heap.terms.get(term);
                        let deep = core.heap.terms.range(term, &info) > DEEP;
                        assert_eq!(core.heap.covers(term, &scope, closure), !deep);
                        let far = core.heap.terms.spread(term, &info).is_some();
                        spread += usize::from(far);
                        moved += usize::from(far && first != term);
                        let mut keys = [Key::EMPTY; 2];
                        let [own, other] = &mut keys;
                        core.heap.key(term, &scope, own)?;
                        core.heap.key(first, &opened, other)?;
                        narrow += usize::from(far && own.used != 0);
                        if far && own.used == other.used {
                            assert_eq!((own.words, own.cell), (other.words, other.cell));
                        }
                    }
                    let own = core.eval(ty, &scope)?;
                    let reach = core.heap.reach(term, &scope)?.max(core.heap.level(own));
                    for &value in &wanted {
                        assert!(core.heap.level(value).within(reach), "{height} {term:?}");
                    }
                    let local = core.heap.fresh(reach, own)?;
                    scope = core.heap.deepen(&scope, local)?;
                    term = body;
                }
                Ok(())
            };
            for root in towers {
                run(core, root).map_err(|e| format!("{height}: {e:?}"))?;
            }
            Ok(())
        })?;
    }
    assert!(
        spread > 1_000 && moved > 500 && narrow > 1_000,
        "{spread} {moved} {narrow}"
    );
    Ok(())
}

#[test]
fn only_the_first_stage_spreads_far_terms() -> Made<()> {
    let mut random = Random::new(31);
    let mut text = String::from(HEADS);
    for at in 0..4 {
        let lam = tower(&mut random, 60);
        writeln!(text, "(def l{at} () A {lam})").map_err(|e| format!("{e}"))?;
    }
    let script = folded(&Script::parse(&text)?)?;
    let prior = Switches(Switches::ALL.0 ^ (1 << 13));
    for (switches, wanted) in [(Switches::ALL, true), (prior, false)] {
        inside(&script, switches, |core| {
            let terms = (0..).map(TermId).zip(core.heap.terms.base());
            let far = terms.filter(|(_, info)| info.uses_far());
            let found: Vec<bool> = far
                .map(|(at, info)| core.heap.terms.spread(at, info).is_some())
                .collect();
            assert!(found.len() > 100 && found.iter().all(|&own| own == wanted));
            Ok(())
        })?;
    }
    Ok(())
}

#[test]
fn wide_far_applications_keep_their_own_arguments() -> Made<()> {
    const WIDTH: usize = 18;
    const HEIGHT: usize = 70;
    let mut random = Random::new(37);
    let mut text = String::from("(axiom A () Type) (axiom a0 () A)\n");
    let arrows = "A ".repeat(WIDTH + 1);
    writeln!(text, "(axiom w () (-> {arrows}))").map_err(|e| format!("{e}"))?;
    writeln!(text, "(axiom pair () (-> A A A))").map_err(|e| format!("{e}"))?;
    let mut body = String::from("v0");
    for _ in 0..120 {
        let mut uses: Vec<usize> = (HEIGHT - 8..HEIGHT).chain([0]).collect();
        while uses.len() < WIDTH {
            let next = random.below(HEIGHT - 31);
            if !uses.contains(&next) {
                uses.push(next);
            }
        }
        uses.sort_unstable();
        let args: Vec<String> = uses.iter().map(|at| format!("v{at}")).collect();
        body = format!("(pair {body} (w {}))", args.join(" "));
    }
    let mut binders = String::new();
    for at in 0..HEIGHT {
        write!(binders, "(\\ (v{at} A) ").map_err(|e| format!("{e}"))?;
    }
    let close = ")".repeat(HEIGHT);
    writeln!(text, "(def l () A {binders}{body}{close})").map_err(|e| format!("{e}"))?;
    let mut seen = 0_usize;
    inside(&folded(&Script::parse(&text)?)?, Switches::ALL, |core| {
        let mut run = || -> Res<()> {
            let Some(&root) = bodies(core).first() else {
                return Err(Fail::Invalid.into());
            };
            let (mut term, mut scope) = (root, core.heap.scope(0)?);
            while let Node::Lam(ty, body, _) = core.node(term) {
                let own = core.eval(ty, &scope)?;
                let reach = core.heap.reach(term, &scope)?.max(core.heap.level(own));
                let local = core.heap.fresh(reach, own)?;
                scope = core.heap.deepen(&scope, local)?;
                term = body;
            }
            while let Node::App(rest, wide, _) = core.node(term) {
                let Node::App(_, next, _) = core.node(rest) else {
                    break;
                };
                let (mut args, mut at) = (Vec::new(), wide);
                while let Node::App(f, x, _) = core.node(at) {
                    let Node::BVar(idx) = core.node(x) else {
                        break;
                    };
                    args.push(core.heap.peek(&scope, idx));
                    at = f;
                }
                for _ in 0..2 {
                    let value = core.eval(wide, &scope)?;
                    assert_eq!(core.heap.args(value), args, "{wide:?}");
                }
                seen += 1;
                term = next;
            }
            Ok(())
        };
        run().map_err(|e| format!("{e:?}"))
    })?;
    assert_eq!(seen, 120);
    Ok(())
}
