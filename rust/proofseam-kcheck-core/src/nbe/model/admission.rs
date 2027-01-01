use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::fail::Res;
use super::super::state::{Core, Switches};
use super::super::table::index;
use super::super::term::{Node, TermId};
use super::super::value::{Cell, Val};
use super::super::words::Word;
use super::super::{Entry, Verified};
use super::budgets::entry;
use super::script::{LIMITS, Made, Random, Script, Session, Setup, Shape};
use super::tapes::FAMILIES;
use super::{STYLES, library, on_stack, without};
use crate::check::KernelError;
use crate::env::ReducibilityHint;
use crate::expr::ExportNode;
use crate::level::{Level as Known, NameId};
use crate::limits::Limits;

fn single_binder_quote(core: &mut Core<'_>, at: Val) -> Res<TermId> {
    match core.heap.cell(at) {
        cell @ (Cell::Lam { .. } | Cell::Pi { .. } | Cell::PiOf(_)) => {
            let domain = core.domain(at)?;
            let local = core.open_with(&[at], domain)?;
            let body = core.codomain(at, local)?;
            let body = single_binder_quote(core, body)?;
            let body = core.abstracted(body, &[local.0])?;
            let ty = single_binder_quote(core, domain)?;
            if matches!(cell, Cell::Lam { .. }) {
                core.make(Node::Lam(ty, body))
            } else {
                core.make(Node::Pi(ty, body))
            }
        }
        _ => core.quote(at),
    }
}

fn assert_random_telescope_equivalence(
    core: &mut Core<'_>,
    vec_name: NameId,
    switches: Switches,
) -> Made<()> {
    let mut random = Random::new(0x282b_2000_u64.wrapping_add(u64::from(switches.0)));
    for len in [1_usize, 2, 15, 16, 17, 18, 32, 48] {
        core.reset();
        let nat = core
            .word_app(Word::Nat, &[])
            .map_err(|e| format!("{e:?}"))?;
        let vec_const = core.con(vec_name, &[]).map_err(|e| format!("{e:?}"))?;
        let outer_n = core.var(nat).map_err(|e| format!("{e:?}"))?;
        let outer_vec = core.app(vec_const, outer_n).map_err(|e| format!("{e:?}"))?;
        let mut kinds = Vec::with_capacity(len);
        let mut nat_positions = Vec::new();
        let mut domains = Vec::with_capacity(len);
        for idx in 0..len {
            let is_lam = random.below(2) == 0;
            kinds.push(is_lam);
            let choice = random.below(3);
            let domain = if choice == 0 || nat_positions.is_empty() {
                if random.below(2) == 0 {
                    nat_positions.push(idx);
                    nat
                } else {
                    outer_vec
                }
            } else if choice == 1 {
                outer_vec
            } else {
                let target = nat_positions
                    .get(random.below(nat_positions.len()))
                    .copied()
                    .unwrap_or(0);
                let dist = u32::try_from(idx.saturating_sub(target).saturating_sub(1)).unwrap_or(0);
                let bvar = core.make(Node::BVar(dist)).map_err(|e| format!("{e:?}"))?;
                core.app(vec_const, bvar).map_err(|e| format!("{e:?}"))?
            };
            domains.push(domain);
        }
        let mut term = if let Some(&target) = nat_positions.first() {
            let dist = u32::try_from(len.saturating_sub(target).saturating_sub(1)).unwrap_or(0);
            let bvar = core.make(Node::BVar(dist)).map_err(|e| format!("{e:?}"))?;
            core.app(vec_const, bvar).map_err(|e| format!("{e:?}"))?
        } else {
            outer_vec
        };
        for (&is_lam, &domain) in kinds.iter().zip(domains.iter()).rev() {
            term = core
                .make(if is_lam {
                    Node::Lam(domain, term)
                } else {
                    Node::Pi(domain, term)
                })
                .map_err(|e| format!("{e:?}"))?;
        }
        let val = core.open_term(term).map_err(|e| format!("{e:?}"))?;
        let batched = core.quote(val);
        let reference = single_binder_quote(core, val);
        assert_eq!(batched, Ok(term), "len={len} {switches:?}");
        assert_eq!(
            batched, reference,
            "single vs batched len={len} {switches:?}"
        );
    }
    Ok(())
}

fn assert_deep_closed_and_outer_telescopes(
    core: &mut Core<'_>,
    vec_name: NameId,
    switches: Switches,
    depth: usize,
) -> Made<()> {
    core.reset();
    let nat = core
        .word_app(Word::Nat, &[])
        .map_err(|e| format!("{e:?}"))?;
    let mut closed_term = nat;
    for _ in 0..depth {
        closed_term = core
            .make(Node::Pi(nat, closed_term))
            .map_err(|e| format!("{e:?}"))?;
    }
    let closed_val = core.open_term(closed_term).map_err(|e| format!("{e:?}"))?;
    let start = core.steps;
    let closed_quoted = core.quote(closed_val);
    let closed_steps = core.steps.saturating_sub(start);
    assert_eq!(closed_quoted, Ok(closed_term), "30k closed {switches:?}");
    assert!(
        closed_steps <= 600_000,
        "30k closed steps={closed_steps} {switches:?}"
    );

    core.reset();
    let nat = core
        .word_app(Word::Nat, &[])
        .map_err(|e| format!("{e:?}"))?;
    let vec_const = core.con(vec_name, &[]).map_err(|e| format!("{e:?}"))?;
    let outer_n = core.var(nat).map_err(|e| format!("{e:?}"))?;
    let outer_vec = core.app(vec_const, outer_n).map_err(|e| format!("{e:?}"))?;
    let mut open_outer_term = outer_vec;
    for _ in 0..depth {
        open_outer_term = core
            .make(Node::Pi(outer_vec, open_outer_term))
            .map_err(|e| format!("{e:?}"))?;
    }
    let open_outer_val = core
        .open_term(open_outer_term)
        .map_err(|e| format!("{e:?}"))?;
    let start = core.steps;
    let open_outer_quoted = core.quote(open_outer_val);
    let open_outer_steps = core.steps.saturating_sub(start);
    assert_eq!(
        open_outer_quoted,
        Ok(open_outer_term),
        "30k open-outer {switches:?}"
    );
    assert!(
        open_outer_steps <= 600_000,
        "30k open-outer steps={open_outer_steps} {switches:?}"
    );
    Ok(())
}

fn assert_deep_inner_telescope(
    core: &mut Core<'_>,
    vec_name: NameId,
    switches: Switches,
    depth: usize,
) -> Made<()> {
    core.reset();
    let nat = core
        .word_app(Word::Nat, &[])
        .map_err(|e| format!("{e:?}"))?;
    let vec_const = core.con(vec_name, &[]).map_err(|e| format!("{e:?}"))?;
    let last_dist = u32::try_from(depth.saturating_sub(1)).unwrap_or(0);
    let body_bvar = core
        .make(Node::BVar(last_dist))
        .map_err(|e| format!("{e:?}"))?;
    let mut open_inner_term = core
        .app(vec_const, body_bvar)
        .map_err(|e| format!("{e:?}"))?;
    for idx in (1..depth).rev() {
        let dist = u32::try_from(idx.saturating_sub(1)).unwrap_or(0);
        let bvar = core.make(Node::BVar(dist)).map_err(|e| format!("{e:?}"))?;
        let domain = core.app(vec_const, bvar).map_err(|e| format!("{e:?}"))?;
        open_inner_term = core
            .make(Node::Pi(domain, open_inner_term))
            .map_err(|e| format!("{e:?}"))?;
    }
    open_inner_term = core
        .make(Node::Pi(nat, open_inner_term))
        .map_err(|e| format!("{e:?}"))?;
    let open_inner_val = core
        .open_term(open_inner_term)
        .map_err(|e| format!("{e:?}"))?;
    let start = core.steps;
    let open_inner_quoted = core.quote(open_inner_val);
    let open_inner_steps = core.steps.saturating_sub(start);
    assert_eq!(
        open_inner_quoted,
        Ok(open_inner_term),
        "30k open-inner {switches:?}"
    );
    assert!(
        open_inner_steps <= 1_200_000,
        "30k open-inner steps={open_inner_steps} {switches:?}"
    );
    Ok(())
}

fn assert_bound_matches_single(
    core: &mut Core<'_>,
    vec_name: NameId,
    switches: Switches,
) -> Made<()> {
    core.reset();
    let nat = core
        .word_app(Word::Nat, &[])
        .map_err(|e| format!("{e:?}"))?;
    let vec_const = core.con(vec_name, &[]).map_err(|e| format!("{e:?}"))?;
    let bound_depth = 512_usize;
    let mut vars = Vec::with_capacity(bound_depth);
    let first = core.var(nat).map_err(|e| format!("{e:?}"))?;
    vars.push(first);
    let dep_dom = core.app(vec_const, first).map_err(|e| format!("{e:?}"))?;
    for idx in 1..bound_depth {
        let ty = if idx & 1 == 0 { nat } else { dep_dom };
        let next = core.var(ty).map_err(|e| format!("{e:?}"))?;
        vars.push(next);
    }
    let bound_batched = core.bound(&vars, dep_dom, false);
    let mut bound_single = dep_dom;
    for &var in vars.iter().rev() {
        let Node::FVar { id, .. } = core.node(var) else {
            return Err(String::from("expected fvar"));
        };
        let abstracted_body = core
            .abstracted(bound_single, &[id])
            .map_err(|e| format!("{e:?}"))?;
        let ty = core.var_type(var).map_err(|e| format!("{e:?}"))?;
        bound_single = core
            .make(Node::Pi(ty, abstracted_body))
            .map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(bound_batched, Ok(bound_single), "bound 512 {switches:?}");
    Ok(())
}

#[test]
fn deep_telescope_quoting_is_linear_and_matches_single_binder_abstraction() -> Made<()> {
    let script = Script::parse(FAMILIES)?;
    let limits = Limits {
        max_steps: 20_000_000,
        max_depth: 40_000,
        max_nodes: 1 << 22,
    };

    for switches in [Switches::ALL, without(8)] {
        let setup = Setup {
            switches,
            limits,
            ..Setup::PLAIN
        };
        let mut session = Session::open(&script, setup).map_err(|err| format!("{err:?}"))?;
        session.run(&script).map_err(|err| format!("{err:?}"))?;
        let vec_name = session.own.store.intern_name("Vec").ok_or("missing Vec")?;
        let own = &mut session.own.store;
        let mut outcome: Made<()> = Ok(());
        session
            .checker
            .inside(own, |core| {
                outcome = assert_random_telescope_equivalence(core, vec_name, switches)
                    .and_then(|()| {
                        assert_deep_closed_and_outer_telescopes(core, vec_name, switches, 30_000)
                    })
                    .and_then(|()| assert_deep_inner_telescope(core, vec_name, switches, 30_000))
                    .and_then(|()| assert_bound_matches_single(core, vec_name, switches));
            })
            .map_err(|err| format!("{err:?}"))?;
        outcome?;
    }
    Ok(())
}

fn enlisted(script: &Script, setup: Setup) -> Result<Session, KernelError> {
    let mut session = Session::open(script, setup)?;
    session.enlist(script)?;
    Ok(session)
}

fn sharing(script: &mut Script) {
    let mut first: Vec<u32> = Vec::new();
    for at in 0..script.shapes.len() {
        let (before, rest) = script.shapes.split_at_mut(at);
        let Some(shape) = rest.first_mut() else {
            continue;
        };
        if let Shape::App(a, b) | Shape::Lam(a, b) | Shape::Pi(a, b) = shape {
            for child in [a, b] {
                *child = first.get(index(*child)).copied().unwrap_or(*child);
            }
        }
        let known = before.iter().position(|own| own == shape);
        first.push(u32::try_from(known.unwrap_or(at)).unwrap_or(0));
    }
}

fn orchard(heights: &[usize]) -> Made<Script> {
    let mut text = String::new();
    for (tree, &height) in heights.iter().enumerate() {
        write!(
            text,
            "(axiom N{tree} () Type) (axiom R{tree} () Type) (axiom O{tree} () N{tree})
            (axiom l{tree} () (-> N{tree} N{tree})) (axiom r{tree} () (-> N{tree} N{tree}))
            (axiom leaf{tree} () (-> N{tree} R{tree})) (axiom node{tree} () (-> R{tree} R{tree} R{tree}))
            (axiom P{tree} () (-> R{tree} Prop))"
        )
        .map_err(|err| format!("{err}"))?;
        let far = format!(
            "(leaf{tree} {}p{})",
            format!("(l{tree} ").repeat(9),
            ")".repeat(9)
        );
        let goal = |name: &str| {
            let grow = format!("{name}{tree}x{height}");
            format!(
                "(P{tree} (node{tree} ({grow} O{tree} O{tree}) ({grow} (l{tree} O{tree}) O{tree})))"
            )
        };
        for name in ["a", "b"] {
            write!(
                text,
                "(def {name}{tree}x0 () (-> N{tree} N{tree} R{tree})
                (\\ (q N{tree}) (p N{tree}) (node{tree} (leaf{tree} q) (leaf{tree} p))))"
            )
            .map_err(|err| format!("{err}"))?;
            for (at, next) in (0..height).zip(1_usize..) {
                let grow = format!("{name}{tree}x{at} q");
                write!(
                    text,
                    "(def {name}{tree}x{next} () (-> N{tree} N{tree} R{tree})
                    (\\ (q N{tree}) (p N{tree}) (node{tree} (node{tree} {far} {far})
                    (node{tree} ({grow} (l{tree} p)) ({grow} (r{tree} p))))))"
                )
                .map_err(|err| format!("{err}"))?;
            }
        }
        write!(
            text,
            "(thm t{tree} () (-> {} {}) (\\ (h {}) h))",
            goal("a"),
            goal("b"),
            goal("a")
        )
        .map_err(|err| format!("{err}"))?;
    }
    Script::parse(&text)
}

#[test]
fn a_worker_spends_the_same_steps_whatever_it_checked_before() -> Made<()> {
    let mut script = orchard(&[3, 11, 8, 10])?;
    sharing(&mut script);
    let fail = |err: KernelError| format!("{err:?}");
    let work = move || {
        let plain = Setup {
            limits: Limits {
                max_steps: 1 << 30,
                max_depth: 1 << 15,
                ..LIMITS
            },
            ..Setup::PLAIN
        };
        let session = enlisted(&script, plain).map_err(fail)?;
        let batches = session.checker.batches(0, 5, u32::MAX);
        let store = &session.own.store;
        let mut costs = Vec::new();
        for batch in &batches {
            let mut fresh = session.checker.worker(store).map_err(fail)?;
            let alone = fresh.spent(batch.clone());
            costs.push(alone.iter().map(|(steps, _)| *steps).max().unwrap_or(0));
        }
        let mut heavy: Vec<_> = batches.iter().zip(costs).collect();
        heavy.retain(|&(_, most)| most >= 10_000);
        let mut edges = 0;
        for &(before, _) in &heavy {
            for &(target, most) in &heavy {
                let mut fresh = session.checker.worker(store).map_err(fail)?;
                let mut used = session.checker.worker(store).map_err(fail)?;
                used.verify(before.clone()).map_err(|(_, err)| fail(err))?;
                let alone = fresh.spent(target.clone());
                assert_eq!(used.spent(target.clone()), alone, "{before:?} {target:?}");
                for max_steps in [most - 1, most, most + 1] {
                    let limits = Limits {
                        max_steps,
                        ..plain.limits
                    };
                    let tight = enlisted(&script, Setup { limits, ..plain }).map_err(fail)?;
                    let store = &tight.own.store;
                    let mut used = tight.checker.worker(store).map_err(fail)?;
                    let _ = used.verify(before.clone());
                    let found = used.verify(target.clone()).map(|_| ());
                    let mut fresh = tight.checker.worker(store).map_err(fail)?;
                    assert_eq!(found, fresh.verify(target.clone()).map(|_| ()));
                    assert_eq!(found.is_ok(), max_steps >= most, "{target:?} {max_steps}");
                }
                edges += 1;
            }
        }
        assert!(edges >= 9, "{edges}");
        Ok(())
    };
    on_stack(1 << 29, work)?
}

#[test]
fn admission_never_rests_on_an_unchecked_item() -> Made<()> {
    let fail = |err: KernelError| format!("{err:?}");
    for bad in [
        "(thm bad () P (S 0))",
        "(thm bad () P bad)",
        "(def bad () P (S 0))",
        "(thm bad () P later)",
    ] {
        let text = format!("(axiom P () Prop) {bad} (thm good () P bad) (thm later () P good)");
        let script = Script::parse(&text)?;
        for speculative in 0..script.items.len() {
            let mut session = Session::open(&script, Setup::PLAIN).map_err(fail)?;
            let (first, rest) = script.items.split_at(speculative);
            for item in first {
                let item = session.own.declarations(item).ok_or("no item")?;
                let enlisted = session.checker.enlist(&mut session.own.store, &item);
                enlisted.map_err(fail)?;
            }
            assert_eq!(session.checker.checked(), 0);
            let mut refused = false;
            for (at, item) in (speculative..).zip(rest) {
                let found = session.admit(item);
                assert_eq!(
                    found.is_err(),
                    at >= 1,
                    "{bad} {speculative} {at} {found:?}"
                );
                refused |= found.is_err();
                assert!(!refused || session.checker.checked() <= 1);
            }
            assert!(refused);
        }
    }
    let script = Script::parse("(axiom P () Prop) (thm bad () P (S 0)) (axiom good () P)")?;
    let mut session = enlisted(&script, Setup::PLAIN).map_err(fail)?;
    let store = &mut session.own.store;
    let name = store.intern_name("entry").ok_or("no name")?;
    let names = ["P", "bad"].map(|name| store.intern_name(name));
    let levels = store.intern_levels(&[]).ok_or("no levels")?;
    let [Some(ty), Some(value)] =
        names.map(|name| store.push_export(ExportNode::Const(name?, levels)))
    else {
        return Err("no terms".into());
    };
    let entry = Entry {
        name,
        params: &[],
        ty,
        value,
        hints: None,
    };
    assert!(session.checker.admit_entry(store, &entry).is_err());
    Ok(())
}

#[test]
fn only_a_whole_prefix_verified_by_the_same_checker_is_confirmed() -> Made<()> {
    let fail = |err: KernelError| format!("{err:?}");
    let mut text = String::from("(axiom P () Prop) (axiom p0 () P)");
    for (at, next) in (0..11).zip(1..) {
        write!(text, "(thm p{next} () P p{at})").map_err(|err| format!("{err}"))?;
    }
    let script = Script::parse(&text)?;
    let mut random = Random::new(7);
    let (mut whole, mut partial) = (0, 0);
    for _ in 0..400 {
        let mut session = enlisted(&script, Setup::PLAIN).map_err(fail)?;
        let other = enlisted(&script, Setup::PLAIN).map_err(fail)?;
        let len = session.checker.len();
        let mut covered = alloc::vec![false; len];
        let mut worker = session.checker.worker(&session.own.store).map_err(fail)?;
        let mut stranger = other.checker.worker(&other.own.store).map_err(fail)?;
        let mut found = Vec::new();
        for _ in 0..random.below(9) {
            let start = random.below(len);
            let end = start + random.below(len - start) + 1;
            found.push(worker.verify(start..end).map_err(|(_, err)| fail(err))?);
            covered
                .iter_mut()
                .take(end)
                .skip(start)
                .for_each(|at| *at = true);
        }
        let foreign = random.below(4) == 0;
        if foreign {
            found.push(stranger.verify(0..len).map_err(|(_, err)| fail(err))?);
        }
        let complete = covered.iter().all(|&at| at);
        let prefix = covered.iter().take_while(|&&at| at).count();
        let confirmed = session.checker.confirm(found);
        assert!(session.checker.checked() <= prefix);
        if foreign {
            assert!(confirmed.is_err());
        } else {
            assert_eq!(confirmed.is_ok(), complete);
            assert_eq!(session.checker.checked(), prefix);
        }
        *if complete { &mut whole } else { &mut partial } += 1;
        assert!(worker_refuses(&other, len));
    }
    assert!(whole > 20 && partial > 20, "{whole} {partial}");
    Ok(())
}

fn worker_refuses(session: &Session, len: usize) -> bool {
    let worker = session.checker.worker(&session.own.store);
    worker.is_ok_and(|mut worker| worker.verify(0..len.saturating_add(1)).is_err())
}

#[test]
fn items_checked_in_any_order_never_see_a_later_one() -> Made<()> {
    let fail = |err: KernelError| format!("{err:?}");
    let mut random = Random::new(53);
    let (mut accepted, mut refused) = (0, 0);
    for _ in 0..300 {
        let count = 2 + random.below(9);
        let mut text = String::from("(axiom P () Prop) (axiom Q () (-> P Prop)) (axiom p0 () P)");
        for at in 1..count {
            let used = random.below(count);
            let same = format!("(-> (Q p{used}) (Q p{at}))");
            let end = if random.below(3) == 0 {
                format!("(thm q{at} () {same} (\\ (h (Q p{used})) h))")
            } else {
                String::new()
            };
            write!(text, "(def p{at} () P p{used}) {end}").map_err(|err| format!("{err}"))?;
        }
        let script = Script::parse(&text)?;
        let session = enlisted(&script, Setup::PLAIN).map_err(fail)?;
        let store = &session.own.store;
        let mut wanted = Vec::new();
        for at in 0..session.checker.len() {
            let mut fresh = session.checker.worker(store).map_err(fail)?;
            let found = fresh.verify(at..at + 1).is_ok();
            *if found { &mut accepted } else { &mut refused } += 1;
            wanted.push(found);
        }
        let mut worker = session.checker.worker(store).map_err(fail)?;
        let mut order: Vec<usize> = (0..wanted.len()).rev().collect();
        for _ in 0..random.below(20) {
            order.push(random.below(wanted.len()));
        }
        let found = worker.spent(order.iter().copied());
        for (&at, (_, found)) in order.iter().zip(&found) {
            assert_eq!(
                Some(&found.is_ok()),
                wanted.get(at),
                "{at} {order:?} {text}"
            );
        }
    }
    assert!(accepted > 300 && refused > 100, "{accepted} {refused}");
    Ok(())
}

#[test]
fn preparing_a_declaration_is_paid_for_at_every_length() -> Made<()> {
    for length in [1, 40, 700] {
        let nested = format!(
            "(def t () (S 1) (->{} (->{} Prop) Prop))",
            " Prop".repeat(length),
            " Prop".repeat(length)
        );
        let axiom = format!("(axiom t () (->{} Prop))", " Prop".repeat(length));
        let method = format!(
            "(def t () Prop {} Prop{})",
            "(\\ (x Prop) ".repeat(length.min(300)),
            ")".repeat(length.min(300))
        );
        for (text, size) in [(nested, 1), (axiom, length), (method, length.min(300))] {
            let script = Script::parse(&text)?;
            let most = u64::try_from(size).unwrap_or(0);
            for (max_steps, paid) in [(1, false), (most >> 1, false), (most * 8 + 64, true)] {
                let limits = Limits {
                    max_steps,
                    max_depth: 1 << 15,
                    ..LIMITS
                };
                let setup = Setup {
                    limits,
                    ..Setup::PLAIN
                };
                let found = enlisted(&script, setup).map(|_| ());
                if paid {
                    assert_eq!(found, Ok(()), "{length} {max_steps}");
                } else if size > 1 {
                    assert_eq!(
                        found,
                        Err(KernelError::StepLimitExceeded),
                        "{length} {max_steps}"
                    );
                }
            }
        }
    }
    Ok(())
}

#[test]
fn a_limit_met_while_certifying_is_reported_and_never_read_as_a_refutation() -> Made<()> {
    let script = library(STYLES[0])?;
    let words = |session: &Session| {
        let words = [
            Word::Add,
            Word::Sub,
            Word::Mul,
            Word::Beq,
            Word::Ble,
            Word::Div,
            Word::ModCore,
            Word::Mod,
            Word::Pow,
            Word::Gcd,
            Word::Land,
            Word::ShiftRight,
        ];
        words.map(|word| session.checker.certified(word))
    };
    let whole = enlisted(&script, Setup::PLAIN).map_err(|err| format!("{err:?}"))?;
    let whole = words(&whole);
    assert!(
        whole.iter().filter(|&&found| found).count() > 8,
        "{whole:?}"
    );
    let (mut limited, mut complete) = (0, 0);
    let steps = (4..18).flat_map(|bits| [1_u64 << bits, 3 << (bits - 1)]);
    let steps = steps.map(|max_steps| Limits {
        max_steps,
        ..LIMITS
    });
    let depths = (1..60).map(|max_depth| Limits {
        max_depth,
        ..LIMITS
    });
    for limits in steps.chain(depths) {
        let setup = Setup {
            limits,
            ..Setup::PLAIN
        };
        match enlisted(&script, setup) {
            Ok(session) => {
                assert_eq!(words(&session), whole, "{limits:?}");
                complete += 1;
            }
            Err(
                KernelError::StepLimitExceeded
                | KernelError::DepthLimitExceeded
                | KernelError::ArenaExhausted,
            ) => limited += 1,
            Err(other) => return Err(format!("{limits:?} {other:?}")),
        }
    }
    assert!(limited > 10 && complete > 5, "{limited} {complete}");
    Ok(())
}

#[test]
fn admission_spends_the_same_steps_over_kept_or_new_buffers() -> Made<()> {
    let mut scripts = Vec::from([orchard(&[2, 5])?]);
    for style in STYLES {
        scripts.push(library(style)?);
    }
    let (mut kept, mut refused) = (0, 0);
    for script in &scripts {
        for switches in [Switches::ALL, Switches::NONE, Switches(0x2a5)] {
            for max_steps in [LIMITS.max_steps, 3_000, 200] {
                let limits = Limits {
                    max_steps,
                    ..LIMITS
                };
                let setup = Setup {
                    switches,
                    limits,
                    ..Setup::PLAIN
                };
                let open = || Session::open(script, setup).map_err(|err| format!("{err:?}"));
                let (mut own, mut other) = (open()?, open()?);
                for item in &script.items {
                    kept += usize::from(other.checker.take_spare());
                    let found = own.admit(item);
                    assert_eq!(found, other.admit(item), "{switches:?} {max_steps}");
                    assert_eq!(own.checker.steps, other.checker.steps);
                    if found.is_err() {
                        refused += 1;
                        break;
                    }
                }
            }
        }
    }
    assert!(kept > 1_000 && refused > 5, "{kept} {refused}");
    Ok(())
}

fn uses(session: &mut Session, held: Vec<Verified>) -> Made<[Result<(), KernelError>; 7]> {
    let fail = |err: KernelError| format!("{err:?}");
    let store = &mut session.own.store;
    let zero = store.push_level(Known::Zero).ok_or("no level")?;
    let one = store.push_level(Known::Succ(zero)).ok_or("no level")?;
    let mut fresh = |text: &str| store.intern_name(text).ok_or("no name");
    let names = [fresh("u0")?, fresh("u1")?, fresh("u2")?, fresh("u3")?];
    let [value, ty] = [zero, one].map(|level| store.push_export(ExportNode::Sort(level)));
    let (value, ty) = (value.ok_or("no value")?, ty.ok_or("no type")?);
    let entries = [names[0], names[1]].map(|name| Entry {
        name,
        params: &[],
        ty,
        value,
        hints: Some(ReducibilityHint::Abbrev),
    });
    let whole = entry(store, names[2], zero.0).ok_or("no item")?;
    let later = entry(store, names[3], zero.0).ok_or("no item")?;
    let checker = &mut session.checker;
    let confirmed = checker.confirm(held);
    let nothing = checker.confirm(Vec::new());
    let worker = checker.worker(store).map(|_| ());
    let mut inspector = checker.inspector(store).map_err(fail)?;
    assert!(inspector.inspect(0..0).is_ok());
    Ok([
        confirmed,
        nothing,
        worker,
        checker.enlist_entry(store, &entries[0]),
        checker.admit_entry(store, &entries[1]),
        checker.enlist(store, &whole),
        checker.admit(store, &later),
    ])
}

const REFUSED: [Result<(), KernelError>; 7] = [const { Err(KernelError::InvalidExpr) }; 7];

fn holding(script: &Script) -> Made<(Session, Vec<Verified>)> {
    let fail = |err: KernelError| format!("{err:?}");
    let session = enlisted(script, Setup::PLAIN).map_err(fail)?;
    let mut worker = session.checker.worker(&session.own.store).map_err(fail)?;
    let held = worker.verify(0..session.checker.len());
    let held = Vec::from([held.map_err(|(_, err)| fail(err))?]);
    Ok((session, held))
}

#[test]
fn a_limit_met_while_certifying_leaves_nothing_to_verify_or_confirm() -> Made<()> {
    let fail = |err: KernelError| format!("{err:?}");
    let script = library(STYLES[0])?;
    let (mut stopped, mut sound) = (0, 0);
    let budgets = (5..18).flat_map(|bits| (16..32).map(move |part| part << (bits - 4)));
    for max_steps in budgets {
        let limits = Limits {
            max_steps,
            ..LIMITS
        };
        let setup = Setup {
            limits,
            ..Setup::PLAIN
        };
        let mut session = Session::open(&script, setup).map_err(fail)?;
        let mut held = Vec::new();
        for item in &script.items {
            let item = session.own.declarations(item).ok_or("no item")?;
            let before = session.checker.len();
            let store = &mut session.own.store;
            let found = session.checker.enlist(store, &item);
            assert_eq!(session.checker.failed(), found.is_err());
            let len = session.checker.len();
            if found.is_ok() {
                if before == 0 {
                    let mut worker = session.checker.worker(store).map_err(fail)?;
                    held.extend(worker.verify(0..len).ok());
                }
                continue;
            }
            if found == Err(KernelError::StepLimitExceeded) && len > before {
                let mut inspector = session.checker.inspector(store).map_err(fail)?;
                sound += usize::from(inspector.inspect(0..len).is_ok());
                stopped += 1;
                assert_eq!(uses(&mut session, held)?, REFUSED, "{max_steps}");
            }
            break;
        }
    }
    assert!(stopped > 10 && sound > 0, "{stopped} {sound}");
    Ok(())
}

#[test]
fn a_failed_checker_confirms_nothing_even_when_every_item_was_verified() -> Made<()> {
    let fail = |err: KernelError| format!("{err:?}");
    let script = Script::parse("(axiom P () Prop) (axiom p () P) (thm q () P p)")?;
    let empty = Script::parse("")?;
    for script in [&script, &empty] {
        let (mut session, held) = holding(script)?;
        assert_eq!(uses(&mut session, held)?, [const { Ok(()) }; 7]);
        for fault in 0..4 {
            let (mut session, held) = holding(script)?;
            let len = session.checker.len();
            let mut other = Session::open(script, Setup::PLAIN).map_err(fail)?;
            let store = &mut session.own.store;
            let zero = store.push_level(Known::Zero).ok_or("no level")?;
            let name = store.intern_name("twice").ok_or("no name")?;
            let sort = store.push_export(ExportNode::Sort(zero)).ok_or("no term")?;
            let unknown = Entry {
                name: NameId(u32::MAX),
                params: &[],
                ty: sort,
                value: sort,
                hints: None,
            };
            let item = entry(store, name, zero.0).ok_or("no item")?;
            let twice = [item.as_slice(), &item].concat();
            let checker = &mut session.checker;
            let found = match fault {
                0 => checker.enlist_entry(store, &unknown),
                1 => checker.admit_entry(store, &unknown),
                2 => checker.enlist(&mut other.own.store, &[]),
                _ => checker.enlist(store, &twice),
            };
            assert!(found.is_err() && checker.failed(), "{fault}");
            assert!(checker.len() == len || fault == 3, "{fault}");
            assert_eq!(uses(&mut session, held)?, REFUSED, "{fault}");
            assert_eq!(session.checker.checked(), 0);
        }
    }
    Ok(())
}
