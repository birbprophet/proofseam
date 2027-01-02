use alloc::vec::Vec;

use super::fail::Res;
use super::primitive::{nat_equal, proof_argument};
use super::state::Core;
use super::table::{Memo, pair, split};
use super::term::{Node, Reach, TermId};
use super::words::Word;

const FUEL_MEMO_LIMIT: usize = 1 << 17;

pub(super) struct Loop {
    head: TermId,
    fixed: Vec<TermId>,
    pair: TermId,
}

pub(super) fn fuel_equations(core: &mut Core<'_>, word: Word, value: TermId) -> Res<bool> {
    let nat = core.word_app(Word::Nat, &[])?;
    let (x, y, k) = (core.var(nat)?, core.var(nat)?, core.var(nat)?);
    let zero = core.word_app(Word::Zero, &[])?;
    let sx = core.word_app(Word::Succ, &[x])?;
    let sk = core.word_app(Word::Succ, &[k])?;
    let Some(found) = find_loop(core, value, x, y, sx)? else {
        return Ok(false);
    };
    let empty = enter_loop(core, &found, sk, zero, y)?;
    let and = word == Word::Land;
    if !nat_equal(core, empty, if and { zero } else { y })? {
        return Ok(false);
    }
    if word == Word::Gcd {
        let step = enter_loop(core, &found, sk, sx, y)?;
        let step = core.reduce(step)?;
        let rest = core.word_app(Word::Mod, &[y, sx])?;
        return continues(core, &found, step, k, rest, sx);
    }
    let single = enter_loop(core, &found, sk, sx, zero)?;
    if !nat_equal(core, single, if and { zero } else { sx })? {
        return Ok(false);
    }
    let sy = core.word_app(Word::Succ, &[y])?;
    let step = enter_loop(core, &found, sk, sx, sy)?;
    bit_step(core, word, &found, step, k, sx, sy)
}

pub(super) fn bit_step(
    core: &mut Core<'_>,
    word: Word,
    found: &Loop,
    step: TermId,
    k: TermId,
    sx: TermId,
    sy: TermId,
) -> Res<bool> {
    let nat = core.word_app(Word::Nat, &[])?;
    let zero = core.word_app(Word::Zero, &[])?;
    let one = core.word_app(Word::Succ, &[zero])?;
    let two = core.word_app(Word::Succ, &[one])?;
    let (p, q) = (core.var(nat)?, core.var(nat)?);
    let open = core.reduce(step)?;
    let target_x = core.word_app(Word::Mod, &[sx, two])?;
    let target_y = core.word_app(Word::Mod, &[sy, two])?;
    let min_level = core.heap.terms.level(sx).either(core.heap.terms.level(sy));
    let mut memo = Memo::new(FUEL_MEMO_LIMIT, true);
    let open = replace(core, open, min_level, &mut memo, &mut |core, term| {
        let Node::App(prev, _, _) = core.node(term) else {
            return Ok(None);
        };
        let Node::App(_, arg, _) = core.node(prev) else {
            return Ok(None);
        };
        if arg == sx {
            return Ok(core.equal(term, target_x)?.then_some(p));
        }
        if arg == sy {
            return Ok(core.equal(term, target_y)?.then_some(q));
        }
        Ok(None)
    })?;
    let k_level = core.heap.terms.level(k);
    memo.clear();
    let Some((inner, reduced)) = find_inner(core, open, found.head, k, k_level, &mut memo)? else {
        return Ok(false);
    };
    let left = core.word_app(Word::Div, &[sx, two])?;
    let right = core.word_app(Word::Div, &[sy, two])?;
    if depends(core, inner, &[p, q])? || !continues(core, found, reduced, k, left, right)? {
        return Ok(false);
    }
    let open = core.bound(&[p, q], open, true)?;
    for (a, b) in [(false, false), (false, true), (true, false), (true, true)] {
        let bit = match word {
            Word::Land => a && b,
            Word::Lor => a || b,
            _ => a != b,
        };
        let digits = [if a { one } else { zero }, if b { one } else { zero }];
        let actual = core.apps(open, &digits)?;
        let mut expected = core.word_app(Word::Add, &[inner, inner])?;
        if bit {
            expected = core.word_app(Word::Succ, &[expected])?;
        }
        if !nat_equal(core, actual, expected)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn is_loop_entry(core: &Core<'_>, term: TermId, expected_head: TermId, expected_k: TermId) -> bool {
    let Node::App(f5, _, _) = core.node(term) else {
        return false;
    };
    let Node::App(f4, _, _) = core.node(f5) else {
        return false;
    };
    let Node::App(f3, arg3, _) = core.node(f4) else {
        return false;
    };
    if arg3 != expected_k {
        return false;
    }
    let Node::App(f2, _, _) = core.node(f3) else {
        return false;
    };
    let Node::App(f1, _, _) = core.node(f2) else {
        return false;
    };
    let Node::App(head, _, _) = core.node(f1) else {
        return false;
    };
    head == expected_head
}

fn is_binary_lam_app(core: &Core<'_>, term: TermId) -> bool {
    matches!(
        core.node(term),
        Node::App(f1, _, _)
            if matches!(core.node(f1), Node::App(head, _, _) if matches!(core.node(head), Node::Lam(..)))
    )
}

fn find_inner(
    core: &mut Core<'_>,
    term: TermId,
    head: TermId,
    k: TermId,
    min_level: Reach,
    seen: &mut Memo,
) -> Res<Option<(TermId, TermId)>> {
    let key = pair(1, term.0);
    if seen.get(key).is_some() {
        return Ok(None);
    }
    core.tick()?;
    core.enter()?;
    seen.set(key, 1);
    let info = *core.heap.terms.get(term);
    if core.heap.terms.level(term).misses(min_level) {
        core.leave();
        return Ok(None);
    }
    if info.closed() {
        if is_loop_entry(core, term, head, k) {
            core.leave();
            return Ok(Some((term, term)));
        }
        if is_binary_lam_app(core, term) {
            let reduced = core.reduce(term)?;
            if is_loop_entry(core, reduced, head, k) {
                core.leave();
                return Ok(Some((term, reduced)));
            }
        }
    }
    let found = match info.node() {
        Node::App(a, b, _) | Node::Lam(a, b, _) | Node::Pi(a, b, _) => {
            match find_inner(core, a, head, k, min_level, seen)? {
                Some(hit) => Some(hit),
                None => find_inner(core, b, head, k, min_level, seen)?,
            }
        }
        Node::Let(a, b, c) => match find_inner(core, a, head, k, min_level, seen)? {
            Some(hit) => Some(hit),
            None => match find_inner(core, b, head, k, min_level, seen)? {
                Some(hit) => Some(hit),
                None => find_inner(core, c, head, k, min_level, seen)?,
            },
        },
        Node::Proj { value, .. } => find_inner(core, value, head, k, min_level, seen)?,
        _ => None,
    };
    core.leave();
    Ok(found)
}

pub(super) fn find_loop(
    core: &mut Core<'_>,
    value: TermId,
    x: TermId,
    y: TermId,
    sx: TermId,
) -> Res<Option<Loop>> {
    let applied = core.apps(value, &[x, y])?;
    let stuck = core.reduce(applied)?;
    let (head, args) = core.unwind(stuck);
    let recursor =
        matches!(core.node(head), Node::Const { name, .. } if core.is(name, Word::NatRec));
    let [motive, base, step, fuel, pair, _] = args.as_slice() else {
        return Ok(None);
    };
    if !recursor {
        return Ok(None);
    }
    let fixed = Vec::from([*motive, *base, *step]);
    for &part in &fixed {
        if depends(core, part, &[x, y])? {
            return Ok(None);
        }
    }
    if !supplies(core, *fuel, sx)? {
        return Ok(None);
    }
    let pair = core.bound(&[x, y], *pair, true)?;
    Ok(Some(Loop { head, fixed, pair }))
}

fn supplies(core: &mut Core<'_>, fuel: TermId, wanted: TermId) -> Res<bool> {
    if nat_equal(core, fuel, wanted)? {
        return Ok(true);
    }
    let (gate, args) = core.unwind(fuel);
    let [inner] = args.as_slice() else {
        return Ok(false);
    };
    if !nat_equal(core, *inner, wanted)? {
        return Ok(false);
    }
    let nat = core.word_app(Word::Nat, &[])?;
    let bool_ty = core.word_app(Word::Bool, &[])?;
    let (n, z) = (core.var(nat)?, core.var(bool_ty)?);
    let gated = core.app(gate, n)?;
    let gated = core.reduce(gated)?;
    let test = core.word_app(Word::Beq, &[n, n])?;
    let min_level = core.heap.terms.level(test);
    let mut memo = Memo::new(FUEL_MEMO_LIMIT, true);
    let open = replace(core, gated, min_level, &mut memo, &mut |_, term| {
        Ok((term == test).then_some(z))
    })?;
    let open = core.bound(&[z], open, true)?;
    let yes = core.word_app(Word::True, &[])?;
    let passed = core.app(open, yes)?;
    nat_equal(core, passed, n)
}

pub(super) fn enter_loop(
    core: &mut Core<'_>,
    found: &Loop,
    fuel: TermId,
    a: TermId,
    b: TermId,
) -> Res<TermId> {
    let partial = core.apps(found.head, &found.fixed)?;
    let pair = core.apps(found.pair, &[a, b])?;
    let partial = core.apps(partial, &[fuel, pair])?;
    let bound = proof_argument(core, partial)?;
    core.app(partial, bound)
}

fn continues(
    core: &mut Core<'_>,
    found: &Loop,
    term: TermId,
    fuel: TermId,
    a: TermId,
    b: TermId,
) -> Res<bool> {
    let (head, args) = core.unwind(term);
    let [motive, base, step, left, pair, _] = args.as_slice() else {
        return Ok(false);
    };
    if head != found.head || *left != fuel {
        return Ok(false);
    }
    for (&own, &other) in found.fixed.iter().zip([motive, base, step]) {
        if !core.equal(own, other)? {
            return Ok(false);
        }
    }
    let expected = core.apps(found.pair, &[a, b])?;
    let ty = core.type_of(*pair)?;
    let other = core.type_of(expected)?;
    Ok(core.equal(ty, other)? && core.equal(*pair, expected)?)
}

pub(super) fn depends(core: &mut Core<'_>, term: TermId, vars: &[TermId]) -> Res<bool> {
    let Some(min_level) = core.heap.sought(vars) else {
        core.tick()?;
        core.enter()?;
        core.leave();
        return Ok(false);
    };
    if core.heap.terms.level(term).misses(min_level) {
        core.tick()?;
        core.enter()?;
        core.leave();
        return Ok(false);
    }
    depends_at(
        core,
        term,
        vars,
        min_level,
        &mut Memo::new(FUEL_MEMO_LIMIT, true),
    )
}

fn depends_at(
    core: &mut Core<'_>,
    term: TermId,
    vars: &[TermId],
    min_level: Reach,
    seen: &mut Memo,
) -> Res<bool> {
    let key = pair(1, term.0);
    if seen.get(key).is_some() {
        return Ok(false);
    }
    core.tick()?;
    core.enter()?;
    let info = *core.heap.terms.get(term);
    if core.heap.terms.level(term).misses(min_level) {
        core.leave();
        seen.set(key, 1);
        return Ok(false);
    }
    if vars.contains(&term) {
        core.leave();
        return Ok(true);
    }
    seen.set(key, 1);
    let found = match info.node() {
        Node::App(a, b, _) | Node::Lam(a, b, _) | Node::Pi(a, b, _) => {
            depends_at(core, a, vars, min_level, seen)?
                || depends_at(core, b, vars, min_level, seen)?
        }
        Node::Let(a, b, c) => {
            depends_at(core, a, vars, min_level, seen)?
                || depends_at(core, b, vars, min_level, seen)?
                || depends_at(core, c, vars, min_level, seen)?
        }
        Node::Proj { value, .. } => depends_at(core, value, vars, min_level, seen)?,
        _ => false,
    };
    core.leave();
    Ok(found)
}

fn replace(
    core: &mut Core<'_>,
    term: TermId,
    min_level: Reach,
    memo: &mut Memo,
    test: &mut dyn FnMut(&mut Core<'_>, TermId) -> Res<Option<TermId>>,
) -> Res<TermId> {
    let key = pair(1, term.0);
    if let Some(known) = memo.get(key) {
        return Ok(TermId(split(known).1));
    }
    core.tick()?;
    core.enter()?;
    let info = *core.heap.terms.get(term);
    if core.heap.terms.level(term).misses(min_level) {
        core.leave();
        memo.set(key, pair(0, term.0));
        return Ok(term);
    }
    let replaced = if info.closed() {
        test(core, term)?
    } else {
        None
    };
    let result = if let Some(result) = replaced {
        result
    } else {
        match info.node() {
            Node::App(a, b, _) => {
                let a2 = replace(core, a, min_level, memo, test)?;
                let b2 = replace(core, b, min_level, memo, test)?;
                if !term.is_base() && a2 == a && b2 == b {
                    term
                } else {
                    core.heap.terms.app(a2, b2)?
                }
            }
            Node::Lam(a, b, _) => {
                let a2 = replace(core, a, min_level, memo, test)?;
                let b2 = replace(core, b, min_level, memo, test)?;
                if !term.is_base() && a2 == a && b2 == b {
                    term
                } else {
                    core.make(Node::lam(a2, b2))?
                }
            }
            Node::Pi(a, b, _) => {
                let a2 = replace(core, a, min_level, memo, test)?;
                let b2 = replace(core, b, min_level, memo, test)?;
                if !term.is_base() && a2 == a && b2 == b {
                    term
                } else {
                    core.make(Node::pi(a2, b2))?
                }
            }
            Node::Let(a, b, c) => {
                let a2 = replace(core, a, min_level, memo, test)?;
                let b2 = replace(core, b, min_level, memo, test)?;
                let c2 = replace(core, c, min_level, memo, test)?;
                if !term.is_base() && a2 == a && b2 == b && c2 == c {
                    term
                } else {
                    core.make(Node::Let(a2, b2, c2))?
                }
            }
            Node::Proj { name, idx, value } => {
                let next_val = replace(core, value, min_level, memo, test)?;
                if !term.is_base() && next_val == value {
                    term
                } else {
                    core.make(Node::Proj {
                        name,
                        idx,
                        value: next_val,
                    })?
                }
            }
            node => {
                if term.is_base() {
                    core.make(node)?
                } else {
                    term
                }
            }
        }
    };
    core.leave();
    memo.set(key, pair(0, result.0));
    Ok(result)
}
