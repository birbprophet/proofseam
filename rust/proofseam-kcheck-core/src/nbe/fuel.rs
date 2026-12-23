use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use super::fail::Res;
use super::primitive::{nat_equal, proof_argument};
use super::state::{Core, Word};
use super::term::{Node, TermId};

struct Loop {
    head: TermId,
    fixed: Vec<TermId>,
    pair: TermId,
}

pub(super) fn fuel_equations(core: &mut Core, word: Word, value: TermId) -> Res<bool> {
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

fn bit_step(
    core: &mut Core,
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
    let mut open = core.reduce(step)?;
    for (number, var) in [(sx, p), (sy, q)] {
        let target = core.word_app(Word::Mod, &[number, two])?;
        open = replace(core, open, &mut BTreeMap::new(), &mut |core, term| {
            let (_, args) = core.unwind(term);
            if args.len() < 2 || args.get(args.len().wrapping_sub(2)) != Some(&number) {
                return Ok(None);
            }
            Ok(core.equal(term, target)?.then_some(var))
        })?;
    }
    let mut inner = None;
    let enters = |core: &Core, term: TermId| {
        let (head, args) = core.unwind(term);
        head == found.head && args.len() == 6 && args.get(3) == Some(&k)
    };
    replace(core, open, &mut BTreeMap::new(), &mut |core, term| {
        if inner.is_some() {
            return Ok(None);
        }
        if enters(core, term) {
            inner = Some((term, term));
            return Ok(None);
        }
        let (head, args) = core.unwind(term);
        if args.len() == 2 && matches!(core.node(head), Node::Lam(..)) {
            let reduced = core.reduce(term)?;
            if enters(core, reduced) {
                inner = Some((term, reduced));
            }
        }
        Ok(None)
    })?;
    let Some((inner, reduced)) = inner else {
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

fn find_loop(
    core: &mut Core,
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

fn supplies(core: &mut Core, fuel: TermId, wanted: TermId) -> Res<bool> {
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
    let open = replace(core, gated, &mut BTreeMap::new(), &mut |_, term| {
        Ok((term == test).then_some(z))
    })?;
    let open = core.bound(&[z], open, true)?;
    let yes = core.word_app(Word::True, &[])?;
    let passed = core.app(open, yes)?;
    nat_equal(core, passed, n)
}

fn enter_loop(core: &mut Core, found: &Loop, fuel: TermId, a: TermId, b: TermId) -> Res<TermId> {
    let partial = core.apps(found.head, &found.fixed)?;
    let pair = core.apps(found.pair, &[a, b])?;
    let partial = core.apps(partial, &[fuel, pair])?;
    let bound = proof_argument(core, partial)?;
    core.app(partial, bound)
}

fn continues(
    core: &mut Core,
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

fn depends(core: &mut Core, term: TermId, vars: &[TermId]) -> Res<bool> {
    let mut found = false;
    replace(core, term, &mut BTreeMap::new(), &mut |_, at| {
        found |= vars.contains(&at);
        Ok(None)
    })?;
    Ok(found)
}

fn replace(
    core: &mut Core,
    term: TermId,
    memo: &mut BTreeMap<TermId, TermId>,
    test: &mut dyn FnMut(&mut Core, TermId) -> Res<Option<TermId>>,
) -> Res<TermId> {
    if let Some(&known) = memo.get(&term) {
        return Ok(known);
    }
    core.tick()?;
    core.enter()?;
    let replaced = if core.heap.terms.get(term).closed() {
        test(core, term)?
    } else {
        None
    };
    let result = if let Some(result) = replaced {
        result
    } else {
        let node = match core.node(term) {
            Node::App(a, b) => {
                Node::App(replace(core, a, memo, test)?, replace(core, b, memo, test)?)
            }
            Node::Lam(a, b) => {
                Node::Lam(replace(core, a, memo, test)?, replace(core, b, memo, test)?)
            }
            Node::Pi(a, b) => {
                Node::Pi(replace(core, a, memo, test)?, replace(core, b, memo, test)?)
            }
            Node::Let(a, b, c) => Node::Let(
                replace(core, a, memo, test)?,
                replace(core, b, memo, test)?,
                replace(core, c, memo, test)?,
            ),
            Node::Proj { name, idx, value } => Node::Proj {
                name,
                idx,
                value: replace(core, value, memo, test)?,
            },
            node => node,
        };
        core.make(node)?
    };
    core.leave();
    memo.insert(term, result);
    Ok(result)
}
