use super::decl::Header;
use super::fail::{Fail, Res};
use super::fuel::fuel_equations;
use super::state::{Core, Native, Word};
use super::term::{Node, TermId};

pub(super) fn certify_native(
    core: &mut Core,
    header: &Header,
    value: TermId,
) -> Option<(Word, Option<Native>)> {
    let (word, native) = [
        (Word::Add, Some(Native::Add)),
        (Word::Sub, Some(Native::Sub)),
        (Word::Mul, Some(Native::Mul)),
        (Word::Beq, Some(Native::Beq)),
        (Word::Ble, Some(Native::Ble)),
        (Word::Div, Some(Native::Div)),
        (Word::ModCore, None),
        (Word::Mod, Some(Native::Mod)),
        (Word::Pow, Some(Native::Pow)),
        (Word::Gcd, Some(Native::Gcd)),
        (Word::Land, Some(Native::Land)),
        (Word::Lor, Some(Native::Lor)),
        (Word::Xor, Some(Native::Xor)),
        (Word::ShiftLeft, Some(Native::ShiftLeft)),
        (Word::ShiftRight, Some(Native::ShiftRight)),
    ]
    .into_iter()
    .find(|(word, _)| core.is(header.name, *word))?;
    core.reset();
    match satisfies(core, word, header, value) {
        Ok(true) => Some((word, native)),
        Ok(false) => None,
        Err(_) => {
            core.reset();
            None
        }
    }
}

fn satisfies(core: &mut Core, word: Word, header: &Header, value: TermId) -> Res<bool> {
    if !core.certified(Word::Nat) || !header.params.is_empty() {
        return Ok(false);
    }
    let nat = core.word_app(Word::Nat, &[])?;
    let result = if matches!(word, Word::Beq | Word::Ble) {
        if !core.certified(Word::Bool) {
            return Ok(false);
        }
        core.word_app(Word::Bool, &[])?
    } else {
        nat
    };
    let value = core.imported(value)?;
    let mut ty = core.imported(header.ty)?;
    for _ in 0..2 {
        let Node::Pi(domain, body) = core.node(ty) else {
            return Ok(false);
        };
        if domain != nat {
            return Ok(false);
        }
        ty = body;
    }
    if ty != result {
        return Ok(false);
    }
    let x = core.var(nat)?;
    let y = core.var(nat)?;
    let zero = core.word_app(Word::Zero, &[])?;
    let sx = core.word_app(Word::Succ, &[x])?;
    let sy = core.word_app(Word::Succ, &[y])?;
    let xy = core.apps(value, &[x, y])?;
    match word {
        Word::Add => {
            let step = core.word_app(Word::Succ, &[xy])?;
            Ok(equation(core, value, x, zero, x)? && equation(core, value, x, sy, step)?)
        }
        Word::Mul if core.certified(Word::Add) => {
            let step = core.word_app(Word::Add, &[xy, x])?;
            Ok(equation(core, value, x, zero, zero)? && equation(core, value, x, sy, step)?)
        }
        Word::Sub => {
            let low = core.word_app(Word::Pred, &[zero])?;
            let high = core.word_app(Word::Pred, &[sx])?;
            if !nat_equal(core, low, zero)? || !nat_equal(core, high, x)? {
                return Ok(false);
            }
            let step = core.word_app(Word::Pred, &[xy])?;
            Ok(equation(core, value, x, zero, x)? && equation(core, value, x, sy, step)?)
        }
        Word::Beq | Word::Ble => {
            let yes = core.word_app(Word::True, &[])?;
            let no = core.word_app(Word::False, &[])?;
            let below = if word == Word::Ble { yes } else { no };
            Ok(equation(core, value, zero, zero, yes)?
                && equation(core, value, zero, sy, below)?
                && equation(core, value, sx, zero, no)?
                && equation(core, value, sx, sy, xy)?)
        }
        Word::Div | Word::ModCore if core.certified(Word::Ble) && core.certified(Word::Sub) => {
            division(core, word, xy, x, y, zero)
        }
        Word::Mod if core.certified(Word::ModCore) => {
            let body = core.apps(value, &[sx, y])?;
            let direct = core.word_app(Word::ModCore, &[sx, y])?;
            let (_, yes) = branches(core, body, y, sx, sx)?;
            Ok(equation(core, value, zero, y, zero)? && nat_equal(core, yes, direct)?)
        }
        Word::Gcd | Word::Land | Word::Lor | Word::Xor
            if [Word::Add, Word::Beq, Word::Div, Word::Mod]
                .into_iter()
                .all(|word| core.certified(word)) =>
        {
            fuel_equations(core, word, value)
        }
        Word::Pow | Word::ShiftLeft | Word::ShiftRight => {
            let operation = if word == Word::ShiftRight {
                Word::Div
            } else {
                Word::Mul
            };
            if !core.certified(operation) {
                return Ok(false);
            }
            let one = core.word_app(Word::Succ, &[zero])?;
            let two = core.word_app(Word::Succ, &[one])?;
            let (base, step) = match word {
                Word::Pow => (one, core.word_app(operation, &[xy, x])?),
                Word::ShiftRight => (x, core.word_app(operation, &[xy, two])?),
                _ => {
                    let doubled = core.word_app(operation, &[two, x])?;
                    (x, core.apps(value, &[doubled, y])?)
                }
            };
            Ok(equation(core, value, x, zero, base)? && equation(core, value, x, sy, step)?)
        }
        _ => Ok(false),
    }
}

fn equation(core: &mut Core, value: TermId, x: TermId, y: TermId, expected: TermId) -> Res<bool> {
    let actual = core.apps(value, &[x, y])?;
    core.equal(actual, expected)
}

pub(super) fn nat_equal(core: &mut Core, a: TermId, b: TermId) -> Res<bool> {
    let nat = core.word_app(Word::Nat, &[])?;
    let left = core.type_of(a)?;
    let right = core.type_of(b)?;
    Ok(core.equal(left, nat)? && core.equal(right, nat)? && core.equal(a, b)?)
}

pub(super) fn proof_argument(core: &mut Core, function: TermId) -> Res<TermId> {
    let ty = core.type_of(function)?;
    let ty = core.reduce(ty)?;
    let Node::Pi(domain, _) = core.node(ty) else {
        return Err(Fail::Invalid.into());
    };
    let at = core.open_term(domain)?;
    if !core.is_prop(at)? {
        return Err(Fail::Invalid.into());
    }
    core.var(domain)
}

fn branches(
    core: &mut Core,
    body: TermId,
    x: TermId,
    y: TermId,
    otherwise: TermId,
) -> Res<(TermId, TermId)> {
    let ty = core.type_of(body)?;
    let nat = core.word_app(Word::Nat, &[])?;
    if !core.equal(ty, nat)? {
        return Err(Fail::Invalid.into());
    }
    let reduced = core.reduce(body)?;
    let (head, args) = core.unwind(reduced);
    let expected = core.word_app(Word::Ble, &[x, y])?;
    let (refuted, shown) = if is_head(core, head, Word::DecidableRec) {
        let [.., decision] = args.as_slice() else {
            return Err(Fail::Invalid.into());
        };
        let no = settled(core, *decision, expected, false)?;
        let yes = settled(core, *decision, expected, true)?;
        if !decided(core, no, Word::IsFalse) || !decided(core, yes, Word::IsTrue) {
            return Err(Fail::Invalid.into());
        }
        (
            chosen(core, reduced, Word::IsFalse)?,
            chosen(core, reduced, Word::IsTrue)?,
        )
    } else {
        let [_, no, yes, test, _] = args.as_slice() else {
            return Err(Fail::Invalid.into());
        };
        let one = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
        let rec = core.con(core.word(Word::BoolRec), &[one])?;
        if head != rec || !core.equal(*test, expected)? {
            return Err(Fail::Invalid.into());
        }
        let refuted = proof_argument(core, *no)?;
        let shown = proof_argument(core, *yes)?;
        (
            (refuted, core.app(*no, refuted)?),
            (shown, core.app(*yes, shown)?),
        )
    };
    if !nat_equal(core, refuted.1, otherwise)? {
        return Err(Fail::Invalid.into());
    }
    Ok(shown)
}

fn is_head(core: &Core, head: TermId, word: Word) -> bool {
    matches!(core.node(head), Node::Const { name, .. } if core.is(name, word))
}

fn decided(core: &Core, term: TermId, word: Word) -> bool {
    is_head(core, core.unwind(term).0, word)
}

fn chosen(core: &mut Core, stuck: TermId, word: Word) -> Res<(TermId, TermId)> {
    let (head, args) = core.unwind(stuck);
    let &[claim, motive, no, yes, _] = args.as_slice() else {
        return Err(Fail::Invalid.into());
    };
    let made = core.word_app(word, &[claim])?;
    let proof = proof_argument(core, made)?;
    let decision = core.app(made, proof)?;
    let value = core.apps(head, &[claim, motive, no, yes, decision])?;
    Ok((proof, value))
}

fn settled(core: &mut Core, term: TermId, test: TermId, holds: bool) -> Res<TermId> {
    let mut term = term;
    loop {
        core.tick()?;
        term = core.reduce(term)?;
        let (head, args) = core.unwind(term);
        if is_head(core, head, Word::BoolRec) {
            let [_, no, yes, own, rest @ ..] = args.as_slice() else {
                return Ok(term);
            };
            if !core.equal(*own, test)? {
                return Ok(term);
            }
            term = if holds { *yes } else { *no };
            for _ in rest {
                let proof = proof_argument(core, term)?;
                term = core.app(term, proof)?;
            }
        } else if is_head(core, head, Word::DecidableRec) {
            let Some(&inner) = args.get(4) else {
                return Ok(term);
            };
            core.enter()?;
            let inner = settled(core, inner, test, holds)?;
            core.leave();
            let word = if decided(core, inner, Word::IsTrue) {
                Word::IsTrue
            } else if decided(core, inner, Word::IsFalse) {
                Word::IsFalse
            } else {
                return Ok(term);
            };
            (_, term) = chosen(core, term, word)?;
        } else {
            return Ok(term);
        }
    }
}

fn division(
    core: &mut Core,
    word: Word,
    body: TermId,
    x: TermId,
    y: TermId,
    zero: TermId,
) -> Res<bool> {
    let div = word == Word::Div;
    let go = if div { Word::DivGo } else { Word::ModGo };
    let fallback = if div { zero } else { x };
    let one = core.word_app(Word::Succ, &[zero])?;
    let (positive, start) = branches(core, body, one, y, fallback)?;
    let sx = core.word_app(Word::Succ, &[x])?;
    let bound = core.word_app(Word::LtSucc, &[x])?;
    let initial = core.word_app(go, &[y, positive, sx, x, bound])?;
    if !nat_equal(core, start, initial)? {
        return Ok(false);
    }
    let nat = core.word_app(Word::Nat, &[])?;
    let x = core.var(nat)?;
    let fallback = if div { zero } else { x };
    let fuel = core.var(nat)?;
    let next = core.word_app(Word::Succ, &[fuel])?;
    let partial = core.word_app(go, &[y, positive, next, x])?;
    let bound = proof_argument(core, partial)?;
    let call = core.app(partial, bound)?;
    let (le, step) = branches(core, call, y, x, fallback)?;
    let smaller = core.word_app(Word::Sub, &[x, y])?;
    let proof = core.word_app(Word::Fuel, &[x, y, fuel, positive, le, bound])?;
    let recursive = core.word_app(go, &[y, positive, fuel, smaller, proof])?;
    let expected = if div {
        core.word_app(Word::Succ, &[recursive])?
    } else {
        recursive
    };
    nat_equal(core, step, expected)
}
