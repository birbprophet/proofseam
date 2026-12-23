use super::decl::Header;
use super::state::{Core, Fail, Native, Res, Word};
use super::term::{Node, TermId};

impl Core {
    pub(super) fn certify_native(
        &mut self,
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
        .find(|(word, _)| self.is(header.name, *word))?;
        self.reset();
        match self.satisfies(word, header, value) {
            Ok(true) => Some((word, native)),
            Ok(false) => None,
            Err(_) => {
                self.reset();
                None
            }
        }
    }

    fn satisfies(&mut self, word: Word, header: &Header, value: TermId) -> Res<bool> {
        if !self.certified(Word::Nat) || !header.params.is_empty() {
            return Ok(false);
        }
        let nat = self.word_app(Word::Nat, &[])?;
        let result = if matches!(word, Word::Beq | Word::Ble) {
            if !self.certified(Word::Bool) {
                return Ok(false);
            }
            self.word_app(Word::Bool, &[])?
        } else {
            nat
        };
        let value = self.imported(value)?;
        let mut ty = self.imported(header.ty)?;
        for _ in 0..2 {
            let Node::Pi(domain, body) = self.node(ty) else {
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
        let x = self.var(nat)?;
        let y = self.var(nat)?;
        let zero = self.word_app(Word::Zero, &[])?;
        let sx = self.word_app(Word::Succ, &[x])?;
        let sy = self.word_app(Word::Succ, &[y])?;
        let xy = self.apps(value, &[x, y])?;
        match word {
            Word::Add => {
                let step = self.word_app(Word::Succ, &[xy])?;
                Ok(self.equation(value, x, zero, x)? && self.equation(value, x, sy, step)?)
            }
            Word::Mul if self.certified(Word::Add) => {
                let step = self.word_app(Word::Add, &[xy, x])?;
                Ok(self.equation(value, x, zero, zero)? && self.equation(value, x, sy, step)?)
            }
            Word::Sub => {
                let low = self.word_app(Word::Pred, &[zero])?;
                let high = self.word_app(Word::Pred, &[sx])?;
                if !self.nat_equal(low, zero)? || !self.nat_equal(high, x)? {
                    return Ok(false);
                }
                let step = self.word_app(Word::Pred, &[xy])?;
                Ok(self.equation(value, x, zero, x)? && self.equation(value, x, sy, step)?)
            }
            Word::Beq | Word::Ble => {
                let yes = self.word_app(Word::True, &[])?;
                let no = self.word_app(Word::False, &[])?;
                let below = if word == Word::Ble { yes } else { no };
                Ok(self.equation(value, zero, zero, yes)?
                    && self.equation(value, zero, sy, below)?
                    && self.equation(value, sx, zero, no)?
                    && self.equation(value, sx, sy, xy)?)
            }
            Word::Div | Word::ModCore if self.certified(Word::Ble) && self.certified(Word::Sub) => {
                self.division(word, xy, x, y, zero)
            }
            Word::Mod if self.certified(Word::ModCore) => {
                let body = self.apps(value, &[sx, y])?;
                let core = self.word_app(Word::ModCore, &[sx, y])?;
                let (_, yes) = self.branches(body, y, sx, sx)?;
                Ok(self.equation(value, zero, y, zero)? && self.nat_equal(yes, core)?)
            }
            Word::Gcd | Word::Land | Word::Lor | Word::Xor
                if [Word::Add, Word::Beq, Word::Div, Word::Mod]
                    .into_iter()
                    .all(|word| self.certified(word)) =>
            {
                self.fuel_equations(word, value)
            }
            Word::Pow | Word::ShiftLeft | Word::ShiftRight => {
                let operation = if word == Word::ShiftRight {
                    Word::Div
                } else {
                    Word::Mul
                };
                if !self.certified(operation) {
                    return Ok(false);
                }
                let one = self.word_app(Word::Succ, &[zero])?;
                let two = self.word_app(Word::Succ, &[one])?;
                let (base, step) = match word {
                    Word::Pow => (one, self.word_app(operation, &[xy, x])?),
                    Word::ShiftRight => (x, self.word_app(operation, &[xy, two])?),
                    _ => {
                        let doubled = self.word_app(operation, &[two, x])?;
                        (x, self.apps(value, &[doubled, y])?)
                    }
                };
                Ok(self.equation(value, x, zero, base)? && self.equation(value, x, sy, step)?)
            }
            _ => Ok(false),
        }
    }

    fn equation(&mut self, value: TermId, x: TermId, y: TermId, expected: TermId) -> Res<bool> {
        let actual = self.apps(value, &[x, y])?;
        self.equal(actual, expected)
    }

    pub(super) fn nat_equal(&mut self, a: TermId, b: TermId) -> Res<bool> {
        let nat = self.word_app(Word::Nat, &[])?;
        let left = self.type_of(a)?;
        let right = self.type_of(b)?;
        Ok(self.equal(left, nat)? && self.equal(right, nat)? && self.equal(a, b)?)
    }

    pub(super) fn proof_argument(&mut self, function: TermId) -> Res<TermId> {
        let ty = self.type_of(function)?;
        let ty = self.reduce(ty)?;
        let Node::Pi(domain, _) = self.node(ty) else {
            return Err(Fail::Invalid.into());
        };
        let at = self.open_term(domain)?;
        if !self.is_prop(at)? {
            return Err(Fail::Invalid.into());
        }
        self.var(domain)
    }

    fn branches(
        &mut self,
        body: TermId,
        x: TermId,
        y: TermId,
        otherwise: TermId,
    ) -> Res<(TermId, TermId)> {
        let ty = self.type_of(body)?;
        let nat = self.word_app(Word::Nat, &[])?;
        if !self.equal(ty, nat)? {
            return Err(Fail::Invalid.into());
        }
        let reduced = self.reduce(body)?;
        let (head, args) = self.unwind(reduced);
        let [_, no, yes, test, _] = args.as_slice() else {
            return Err(Fail::Invalid.into());
        };
        let expected = self.word_app(Word::Ble, &[x, y])?;
        let one = self.levels.succ(self.levels.zero()).ok_or(Fail::Nodes)?;
        let rec = self.con(self.word(Word::BoolRec), &[one])?;
        if head != rec || !self.equal(*test, expected)? {
            return Err(Fail::Invalid.into());
        }
        let refuted = self.proof_argument(*no)?;
        let fallback = self.app(*no, refuted)?;
        if !self.nat_equal(fallback, otherwise)? {
            return Err(Fail::Invalid.into());
        }
        let shown = self.proof_argument(*yes)?;
        Ok((shown, self.app(*yes, shown)?))
    }

    fn division(
        &mut self,
        word: Word,
        body: TermId,
        x: TermId,
        y: TermId,
        zero: TermId,
    ) -> Res<bool> {
        let div = word == Word::Div;
        let go = if div { Word::DivGo } else { Word::ModGo };
        let fallback = if div { zero } else { x };
        let one = self.word_app(Word::Succ, &[zero])?;
        let (positive, start) = self.branches(body, one, y, fallback)?;
        let sx = self.word_app(Word::Succ, &[x])?;
        let bound = self.word_app(Word::LtSucc, &[x])?;
        let initial = self.word_app(go, &[y, positive, sx, x, bound])?;
        if !self.nat_equal(start, initial)? {
            return Ok(false);
        }
        let nat = self.word_app(Word::Nat, &[])?;
        let x = self.var(nat)?;
        let fallback = if div { zero } else { x };
        let fuel = self.var(nat)?;
        let next = self.word_app(Word::Succ, &[fuel])?;
        let partial = self.word_app(go, &[y, positive, next, x])?;
        let bound = self.proof_argument(partial)?;
        let call = self.app(partial, bound)?;
        let (le, step) = self.branches(call, y, x, fallback)?;
        let smaller = self.word_app(Word::Sub, &[x, y])?;
        let proof = self.word_app(Word::Fuel, &[x, y, fuel, positive, le, bound])?;
        let recursive = self.word_app(go, &[y, positive, fuel, smaller, proof])?;
        let expected = if div {
            self.word_app(Word::Succ, &[recursive])?
        } else {
            recursive
        };
        self.nat_equal(step, expected)
    }
}
