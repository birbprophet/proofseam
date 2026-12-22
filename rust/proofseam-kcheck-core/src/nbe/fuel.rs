use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use super::term::{Node, TermId};
use super::{Core, Fail, Res, Word};

struct Loop {
    head: TermId,
    fixed: Vec<TermId>,
    pair: TermId,
}

impl Core {
    pub(super) fn fuel_equations(&mut self, word: Word, value: TermId) -> Res<bool> {
        let nat = self.word_app(Word::Nat, &[])?;
        let (x, y, k) = (self.var(nat)?, self.var(nat)?, self.var(nat)?);
        let zero = self.word_app(Word::Zero, &[])?;
        let sx = self.word_app(Word::Succ, &[x])?;
        let sk = self.word_app(Word::Succ, &[k])?;
        let Some(found) = self.find_loop(value, x, y, sx)? else {
            return Ok(false);
        };
        let empty = self.enter_loop(&found, sk, zero, y)?;
        let and = word == Word::Land;
        if !self.nat_equal(empty, if and { zero } else { y })? {
            return Ok(false);
        }
        if word == Word::Gcd {
            let step = self.enter_loop(&found, sk, sx, y)?;
            let step = self.reduce(step)?;
            let rest = self.word_app(Word::Mod, &[y, sx])?;
            return self.continues(&found, step, k, rest, sx);
        }
        let single = self.enter_loop(&found, sk, sx, zero)?;
        if !self.nat_equal(single, if and { zero } else { sx })? {
            return Ok(false);
        }
        let sy = self.word_app(Word::Succ, &[y])?;
        let step = self.enter_loop(&found, sk, sx, sy)?;
        self.bit_step(word, &found, step, k, sx, sy)
    }

    fn bit_step(
        &mut self,
        word: Word,
        found: &Loop,
        step: TermId,
        k: TermId,
        sx: TermId,
        sy: TermId,
    ) -> Res<bool> {
        let nat = self.word_app(Word::Nat, &[])?;
        let zero = self.word_app(Word::Zero, &[])?;
        let one = self.word_app(Word::Succ, &[zero])?;
        let two = self.word_app(Word::Succ, &[one])?;
        let (p, q) = (self.var(nat)?, self.var(nat)?);
        let mut open = self.reduce(step)?;
        for (number, var) in [(sx, p), (sy, q)] {
            let target = self.word_app(Word::Mod, &[number, two])?;
            open = self.replace(open, &mut BTreeMap::new(), &mut |core, term| {
                let (_, args) = core.unwind(term);
                if args.len() < 2 || args.get(args.len().wrapping_sub(2)) != Some(&number) {
                    return Ok(None);
                }
                Ok(core.equal(term, target)?.then_some(var))
            })?;
        }
        let mut inner = None;
        self.replace(open, &mut BTreeMap::new(), &mut |core, term| {
            let (head, args) = core.unwind(term);
            if inner.is_none() && args.len() == 2 && matches!(core.node(head), Node::Lam(..)) {
                let reduced = core.reduce(term)?;
                let (head, args) = core.unwind(reduced);
                if head == found.head && args.len() == 6 && args.get(3) == Some(&k) {
                    inner = Some((term, reduced));
                }
            }
            Ok(None)
        })?;
        let Some((inner, reduced)) = inner else {
            return Ok(false);
        };
        let left = self.word_app(Word::Div, &[sx, two])?;
        let right = self.word_app(Word::Div, &[sy, two])?;
        if self.depends(inner, &[p, q])? || !self.continues(found, reduced, k, left, right)? {
            return Ok(false);
        }
        let open = self.bound(&[p, q], open, true)?;
        for (a, b) in [(false, false), (false, true), (true, false), (true, true)] {
            let bit = match word {
                Word::Land => a && b,
                Word::Lor => a || b,
                _ => a != b,
            };
            let digits = [if a { one } else { zero }, if b { one } else { zero }];
            let actual = self.apps(open, &digits)?;
            let mut expected = self.word_app(Word::Add, &[inner, inner])?;
            if bit {
                expected = self.word_app(Word::Succ, &[expected])?;
            }
            if !self.nat_equal(actual, expected)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn find_loop(
        &mut self,
        value: TermId,
        x: TermId,
        y: TermId,
        sx: TermId,
    ) -> Res<Option<Loop>> {
        let applied = self.apps(value, &[x, y])?;
        let stuck = self.reduce(applied)?;
        let (head, args) = self.unwind(stuck);
        let recursor = matches!(self.node(head), Node::Const { name, .. } if self.is(name, Word::NatRec));
        let [motive, base, step, fuel, pair, _] = args.as_slice() else {
            return Ok(None);
        };
        if !recursor {
            return Ok(None);
        }
        let fixed = Vec::from([*motive, *base, *step]);
        for &part in &fixed {
            if self.depends(part, &[x, y])? {
                return Ok(None);
            }
        }
        if !self.supplies(*fuel, sx)? {
            return Ok(None);
        }
        let pair = self.bound(&[x, y], *pair, true)?;
        Ok(Some(Loop { head, fixed, pair }))
    }

    fn supplies(&mut self, fuel: TermId, wanted: TermId) -> Res<bool> {
        if self.nat_equal(fuel, wanted)? {
            return Ok(true);
        }
        let (gate, args) = self.unwind(fuel);
        let [inner] = args.as_slice() else {
            return Ok(false);
        };
        if !self.nat_equal(*inner, wanted)? {
            return Ok(false);
        }
        let nat = self.word_app(Word::Nat, &[])?;
        let bool_ty = self.word_app(Word::Bool, &[])?;
        let (n, z) = (self.var(nat)?, self.var(bool_ty)?);
        let gated = self.app(gate, n)?;
        let gated = self.reduce(gated)?;
        let test = self.word_app(Word::Beq, &[n, n])?;
        let open = self.replace(gated, &mut BTreeMap::new(), &mut |_, term| {
            Ok((term == test).then_some(z))
        })?;
        let open = self.bound(&[z], open, true)?;
        let yes = self.word_app(Word::True, &[])?;
        let passed = self.app(open, yes)?;
        self.nat_equal(passed, n)
    }

    fn enter_loop(&mut self, found: &Loop, fuel: TermId, a: TermId, b: TermId) -> Res<TermId> {
        let partial = self.apps(found.head, &found.fixed)?;
        let pair = self.apps(found.pair, &[a, b])?;
        let partial = self.apps(partial, &[fuel, pair])?;
        let bound = self.proof_argument(partial)?;
        self.app(partial, bound)
    }

    fn continues(
        &mut self,
        found: &Loop,
        term: TermId,
        fuel: TermId,
        a: TermId,
        b: TermId,
    ) -> Res<bool> {
        let (head, args) = self.unwind(term);
        let [motive, base, step, left, pair, _] = args.as_slice() else {
            return Ok(false);
        };
        if head != found.head || *left != fuel {
            return Ok(false);
        }
        for (&own, &other) in found.fixed.iter().zip([motive, base, step]) {
            if !self.equal(own, other)? {
                return Ok(false);
            }
        }
        let expected = self.apps(found.pair, &[a, b])?;
        let ty = self.type_of(*pair, true)?;
        let other = self.type_of(expected, true)?;
        Ok(self.equal(ty, other)? && self.equal(*pair, expected)?)
    }

    fn depends(&mut self, term: TermId, vars: &[TermId]) -> Res<bool> {
        let mut found = false;
        self.replace(term, &mut BTreeMap::new(), &mut |_, at| {
            found |= vars.contains(&at);
            Ok(None)
        })?;
        Ok(found)
    }

    fn replace(
        &mut self,
        term: TermId,
        memo: &mut BTreeMap<TermId, TermId>,
        test: &mut dyn FnMut(&mut Self, TermId) -> Res<Option<TermId>>,
    ) -> Res<TermId> {
        if let Some(&known) = memo.get(&term) {
            return Ok(known);
        }
        self.tick()?;
        self.enter()?;
        let mut replaced = None;
        if self.heap.terms.get(term).closed() {
            replaced = test(self, term)?;
        }
        let result = match replaced {
            Some(result) => result,
            None => {
                let node = match self.node(term) {
                    Node::App(a, b) => {
                        Node::App(self.replace(a, memo, test)?, self.replace(b, memo, test)?)
                    }
                    Node::Lam(a, b) => {
                        Node::Lam(self.replace(a, memo, test)?, self.replace(b, memo, test)?)
                    }
                    Node::Pi(a, b) => {
                        Node::Pi(self.replace(a, memo, test)?, self.replace(b, memo, test)?)
                    }
                    Node::Let(a, b, c) => Node::Let(
                        self.replace(a, memo, test)?,
                        self.replace(b, memo, test)?,
                        self.replace(c, memo, test)?,
                    ),
                    Node::Proj { name, idx, value } => Node::Proj {
                        name,
                        idx,
                        value: self.replace(value, memo, test)?,
                    },
                    Node::TypeOf(_) => return Err(Fail::Invalid),
                    node => node,
                };
                self.make(node)?
            }
        };
        self.leave();
        memo.insert(term, result);
        Ok(result)
    }
}
