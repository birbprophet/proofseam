use alloc::vec::Vec;

use super::heap::Clos;
use super::term::{Node, TermId};
use super::{Core, Fail, Kind, Mode, Native, Res, Word};
use crate::limbs::product_cost;
use crate::limits::MAX_NAT_BITS;
use crate::nat::{Nat, NatOp};

impl Core {
    pub(super) fn nat_clos(&mut self, value: Nat) -> Res<Clos> {
        if value.bit_len() > MAX_NAT_BITS {
            return Err(Fail::NatSize);
        }
        let id = self.heap.terms.nat(value)?;
        Ok(Clos::closed(self.make(Node::Nat(id))?))
    }

    pub(super) fn nat_literal(&self, at: Clos) -> Option<&Nat> {
        if at.as_local().is_some() {
            return None;
        }
        match self.node(at.term) {
            Node::Nat(id) => self.heap.terms.nat_value(id),
            _ => None,
        }
    }

    pub(super) fn succ_step(&mut self, base: usize) -> Res<Option<Clos>> {
        if !self.certified(Word::Nat) {
            return Ok(None);
        }
        let end = self.stack.len();
        let arg = self.arg(base, end, 0).ok_or(Fail::Invalid)?;
        let arg = self.whnf(arg, Mode::Core)?;
        let Some(next) = self.nat_literal(arg).map(Nat::succ) else {
            return Ok(None);
        };
        self.stack.truncate(base);
        self.nat_clos(next).map(Some)
    }

    fn eval_nat(&mut self, at: Clos) -> Res<Option<Nat>> {
        let mut at = at;
        let mut extra = 0_u64;
        loop {
            self.tick()?;
            at = self.whnf(at, Mode::Full)?;
            if let Some(limbs) = self.nat_literal(at).map(|value| value.as_limbs().len()) {
                self.spend(u64::try_from(limbs.wrapping_shr(3)).unwrap_or(u64::MAX))?;
                let value = self.nat_literal(at).ok_or(Fail::Invalid)?;
                return Ok(Some(value.add(&Nat::from_u64(extra))));
            }
            let Some((name, _, _)) = self.head_const(at)? else {
                return Ok(None);
            };
            if self.is(name, Word::Zero) {
                return Ok(Some(Nat::from_u64(extra)));
            }
            let Some(pred) = self.succ_arg(at)? else {
                return Ok(None);
            };
            extra = extra.checked_add(1).ok_or(Fail::NatSize)?;
            at = pred;
        }
    }

    pub(super) fn succ_arg(&mut self, at: Clos) -> Res<Option<Clos>> {
        let Some((name, _, _)) = self.head_const(at)? else {
            return Ok(None);
        };
        if !self.is(name, Word::Succ) {
            return Ok(None);
        }
        let base = self.stack.len();
        self.spine(at)?;
        let count = self.stack.len().saturating_sub(base);
        let arg = self.stack.pop();
        self.stack.truncate(base);
        Ok(arg.filter(|_| count == 1))
    }

    pub(super) fn native_step(&mut self, native: Native, base: usize) -> Res<Option<Clos>> {
        let end = self.stack.len();
        let left = self.arg(base, end, 0).ok_or(Fail::Invalid)?;
        let right = self.arg(base, end, 1).ok_or(Fail::Invalid)?;
        let Some(a) = self.eval_nat(left)? else {
            return Ok(None);
        };
        let Some(b) = self.eval_nat(right)? else {
            return Ok(None);
        };
        if matches!(native, Native::Pow | Native::ShiftLeft | Native::ShiftRight) {
            return self
                .scale_nat(native, &a, &b)?
                .map(|value| self.nat_clos(value))
                .transpose();
        }
        match native {
            Native::Gcd => {
                let value = self.gcd(a, b)?;
                return self.nat_clos(value).map(Some);
            }
            Native::Land | Native::Lor | Native::Xor => {
                self.spend_op(NatOp::Add, &a, &b)?;
                let op = match native {
                    Native::Land => |x, y| x & y,
                    Native::Lor => |x, y| x | y,
                    _ => |x: u64, y: u64| x ^ y,
                };
                return self.nat_clos(a.bitwise(&b, op)).map(Some);
            }
            _ => {}
        }
        let cost = match native {
            Native::Mul => NatOp::Mul,
            Native::Div | Native::Mod => NatOp::Mod,
            _ => NatOp::Add,
        };
        self.spend_op(cost, &a, &b)?;
        let value = match native {
            Native::Add => a.add(&b),
            Native::Sub => a.sub(&b),
            Native::Mul => {
                if a.bit_len().saturating_add(b.bit_len()) > MAX_NAT_BITS {
                    return Err(Fail::NatSize);
                }
                a.mul(&b)
            }
            Native::Div => a.div_rem(&b).0,
            Native::Mod => a.div_rem(&b).1,
            Native::Beq => return self.truth(a == b).map(Some),
            Native::Ble => return self.truth(a <= b).map(Some),
            _ => return Err(Fail::Invalid),
        };
        self.nat_clos(value).map(Some)
    }

    fn gcd(&mut self, a: Nat, b: Nat) -> Res<Nat> {
        let (mut a, mut b) = (a, b);
        while !a.is_zero() {
            self.spend_op(NatOp::Mod, &b, &a)?;
            let rest = b.div_rem(&a).1;
            b = a;
            a = rest;
            self.tick()?;
        }
        Ok(b)
    }

    fn scale_nat(&mut self, native: Native, a: &Nat, b: &Nat) -> Res<Option<Nat>> {
        self.spend_op(NatOp::ShiftRight, a, b)?;
        let count = b.to_u64().and_then(|count| usize::try_from(count).ok());
        let growth = match native {
            Native::ShiftRight => {
                return Ok(Some(count.map_or(Nat::ZERO, |count| a.shr(count))));
            }
            Native::Pow if b.is_zero() => return Ok(Some(Nat::ONE)),
            Native::Pow if a.bit_len() <= 1 => return Ok(Some(a.clone())),
            _ if a.is_zero() => return Ok(Some(Nat::ZERO)),
            Native::Pow => count.and_then(|count| count.checked_mul(a.bit_len())),
            _ => count.and_then(|count| count.checked_add(a.bit_len())),
        };
        let (Some(count), Some(_)) = (count, growth.filter(|&bits| bits <= MAX_NAT_BITS)) else {
            return Ok(None);
        };
        if native != Native::Pow {
            self.spend(u64::try_from(count.wrapping_shr(6)).unwrap_or(u64::MAX))?;
            return Ok(Some(a.shl(count)));
        }
        let mut value = Nat::ONE;
        for bit in (0..usize::BITS.saturating_sub(count.leading_zeros())).rev() {
            self.spend_op(NatOp::Mul, &value, &value)?;
            value = value.mul(&value);
            if count.wrapping_shr(bit) & 1 == 1 {
                self.spend_op(NatOp::Mul, &value, a)?;
                value = value.mul(a);
            }
        }
        Ok(Some(value))
    }

    fn spend_op(&mut self, op: NatOp, a: &Nat, b: &Nat) -> Res<()> {
        let limbs = |nat: &Nat| u64::try_from(nat.as_limbs().len()).ok();
        let cost = limbs(a).zip(limbs(b)).and_then(|(a, b)| match op {
            NatOp::Mul => product_cost(a, b),
            _ => op.cost(a, b),
        });
        self.spend(cost.ok_or(Fail::Steps)?)
    }

    fn truth(&mut self, value: bool) -> Res<Clos> {
        self.named(if value { Word::True } else { Word::False })
    }

    pub(super) fn ground(&mut self, at: Clos) -> Res<bool> {
        if self.heap.level(at) == 0 {
            return Ok(true);
        }
        let info = *self.heap.terms.get(at.term);
        if at.as_local().is_some() || info.has_local() {
            return Ok(false);
        }
        if let Some(known) = self.caches.ground.get(at.key()) {
            return Ok(known != 0);
        }
        let value = self.nested(|core, _| {
            let mut idx = 0;
            while info.reaches(idx) {
                if info.uses(idx) {
                    let entry = core.heap.lookup(at.env, idx)?;
                    if !core.ground(entry)? {
                        return Ok(false);
                    }
                }
                idx = idx.checked_add(1).ok_or(Fail::Nodes)?;
            }
            Ok(true)
        })?;
        self.caches.ground.set(at.key(), u64::from(value));
        Ok(value)
    }

    pub(super) fn native_try(&mut self, at: Clos, kind: Kind) -> Res<Option<Clos>> {
        let Kind::Definition {
            native: Some(native),
            ..
        } = kind
        else {
            return Ok(None);
        };
        if !self.ground(at)? {
            return Ok(None);
        }
        self.nested(|core, base| {
            core.spine(at)?;
            if core.stack.len() != base.saturating_add(2) {
                return Ok(None);
            }
            core.native_step(native, base)
        })
    }

    pub(super) fn literal_form(&mut self, node: Node) -> Res<Clos> {
        let (codes, element, wrap) = match node {
            Node::Str(id) => {
                let text = self.heap.terms.text(id).ok_or(Fail::Invalid)?;
                (
                    text.chars().map(u32::from).collect(),
                    Word::Char,
                    Word::OfNat,
                )
            }
            Node::Bytes(id) => {
                let text = self.heap.terms.text(id).ok_or(Fail::Invalid)?;
                (
                    decode_bytes(text).ok_or(Fail::Invalid)?,
                    Word::Byte,
                    Word::ByteOf,
                )
            }
            _ => return Err(Fail::Invalid),
        };
        self.spend(u64::try_from(codes.len()).unwrap_or(u64::MAX))?;
        let zero = self.heap.terms.level_list(&[self.levels.zero()])?;
        let element = self.declared_const(element, 0)?;
        let wrap = self.declared_const(wrap, 0)?;
        let nil = self.declared_const(Word::Nil, zero)?;
        let cons = self.declared_const(Word::Cons, zero)?;
        let cons = self.make(Node::App(cons, element))?;
        let mut list = self.make(Node::App(nil, element))?;
        for code in codes.into_iter().rev() {
            let code = self.nat_clos(Nat::from_u64(u64::from(code)))?.term;
            let item = self.make(Node::App(wrap, code))?;
            let head = self.make(Node::App(cons, item))?;
            list = self.make(Node::App(head, list))?;
        }
        let outer = if matches!(node, Node::Str(_)) {
            self.declared_const(Word::OfList, 0)?
        } else {
            let array = self.declared_const(Word::ArrayMk, zero)?;
            let array = self.make(Node::App(array, element))?;
            list = self.make(Node::App(array, list))?;
            self.declared_const(Word::BytesMk, 0)?
        };
        Ok(Clos::closed(self.make(Node::App(outer, list))?))
    }

    fn literal_typed(&mut self, word: Word, expected: Clos) -> Res<bool> {
        let (element, wrap) = if word == Word::Str {
            (Word::Char, Word::OfNat)
        } else {
            (Word::Byte, Word::ByteOf)
        };
        let zero = self.heap.terms.level_list(&[self.levels.zero()])?;
        let element = self.declared_const(element, 0)?;
        let nil = self.declared_const(Word::Nil, zero)?;
        let nil = self.app(nil, element)?;
        let list = self.type_of(nil, true)?;
        let nat = self.declared_const(Word::Nat, 0)?;
        let (code, tail) = (self.var(nat)?, self.var(list)?);
        let wrap = self.declared_const(wrap, 0)?;
        let item = self.app(wrap, code)?;
        let cons = self.declared_const(Word::Cons, zero)?;
        let longer = self.apps(cons, &[element, item, tail])?;
        let ty = self.type_of(longer, true)?;
        if !self.equal(ty, list)? {
            return Ok(false);
        }
        let whole = if word == Word::Str {
            let outer = self.declared_const(Word::OfList, 0)?;
            self.app(outer, tail)?
        } else {
            let array = self.declared_const(Word::ArrayMk, zero)?;
            let array = self.apps(array, &[element, tail])?;
            let outer = self.declared_const(Word::BytesMk, 0)?;
            self.app(outer, array)?
        };
        let ty = self.type_of(whole, true)?;
        let ty = self.open_term(ty)?;
        self.conv(ty, expected)
    }

    fn declared_const(&mut self, word: Word, levels: u32) -> Res<TermId> {
        let name = self.require_declared(word)?;
        self.make(Node::Const { name, levels })
    }

    pub(super) fn expose_literal(&mut self, at: Clos) -> Res<Clos> {
        if at.as_local().is_none() {
            let node = self.node(at.term);
            if matches!(node, Node::Str(_) | Node::Bytes(_)) {
                let form = self.literal_form(node)?;
                return self.whnf(form, Mode::Full);
            }
        }
        Ok(at)
    }

    pub(super) fn infer_literal(&mut self, at: Clos, word: Word, check: bool) -> Res<Clos> {
        let expected = Clos::closed(self.declared_const(word, 0)?);
        if check {
            let name = self.word(word);
            if self.inductive(name).is_none() {
                return Err(Fail::Unknown(name));
            }
            if !self.literal_typed(word, expected)? {
                return Err(Fail::Mismatch(at.term));
            }
        }
        Ok(expected)
    }
}

fn decode_bytes(text: &str) -> Option<Vec<u32>> {
    text.as_bytes()
        .chunks(2)
        .map(|pair| {
            pair.iter().try_fold(0_u32, |value, &digit| {
                let digit = char::from(digit).to_digit(16)?;
                value.checked_mul(16)?.checked_add(digit)
            })
        })
        .collect()
}
