use alloc::vec::Vec;

use super::constant::{Kind, Native};
use super::conv::NATIVE_BUDGET;
use super::fail::{Fail, Res};
use super::state::{Core, Mode, Side};
use super::term::{Node, TermId};
use super::value::{Cell, Reach, Val};
use super::words::Word;
use crate::expr::is_byte_hex;
use crate::limbs::{cost_of, div_rem, merged, product};
use crate::limits::MAX_NAT_BITS;
use crate::nat::{Nat, NatOp};

const LARGE: usize = 64;
const MOST_RETREATS: u32 = 4;

fn multiplied(a: &Nat, b: &Nat) -> Nat {
    if a.as_limbs().len() <= 1 && b.as_limbs().len() <= 1 {
        a.mul(b)
    } else {
        Nat::from_limbs(product(a.as_limbs(), b.as_limbs()))
    }
}

fn raised(value: Nat, extra: u64) -> Nat {
    if extra == 0 {
        value
    } else {
        value.add(&Nat::from_u64(extra))
    }
}

impl Core<'_> {
    pub(super) fn nat_value(&mut self, value: Nat) -> Res<Val> {
        if value.bit_len() > MAX_NAT_BITS {
            return Err(Fail::NatSize.into());
        }
        let id = self.heap.terms.nat(value)?;
        self.heap.make(Cell::Nat(id))
    }

    pub(super) fn nat_literal(&self, at: Val) -> Option<&Nat> {
        match self.heap.cell(at) {
            Cell::Nat(id) => self.heap.terms.nat_value(id),
            _ => None,
        }
    }

    pub(super) fn succ_step(&mut self, base: usize) -> Res<Option<Val>> {
        if !self.certified(Word::Nat) {
            return Ok(None);
        }
        let end = self.args.len();
        let arg = self.arg(base, end, 0).ok_or(Fail::Invalid)?;
        let arg = self.whnf(arg, Mode::Core)?;
        let Some(next) = self.nat_literal(arg).map(Nat::succ) else {
            return Ok(None);
        };
        self.args.truncate(base);
        self.nat_value(next).map(Some)
    }

    pub(super) fn eval_nat(&mut self, at: Val) -> Res<Option<Nat>> {
        let mut at = at;
        let mut extra = 0_u64;
        loop {
            self.tick()?;
            if let Some(value) = self.computed(at)? {
                return Ok(Some(raised(value, extra)));
            }
            at = self.whnf(at, Mode::Full)?;
            if let Some(limbs) = self.nat_literal(at).map(|value| value.as_limbs().len()) {
                self.spend(u64::try_from(limbs.wrapping_shr(3)).unwrap_or(u64::MAX))?;
                let value = self.nat_literal(at).ok_or(Fail::Invalid)?;
                return Ok(Some(raised(value.clone(), extra)));
            }
            let Some((name, _)) = self.head_const(at) else {
                return Ok(None);
            };
            if self.is(name, Word::Zero) {
                return Ok(Some(Nat::from_u64(extra)));
            }
            let Some(pred) = self.succ_arg(at) else {
                return Ok(None);
            };
            extra = extra.checked_add(1).ok_or(Fail::NatSize)?;
            at = pred;
        }
    }

    pub(super) fn succ_arg(&self, at: Val) -> Option<Val> {
        let &[arg] = self.heap.args(at) else {
            return None;
        };
        match self.heap.cell(self.heap.head(at)) {
            Cell::Const { name, .. } if self.is(name, Word::Succ) => Some(arg),
            _ => None,
        }
    }

    pub(super) fn native_step(&mut self, native: Native, base: usize) -> Res<Option<Val>> {
        if self.retreats >= MOST_RETREATS {
            return self.native_result(native, base);
        }
        let retreats = core::mem::replace(&mut self.retreats, MOST_RETREATS);
        let result = self.attempt(u64::MAX, |core| core.native_result(native, base));
        self.retreats = retreats;
        let result = result?;
        if result.is_none() {
            self.retreats = retreats.saturating_add(1);
        }
        Ok(result.flatten())
    }

    fn native_result(&mut self, native: Native, base: usize) -> Res<Option<Val>> {
        let end = self.args.len();
        let left = self.arg(base, end, 0).ok_or(Fail::Invalid)?;
        let right = self.arg(base, end, 1).ok_or(Fail::Invalid)?;
        let Some(a) = self.eval_nat(left)? else {
            return Ok(None);
        };
        let Some(b) = self.eval_nat(right)? else {
            return Ok(None);
        };
        match native {
            Native::Beq | Native::Ble => {
                self.spend_op(NatOp::Add, &a, &b)?;
                let holds = if native == Native::Beq {
                    a == b
                } else {
                    a <= b
                };
                self.named(if holds { Word::True } else { Word::False })
                    .map(Some)
            }
            _ => self
                .calculate(native, a, b)?
                .map(|value| self.nat_value(value))
                .transpose(),
        }
    }

    fn computed(&mut self, at: Val) -> Res<Option<Nat>> {
        let &[right, left] = self.heap.args(at) else {
            return Ok(None);
        };
        let Cell::Const { name, .. } = self.heap.cell(self.heap.head(at)) else {
            return Ok(None);
        };
        let Some(Kind::Definition {
            native: Some(native),
            ..
        }) = self.constant(name).map(|c| c.kind)
        else {
            return Ok(None);
        };
        if matches!(native, Native::Beq | Native::Ble)
            || !self.heap.level(at).is_empty()
            || self.caches.get(Side::Full, at) != Val::NONE
            || self.caches.stuck.get(u64::from(at.0)).is_some()
        {
            return Ok(None);
        }
        if let Some(value) = self.caches.recent_owned(at) {
            return Ok(Some(value));
        }
        let value = self.nested(|core, _| {
            let Some(a) = core.eval_nat(left)? else {
                return Ok(None);
            };
            let Some(b) = core.eval_nat(right)? else {
                return Ok(None);
            };
            core.calculate(native, a, b)
        })?;
        let Some(value) = value else {
            self.caches.stuck.set(u64::from(at.0), 1);
            return Ok(None);
        };
        if value.as_limbs().len() > LARGE {
            if value.bit_len() > MAX_NAT_BITS {
                return Err(Fail::NatSize.into());
            }
            self.caches.remember(at, &value);
        } else {
            let known = self.nat_value(value.clone())?;
            self.caches.set(Side::Full, at, known);
        }
        Ok(Some(value))
    }

    fn calculate(&mut self, native: Native, a: Nat, b: Nat) -> Res<Option<Nat>> {
        let cost = match native {
            Native::Pow | Native::ShiftLeft | Native::ShiftRight => {
                return self.scale_nat(native, &a, &b);
            }
            Native::Gcd => return self.gcd(a, b).map(Some),
            Native::Mul => NatOp::Mul,
            Native::Div | Native::Mod => NatOp::Mod,
            _ => NatOp::Add,
        };
        self.spend_op(cost, &a, &b)?;
        Ok(Some(match native {
            Native::Add => a.add(&b),
            Native::Sub => a.sub(&b),
            Native::Mul => {
                if a.bit_len().saturating_add(b.bit_len()) > MAX_NAT_BITS {
                    return Err(Fail::NatSize.into());
                }
                multiplied(&a, &b)
            }
            Native::Div => div_rem(&a, &b).0,
            Native::Mod => div_rem(&a, &b).1,
            Native::Land => Nat::from_limbs(merged(a.as_limbs(), b.as_limbs(), |x, y| x & y)),
            Native::Lor => Nat::from_limbs(merged(a.as_limbs(), b.as_limbs(), |x, y| x | y)),
            Native::Xor => Nat::from_limbs(merged(a.as_limbs(), b.as_limbs(), |x, y| x ^ y)),
            _ => return Err(Fail::Invalid.into()),
        }))
    }

    fn gcd(&mut self, a: Nat, b: Nat) -> Res<Nat> {
        let (mut a, mut b) = (a, b);
        while !a.is_zero() {
            self.spend_op(NatOp::Mod, &b, &a)?;
            let rest = div_rem(&b, &a).1;
            b = a;
            a = rest;
            self.tick()?;
        }
        Ok(b)
    }

    fn scale_nat(&mut self, native: Native, a: &Nat, b: &Nat) -> Res<Option<Nat>> {
        self.spend_op(NatOp::ShiftRight, a, b)?;
        let count = b.to_u64().and_then(|count| usize::try_from(count).ok());
        if native == Native::Pow
            && let Some(count) = count
            && let Some(power) = a.bit_len().checked_sub(1)
            && *a == Nat::ONE.shl(power)
        {
            let shift = power.checked_mul(count).filter(|&bits| bits < MAX_NAT_BITS);
            let Some(shift) = shift else {
                return Ok(None);
            };
            self.spend(u64::try_from(shift.wrapping_shr(6)).unwrap_or(u64::MAX))?;
            return Ok(Some(Nat::ONE.shl(shift)));
        }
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
            value = multiplied(&value, &value);
            if count.wrapping_shr(bit) & 1 == 1 {
                self.spend_op(NatOp::Mul, &value, a)?;
                value = multiplied(&value, a);
            }
        }
        Ok(Some(value))
    }

    fn spend_op(&mut self, op: NatOp, left: &Nat, right: &Nat) -> Res<()> {
        let limbs = |nat: &Nat| u64::try_from(nat.as_limbs().len()).ok();
        let cost = limbs(left).zip(limbs(right)).and_then(|(a, b)| match op {
            NatOp::Mul => cost_of(left.as_limbs(), right.as_limbs()),
            _ => op.cost(a, b),
        });
        self.spend(cost.ok_or(Fail::Steps)?)
    }

    pub(super) fn native_try(&mut self, at: Val, kind: Kind) -> Res<Option<Val>> {
        let Kind::Definition {
            native: Some(native),
            ..
        } = kind
        else {
            return Ok(None);
        };
        if !self.heap.level(at).is_empty() || self.arity(at) != 2 {
            return Ok(None);
        }
        self.nested(|core, base| {
            core.spread(at)?;
            core.native_step(native, base)
        })
    }

    pub(super) fn outgrows(&mut self, at: Val, kind: Kind, other: Val) -> Res<bool> {
        let Kind::Definition {
            native: Some(Native::Pow),
            ..
        } = kind
        else {
            return Ok(false);
        };
        let Some(bits) = self.nat_literal(other).map(Nat::bit_len) else {
            return Ok(false);
        };
        let (&[exponent, radix], Reach::EMPTY) = (self.heap.args(at), self.heap.level(at)) else {
            return Ok(false);
        };
        let bits = Nat::from_u64(u64::try_from(bits).unwrap_or(u64::MAX));
        Ok(self.attempt(NATIVE_BUDGET, |core| {
            let (radix, exponent) = (core.eval_nat(radix)?, core.eval_nat(exponent)?);
            Ok(radix.is_some_and(|radix| radix.bit_len() >= 2)
                && exponent.is_some_and(|exponent| exponent >= bits))
        })? == Some(true))
    }

    pub(super) fn literal_form(&mut self, at: Val) -> Res<Val> {
        let (id, is_str, element, wrap) = match self.heap.cell(at) {
            Cell::Str(id) => (id, true, Word::Char, Word::OfNat),
            Cell::Bytes(id) => (id, false, Word::Byte, Word::ByteOf),
            _ => return Err(Fail::Invalid.into()),
        };
        let known = self.caches.get(Side::Literal, at);
        if known != Val::NONE {
            return Ok(known);
        }
        let text = self.heap.terms.text(id).ok_or(Fail::Invalid)?;
        let codes = if is_str {
            text.chars().map(u32::from).collect()
        } else {
            decode_bytes(text).ok_or(Fail::Invalid)?
        };
        self.spend(u64::try_from(codes.len()).unwrap_or(u64::MAX))?;
        let zero = self.heap.terms.level_list(&[self.levels.zero()])?;
        let element = self.declared_at(element, 0)?;
        let wrap = self.declared_at(wrap, 0)?;
        let nil = self.declared_at(Word::Nil, zero)?;
        let cons = self.declared_at(Word::Cons, zero)?;
        let mut list = self.heap.app(nil, element)?;
        for code in codes.into_iter().rev() {
            let code = self.nat_value(Nat::from_u64(u64::from(code)))?;
            let item = self.heap.app(wrap, code)?;
            list = self.heap.apply(cons, &[list, item, element])?;
        }
        let outer = if is_str {
            self.declared_at(Word::OfList, 0)?
        } else {
            let array = self.declared_at(Word::ArrayMk, zero)?;
            list = self.heap.apply(array, &[list, element])?;
            self.declared_at(Word::BytesMk, 0)?
        };
        let form = self.heap.app(outer, list)?;
        self.caches.set(Side::Literal, at, form);
        Ok(form)
    }

    fn declared_at(&mut self, word: Word, levels: u32) -> Res<Val> {
        let name = self.require_declared(word)?;
        self.heap.make(Cell::Const { name, levels })
    }

    pub(super) fn declared_value(&mut self, word: Word) -> Res<Val> {
        self.declared_at(word, 0)
    }

    fn temp_local(&mut self, ty: TermId, floor: Reach) -> Res<(TermId, Reach)> {
        let ty = self.open_term(ty)?;
        let level = self.heap.level(ty).max(floor);
        let local = self.heap.fresh(level, ty)?;
        let next = level.max(self.heap.level(local));
        Ok((self.local_term(local)?, next))
    }

    pub(super) fn literal_typed(&mut self, word: Word, expected: Val) -> Res<bool> {
        let (element, wrap, bit) = match word {
            Word::Str => (Word::Char, Word::OfNat, 1_u8),
            Word::Bytes => (Word::Byte, Word::ByteOf, 2_u8),
            _ => return Err(Fail::Invalid.into()),
        };
        if self.caches.literal_ok & bit != 0 {
            return Ok(true);
        }
        let zero = self.heap.terms.level_list(&[self.levels.zero()])?;
        let element = self.declared_const(element, 0)?;
        let nil = self.declared_const(Word::Nil, zero)?;
        let nil = self.app(nil, element)?;
        let list = self.type_of(nil)?;
        let nat = self.declared_const(Word::Nat, 0)?;
        let (code, next) = self.temp_local(nat, self.fresh_level)?;
        let (tail, _) = self.temp_local(list, next)?;
        let wrap = self.declared_const(wrap, 0)?;
        let item = self.app(wrap, code)?;
        let cons = self.declared_const(Word::Cons, zero)?;
        let longer = self.apps(cons, &[element, item, tail])?;
        let ty = self.type_of(longer)?;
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
        let ty = self.type_of(whole)?;
        let ty = self.open_term(ty)?;
        let ok = self.conv(ty, expected)?;
        if ok && self.caches.enabled(0) && self.caches.pending.is_none() {
            self.caches.literal_ok |= bit;
        }
        Ok(ok)
    }

    fn declared_const(&mut self, word: Word, levels: u32) -> Res<TermId> {
        let name = self.require_declared(word)?;
        self.make(Node::Const { name, levels })
    }

    pub(super) fn expose_literal(&mut self, at: Val) -> Res<Val> {
        if matches!(self.heap.cell(at), Cell::Str(_) | Cell::Bytes(_)) {
            let form = self.literal_form(at)?;
            return self.whnf(form, Mode::Full);
        }
        Ok(at)
    }
}

fn decode_bytes(text: &str) -> Option<Vec<u32>> {
    is_byte_hex(text).then_some(())?;
    let h = |d: u8| char::from(d).to_digit(16);
    text.as_bytes()
        .chunks(2)
        .map(|p| h(*p.first()?)?.checked_mul(16)?.checked_add(h(*p.get(1)?)?))
        .collect()
}

#[cfg(test)]
mod literal_cache_test;
#[cfg(test)]
mod literal_schema_test;
