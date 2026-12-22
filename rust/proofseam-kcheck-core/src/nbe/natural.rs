use alloc::vec::Vec;

use super::heap::Clos;
use super::term::Node;
use super::{Core, Fail, Mode, Native, Res, Word};
use crate::limits::MAX_NAT_BITS;
use crate::nat::Nat;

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
            if let Some(value) = self.nat_literal(at) {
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
        let scale = if matches!(native, Native::Div | Native::Mod) {
            8
        } else {
            1
        };
        let cost = a
            .as_limbs()
            .len()
            .saturating_mul(b.as_limbs().len())
            .saturating_mul(scale);
        self.spend(u64::try_from(cost).unwrap_or(u64::MAX))?;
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
        };
        self.nat_clos(value).map(Some)
    }

    fn truth(&mut self, value: bool) -> Res<Clos> {
        self.named(if value { Word::True } else { Word::False })
    }

    pub(super) fn native_try(&mut self, at: Clos) -> Res<Option<Clos>> {
        let Some((name, _, _)) = self.head_const(at)? else {
            return Ok(None);
        };
        let native = match self.constant(name).map(|c| c.kind) {
            Some(super::Kind::Definition {
                native: Some(native),
                ..
            }) => native,
            _ => return Ok(None),
        };
        if self.heap.level(at) != 0 {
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

    pub(super) fn text_clos(&mut self, id: u32) -> Res<Clos> {
        let codes: Vec<u32> = self
            .heap
            .terms
            .text(id)
            .ok_or(Fail::Invalid)?
            .chars()
            .map(u32::from)
            .collect();
        let zero = self.heap.terms.level_list(&[self.levels.zero()])?;
        let char_ty = self.named(Word::Char)?.term;
        let of_nat = self.named(Word::OfNat)?.term;
        let nil = self.make(Node::Const {
            name: self.word(Word::Nil),
            levels: zero,
        })?;
        let cons = self.make(Node::Const {
            name: self.word(Word::Cons),
            levels: zero,
        })?;
        let cons = self.make(Node::App(cons, char_ty))?;
        let mut list = self.make(Node::App(nil, char_ty))?;
        for code in codes.into_iter().rev() {
            let code = self.nat_clos(Nat::from_u64(u64::from(code)))?.term;
            let char = self.make(Node::App(of_nat, code))?;
            let head = self.make(Node::App(cons, char))?;
            list = self.make(Node::App(head, list))?;
        }
        let of_list = self.named(Word::OfList)?.term;
        Ok(Clos::closed(self.make(Node::App(of_list, list))?))
    }

    pub(super) fn expose_text(&mut self, at: Clos) -> Res<Clos> {
        if at.as_local().is_none()
            && let Node::Str(id) = self.node(at.term)
        {
            let text = self.text_clos(id)?;
            return self.whnf(text, Mode::Full);
        }
        Ok(at)
    }

    pub(super) fn infer_text(&mut self, at: Clos, check: bool) -> Res<Clos> {
        let expected = self.named(Word::Str)?;
        if check {
            let Node::Str(id) = self.node(at.term) else {
                return Err(Fail::Invalid);
            };
            if self.inductive(self.word(Word::Str)).is_none() {
                return Err(Fail::Unknown(self.word(Word::Str)));
            }
            let text = self.text_clos(id)?;
            let actual = self.infer(text, true)?;
            if !self.conv(actual, expected)? {
                return Err(Fail::Mismatch(at.term));
            }
        }
        Ok(expected)
    }
}
