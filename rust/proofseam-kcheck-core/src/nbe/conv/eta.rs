use alloc::vec::Vec;

use super::super::constant::{Kind, Traits};
use super::super::fail::{Fail, Res};
#[cfg(feature = "verify-caches")]
use super::super::state::audit::{Claim, Site};
use super::super::state::{Core, Mode, Side};
use super::super::table::index;
use super::super::value::{Cell, EtaEnv, Heap, Scope, Val, run_eta, run_partial_eta};
use super::super::words::Word;
use super::binder_cache::Outcome;
use super::{ETA_PAST_MAX, EtaRetry, Next, arg_probe, binder_cache, nat_offset};
use crate::nat::Nat;

impl Core<'_> {
    pub(super) fn eta(&mut self, a: Val, b: Val) -> Res<bool> {
        run_eta(self, a, b)
    }

    pub(super) fn eta_field(&mut self, retry: EtaRetry) -> Res<Next> {
        let (a, b) = if retry.reverse() {
            (retry.left, retry.right)
        } else {
            (retry.right, retry.left)
        };
        let ctor = self.as_ctor(a).ok_or(Fail::Invalid)?;
        let total = ctor.params.saturating_add(ctor.fields);
        let past = retry.past().checked_sub(1).ok_or(Fail::Invalid)?;
        let idx = ctor
            .fields
            .checked_sub(1)
            .and_then(|last| last.checked_sub(index(past)))
            .ok_or(Fail::Invalid)?;
        let idx = u32::try_from(idx).map_err(|_| Fail::Invalid)?;
        let arg = self
            .heap
            .app_field(a, total, index(past))
            .ok_or(Fail::Invalid)?;
        let field = self.projection(ctor.induct, idx, b)?;
        Ok((Outcome::Tail(arg, field), Some(retry.with_past(past))))
    }

    pub(super) fn struct_eta(&mut self, a: Val, b: Val, retry: EtaRetry) -> Res<Option<Next>> {
        let Some(ctor) = self.as_ctor(a) else {
            return Ok(None);
        };
        if !self
            .inductive(ctor.induct)
            .is_some_and(|i| i.traits.has(Traits::ETA))
        {
            return Ok(None);
        }
        let total = self.arity(a);
        self.walk(total)?;
        if total != ctor.params.saturating_add(ctor.fields) {
            return Ok(None);
        }
        let ty = self.infer(a)?;
        let other = self.infer(b)?;
        if !self.conv(ty, other)? {
            return Ok(None);
        }
        if ctor.fields == 0 {
            return Ok(Some((Outcome::Decided(true), None)));
        }
        let past = ctor.fields.saturating_sub(1);
        let past_u32 = u32::try_from(past)
            .ok()
            .filter(|&p| p <= ETA_PAST_MAX)
            .ok_or(Fail::Invalid)?;
        let arg = self.heap.app_field(a, total, past).ok_or(Fail::Invalid)?;
        let field = self.projection(ctor.induct, 0, b)?;
        Ok(Some((
            Outcome::Tail(arg, field),
            Some(retry.with_past(past_u32)),
        )))
    }

    pub(super) fn partial_eta(&mut self, a: Val, b: Val) -> Res<bool> {
        if !self.v320 {
            return Ok(false);
        }
        let Some((name, _)) = self.head_const(a) else {
            return Ok(false);
        };
        let wanted = match self.constant(name).map(|c| c.kind) {
            Some(Kind::Constructor(ctor))
                if self
                    .inductive(ctor.induct)
                    .is_some_and(|i| i.traits.has(Traits::ETA)) =>
            {
                ctor.params.saturating_add(ctor.fields)
            }
            Some(Kind::Recursor(at)) => {
                let rec = self.recursor(at).ok_or(Fail::Invalid)?;
                if !(rec.eta || rec.k) || rec.rules.is_empty() {
                    return Ok(false);
                }
                rec.major.saturating_add(1)
            }
            _ => return Ok(false),
        };
        run_partial_eta(self, a, b, wanted)
    }

    pub(super) fn unit_eta(&mut self, a: Val, b: Val) -> Res<bool> {
        let ty = self.infer(a)?;
        if !self.unit_like(ty)? {
            return Ok(false);
        }
        let other = self.infer(b)?;
        self.conv(ty, other)
    }

    pub(super) fn unit_like(&mut self, ty: Val) -> Res<bool> {
        let known = self.caches.get(Side::Unit, ty);
        if known != Val::NONE {
            return Ok(known == Val(2));
        }
        let value = self.nested(|core, _| core.unit_step(ty))?;
        self.caches
            .set(Side::Unit, ty, Val(if value { 2 } else { 1 }));
        Ok(value)
    }

    fn unit_step(&mut self, mut cur: Val) -> Res<bool> {
        const MAX_MEMO: usize = 4096;
        let mut seen = Vec::new();
        let value = loop {
            self.tick()?;
            let at = self.whnf(cur, Mode::Full)?;
            if !self.v320 || !matches!(self.heap.cell(at), Cell::Pi { .. } | Cell::PiOf(_)) {
                break self.unit_inductive(at)?;
            }
            let domain = self.domain(at)?;
            let local = self.open_with(&[at], domain)?;
            cur = self.codomain(at, local)?;
            let known = self.caches.get(Side::Unit, cur);
            if known != Val::NONE {
                break known == Val(2);
            }
            if self.caches.enabled(6) && seen.len() < MAX_MEMO {
                seen.push(cur);
            }
        };
        for inner in seen.into_iter().rev() {
            self.caches
                .set(Side::Unit, inner, Val(if value { 2 } else { 1 }));
        }
        Ok(value)
    }
}

impl nat_offset::Host for Core<'_> {
    fn zero(&self, at: Val) -> bool {
        self.nat_literal(at)
            .map_or_else(|| self.is_word(at, Word::Zero), Nat::is_zero)
    }
    fn nat_literal(&self, at: Val) -> Option<&Nat> {
        Self::nat_literal(self, at)
    }
    fn succ_arg(&self, at: Val) -> Option<Val> {
        Self::succ_arg(self, at)
    }
    fn tick(&mut self) -> Res<()> {
        Self::tick(self)
    }
    fn nat_value(&mut self, value: Nat) -> Res<Val> {
        Self::nat_value(self, value)
    }
    fn conv(&mut self, a: Val, b: Val) -> Res<bool> {
        Self::conv(self, a, b)
    }
}

impl arg_probe::Host for Core<'_> {
    fn parts(&self) -> (&Heap<'_>, u64) {
        (&self.heap, self.ceiling.saturating_sub(self.steps))
    }
    fn spend(&mut self, cost: u64) -> Res<()> {
        Self::spend(self, cost)
    }
    fn attempt(&mut self, b: u64, f: impl FnOnce(&mut Self) -> Res<bool>) -> Res<Option<bool>> {
        Self::attempt(self, b, f)
    }
}

impl<'a> binder_cache::Host<'a> for Core<'a> {
    fn parts(
        &mut self,
    ) -> (
        &mut Heap<'a>,
        &super::super::recall::Fixed,
        (&super::super::table::Memo, &super::super::table::Memo),
        (bool, bool, u64),
    ) {
        let c = &self.caches;
        let mode = (c.enabled(4), c.pending.is_none(), c.recall.evictions);
        (&mut self.heap, &self.fixed, (&c.rooted, &c.conv), mode)
    }
    fn tick(&mut self) -> Res<()> {
        Self::tick(self)
    }
    fn eval(&mut self, term: super::super::term::TermId, scope: &Scope) -> Res<Val> {
        Self::eval(self, term, scope)
    }
    fn conv(&mut self, a: Val, b: Val) -> Res<bool> {
        Self::conv(self, a, b)
    }
    #[cfg(feature = "verify-caches")]
    fn audit(&self, site: Site, claim: &Claim<'_>) {
        Self::audit(self, site, claim);
    }
}

impl<'a> EtaEnv<'a> for Core<'a> {
    fn heap(&self) -> &Heap<'a> {
        &self.heap
    }
    fn heap_mut(&mut self) -> &mut Heap<'a> {
        &mut self.heap
    }
    fn tick(&mut self) -> Res<()> {
        Self::tick(self)
    }
    fn pay(&mut self, count: usize) -> Res<()> {
        Self::pay(self, count)
    }
    fn infer(&mut self, at: Val) -> Res<Val> {
        Self::infer(self, at)
    }
    fn as_pi(&mut self, at: Val) -> Res<Option<Val>> {
        Self::as_pi(self, at)
    }
    fn eval(&mut self, term: super::super::term::TermId, scope: &Scope) -> Res<Val> {
        Self::eval(self, term, scope)
    }
    fn domain(&mut self, at: Val) -> Res<Val> {
        Self::domain(self, at)
    }
    fn codomain(&mut self, at: Val, value: Val) -> Res<Val> {
        Self::codomain(self, at, value)
    }
    fn conv(&mut self, a: Val, b: Val) -> Res<bool> {
        Self::conv(self, a, b)
    }
    fn applied(&mut self, target: Val, arg: Val) -> Res<Val> {
        Self::applied(self, target, arg)
    }
}
