mod arg_probe;
mod binder_cache;
mod nat_offset;

use alloc::vec::Vec;
use arg_probe::ArgProbe;

use super::constant::{Kind, Proof, Traits};
use super::fail::{Code, Fail, Res};
use super::state::{Core, Mode, Side};
use super::tally::{Event, hit};
use super::value::{
    Cell, EtaEnv, Heap, Scope, Val, failed_key, pair_key as key, run_eta, run_partial_eta,
};
use super::words::Word;
use crate::level::NameId;
use crate::nat::Nat;

#[derive(Clone, Copy)]
pub(super) struct Look {
    name: NameId,
    levels: u32,
    kind: Kind,
    proof: Proof,
}

pub(super) const ALIGN_BUDGET: u64 = 1 << 12;
const SAME_BUDGET: u64 = 1 << 20;
const HEAVY_STEPS: u64 = ALIGN_BUDGET >> 1;
const REFUTED: u64 = 0;
const HEAVY: u64 = 1;
const LEAST_BUDGET: u64 = 1 << 8;
const MOST_WASTED: u64 = 1 << 23;
pub(super) const NATIVE_BUDGET: u64 = 1 << 16;
const SUM_BUDGET: u64 = 1 << 12;
const SUM_UNFOLDS: u32 = 4;

const NAMELESS: NameId = NameId(u32::MAX);

enum Step {
    Decided(bool),
    Stuck(Val, Val),
}

impl Core<'_> {
    #[inline(never)]
    pub(super) fn conv(&mut self, a: Val, b: Val) -> Res<bool> {
        if a == b {
            return Ok(true);
        }
        hit(Event::ConvCall);
        let key = key(a, b);
        if let Some(known) = self.caches.conv.get(key) {
            hit(Event::ConvCached);
            return Ok(known != 0);
        }
        let start = self.steps;
        let result = self.nested(|core, _| core.compare(a, b));
        if result == Err(Code::BUDGET) && self.steps.saturating_sub(start) >= HEAVY_STEPS {
            let probed = failed_key(a, b);
            if self.caches.conv.get(probed).is_none() {
                self.caches.conv.set(probed, HEAVY);
            }
        }
        let equal = result?;
        self.caches.conv.set(key, u64::from(equal));
        Ok(equal)
    }

    #[inline(never)]
    fn decide(&mut self, a: Val, b: Val) -> Res<Option<bool>> {
        if a == b {
            return Ok(Some(true));
        }
        match (self.heap.cell(a), self.heap.cell(b)) {
            (Cell::Sort(left), Cell::Sort(right)) => self.levels_equal(left, right).map(Some),
            (Cell::Nat(left), Cell::Nat(right)) => self.heap.nats_equal(left, right).map(Some),
            (Cell::Str(left), Cell::Str(right)) | (Cell::Bytes(left), Cell::Bytes(right)) => {
                Ok(Some(left == right))
            }
            (Cell::Sort(_), Cell::Pi { .. } | Cell::PiOf(_))
            | (Cell::Pi { .. } | Cell::PiOf(_), Cell::Sort(_)) => Ok(Some(false)),
            (Cell::Pi { .. } | Cell::PiOf(_), Cell::Pi { .. } | Cell::PiOf(_))
            | (Cell::Lam { .. }, Cell::Lam { .. }) => self.binders(a, b).map(Some),
            _ => Ok(None),
        }
    }

    fn binders(&mut self, a: Val, b: Val) -> Res<bool> {
        self.tick()?;
        let (
            Cell::Lam { term: left, .. } | Cell::Pi { term: left, .. },
            Cell::Lam { term: right, .. } | Cell::Pi { term: right, .. },
        ) = (self.heap.cell(a), self.heap.cell(b))
        else {
            let (dom, exp) = (self.domain(a)?, self.domain(b)?);
            if !self.conv(dom, exp)? {
                return Ok(false);
            }
            let local = self.open_with(&[a, b], dom)?;
            let (first, second) = (self.codomain(a, local)?, self.codomain(b, local)?);
            return self.conv(first, second);
        };
        binder_cache::run(self, a, b, left, right)
    }

    #[inline(never)]
    pub(super) fn look(&self, at: Val) -> Res<Look> {
        let mut look = Look {
            name: NAMELESS,
            levels: 0,
            kind: Kind::Opaque,
            proof: Proof::Maybe,
        };
        match self.heap.cell(self.heap.head(at)) {
            Cell::Const { name, levels } => {
                let constant = self.constant(name).ok_or(Fail::Unknown(name))?;
                look.name = name;
                look.levels = levels;
                look.kind = constant.kind;
                look.proof = constant.proof;
            }
            Cell::Sort(_)
            | Cell::Pi { .. }
            | Cell::PiOf(_)
            | Cell::Nat(_)
            | Cell::Str(_)
            | Cell::Bytes(_) => look.proof = Proof::Never,
            _ => {}
        }
        Ok(look)
    }

    #[inline(never)]
    fn irrelevant(&mut self, a: Val, b: Val) -> Res<Option<bool>> {
        let left = self.look(a)?.proof;
        if left == Proof::Never || self.look(b)?.proof == Proof::Never {
            return Ok(None);
        }
        let ty = self.infer(a)?;
        if left == Proof::Maybe && !self.is_prop(ty)? {
            return Ok(None);
        }
        let other = self.infer(b)?;
        self.conv(ty, other).map(Some)
    }

    fn shortcut(
        &mut self,
        mut budget: u64,
        f: impl FnOnce(&mut Self) -> Res<bool>,
    ) -> Res<Option<bool>> {
        if self.wasted > MOST_WASTED {
            budget = budget.min(LEAST_BUDGET);
        }
        let (start, result) = (self.steps, self.attempt(budget, f)?);
        if result.is_none() && self.ceiling == self.limits.max_steps {
            self.wasted = self.wasted.saturating_add(self.steps.wrapping_sub(start));
        }
        Ok(result)
    }

    fn is_word(&self, at: Val, word: Word) -> bool {
        matches!(self.heap.cell(at), Cell::Const { name, .. } if self.is(name, word))
    }

    fn is_true(&self, at: Val) -> bool {
        self.certified(Word::Bool)
            && matches!(self.heap.cell(at), Cell::Const { name, levels: 0 } if self.is(name, Word::True))
    }

    #[inline(never)]
    fn aligned(&mut self, a: Val, b: Val) -> Res<bool> {
        if self.caches.conv.get(failed_key(a, b)).is_some() {
            return Ok(false);
        }
        let (first, second) = (self.heap.head(a), self.heap.head(b));
        let result = match (self.heap.cell(first), self.heap.cell(second)) {
            (
                Cell::Const { name, levels },
                Cell::Const {
                    name: other,
                    levels: others,
                },
            ) if name == other && a != first && b != second => {
                if !self.lists_equal(levels, others)? {
                    return Ok(false);
                }
                self.shortcut(ALIGN_BUDGET, |core| core.spines(a, b, name))?
            }
            (
                Cell::Proj { name, idx, value },
                Cell::Proj {
                    name: other,
                    idx: at,
                    value: inner,
                },
            ) if name == other && idx == at => self.shortcut(ALIGN_BUDGET, |core| {
                Ok(core.conv(value, inner)? && core.spines(a, b, NAMELESS)?)
            })?,
            _ => return Ok(false),
        };
        if result != Some(true) {
            hit(Event::ConvAlignedFailed);
        }
        Ok(result.unwrap_or(false))
    }

    #[inline(never)]
    fn compare(&mut self, a: Val, b: Val) -> Res<bool> {
        self.tick()?;
        hit(Event::ConvCompare);
        if let Some(result) = self.decide(a, b)? {
            hit(Event::ConvDecided);
            return Ok(result);
        }
        if self.look(a)?.proof == Proof::Always
            && let Some(result) = self.irrelevant(a, b)?
        {
            hit(Event::ConvProof);
            return Ok(result);
        }
        if self.aligned(a, b)? {
            hit(Event::ConvAligned);
            return Ok(true);
        }
        for (value, goal) in [(a, b), (b, a)] {
            if self.is_true(goal) && self.heap.level(value) == 0 {
                let value = self.whnf(value, Mode::Full)?;
                if self.is_true(value) {
                    return Ok(true);
                }
            }
        }
        if let Some(result) = self.irrelevant(a, b)? {
            hit(Event::ConvProof);
            return Ok(result);
        }
        let left = self.whnf(a, Mode::Cheap)?;
        let right = self.whnf(b, Mode::Cheap)?;
        if (left != a || right != b)
            && let Some(result) = self.decide(left, right)?
        {
            hit(Event::ConvCheap);
            return Ok(result);
        }
        let (left, right) = match self.lazy_delta(left, right)? {
            Step::Decided(result) => {
                hit(Event::ConvDelta);
                return Ok(result);
            }
            Step::Stuck(left, right) => (left, right),
        };
        if self.congruent(left, right)? {
            hit(Event::ConvCongruent);
            return Ok(true);
        }
        hit(Event::ConvLate);
        let next = self.whnf(left, Mode::Core)?;
        let other = self.whnf(right, Mode::Core)?;
        if next != left || other != right {
            return self.conv(next, other);
        }
        Ok(self.eta(left, right)?
            || self.eta(right, left)?
            || self.struct_eta(left, right)?
            || self.struct_eta(right, left)?
            || self.partial_eta(left, right)?
            || self.partial_eta(right, left)?
            || self.unit_eta(left, right)?)
    }

    const fn rank(&self, look: &Look) -> Option<u64> {
        match look.kind {
            Kind::Definition { rank, .. } => Some(rank),
            Kind::Theorem { .. } if !self.v320 => Some(0),
            _ => None,
        }
    }

    #[inline(never)]
    fn unfold(&mut self, at: Val, look: &Look) -> Res<(Val, Look)> {
        let (Kind::Definition { value, .. } | Kind::Theorem { value }) = look.kind else {
            return Err(Fail::Invalid.into());
        };
        let known = self.caches.get(Side::Unfold, at);
        let result = if known == Val::NONE {
            let arity = self.arity(at);
            let result = self
                .nested(|core, base| {
                    core.spread(at)?;
                    let start = if let Kind::Definition { method, .. } = look.kind
                        && method != 0
                        && arity >= method
                    {
                        core.args
                            .truncate(base.saturating_add(arity.wrapping_sub(method)));
                        let prefix = core.heap.prefix(at, method)?;
                        core.method(prefix, look.name, look.levels, value)?
                    } else {
                        core.expand(look.name, look.levels, value, base, None)?
                            .value()
                    };
                    core.run(start, base, Mode::Cheap, None)
                })?
                .value();
            self.caches.set(Side::Unfold, at, result);
            result
        } else {
            known
        };
        Ok((result, self.look(result)?))
    }

    fn returns_with(&mut self, p: &mut ArgProbe, at: Val, lk: &Look, to: Val) -> Res<bool> {
        arg_probe::run(self, p, at, *lk, to, ALIGN_BUDGET, |c, v, l| {
            c.rank(l).is_some().then(|| c.unfold(v, l)).transpose()
        })
    }

    #[cfg(test)]
    pub(super) fn returns(&mut self, at: Val, look: &Look, goal: Val) -> Res<bool> {
        self.returns_with(&mut ArgProbe::new(), at, look, goal)
    }

    const fn compares_first(look: &Look) -> bool {
        matches!(look.kind, Kind::Definition { method, .. } if method != 0)
    }

    fn unfold_all(&mut self, at: Val, look: &Look, target: Val, other: &Look) -> Res<(Val, Look)> {
        let fixed = matches!(other.kind, Kind::Constructor(_) | Kind::Inductive(_))
            || matches!(
                self.heap.cell(target),
                Cell::Nat(_) | Cell::Sort(_) | Cell::Pi { .. } | Cell::PiOf(_)
            );
        if fixed {
            let next = self.whnf(at, Mode::Full)?;
            if next != at {
                return Ok((next, self.look(next)?));
            }
        }
        self.unfold(at, look)
    }

    fn projected(&mut self, at: Val) -> Res<Option<(Val, Look)>> {
        if !matches!(self.heap.cell(self.heap.head(at)), Cell::Proj { .. }) {
            return Ok(None);
        }
        let next = self.whnf(at, Mode::Core)?;
        (next != at)
            .then(|| self.look(next).map(|l| (next, l)))
            .transpose()
    }

    fn lazy_delta(&mut self, a: Val, b: Val) -> Res<Step> {
        let (mut a, mut b) = (a, b);
        let mut left = self.look(a)?;
        let mut right = self.look(b)?;
        let (mut heavy, mut probes) = ((false, false), (ArgProbe::new(), ArgProbe::new()));
        loop {
            self.tick()?;
            if let Some(result) = self.offset(a, &left, b, &right)? {
                return Ok(Step::Decided(result));
            }
            for (at, look, other, heavy) in
                [(a, &left, b, &mut heavy.0), (b, &right, a, &mut heavy.1)]
            {
                if *heavy {
                    continue;
                }
                match self.attempt(NATIVE_BUDGET, |core| core.native_try(at, look.kind))? {
                    Some(Some(value)) => return self.conv(value, other).map(Step::Decided),
                    Some(None) => {
                        if self.outgrows(at, look.kind, other)? {
                            return Ok(Step::Decided(false));
                        }
                    }
                    None => *heavy = true,
                }
            }
            if self.text_equal(a, b, &right)? || self.text_equal(b, a, &left)? {
                return Ok(Step::Decided(true));
            }
            let (first, second) = (self.rank(&left), self.rank(&right));
            if first.is_none() && second.is_none() {
                return Ok(Step::Stuck(a, b));
            }
            if first.is_none()
                && let Some(next) = self.projected(a)?
            {
                (a, left) = next;
            } else if second.is_none()
                && let Some(next) = self.projected(b)?
            {
                (b, right) = next;
            } else {
                if self.is(left.name, Word::Add)
                    && left.name == right.name
                    && let Some(result) = self.same_sum(a, b)?
                {
                    return Ok(Step::Decided(result));
                }
                if first == second
                    && left.name == right.name
                    && (first != Some(u64::MAX) || Self::compares_first(&left))
                    && self.same_head(a, b, &left, &right)?
                {
                    return Ok(Step::Decided(true));
                }
                let (old, other) = (a, b);
                let lone = first.is_none() || second.is_none();
                if !lone
                    && ((first < second && self.returns_with(&mut probes.0, a, &left, b)?)
                        || (second < first && self.returns_with(&mut probes.1, b, &right, a)?))
                {
                    return Ok(Step::Decided(true));
                }
                let turns = if heavy.0 != heavy.1 && !lone {
                    (heavy.1, heavy.0)
                } else {
                    (first >= second, second >= first)
                };
                if turns.0 {
                    if heavy.0
                        && let Some(value) = self.native_try(a, left.kind)?
                    {
                        return self.conv(value, b).map(Step::Decided);
                    }
                    (a, left) = if lone {
                        self.unfold_all(a, &left, b, &right)?
                    } else {
                        self.unfold(a, &left)?
                    };
                    heavy.0 = false;
                }
                if turns.1 {
                    if heavy.1
                        && let Some(value) = self.native_try(other, right.kind)?
                    {
                        return self.conv(a, value).map(Step::Decided);
                    }
                    (b, right) = if lone {
                        self.unfold_all(other, &right, old, &left)?
                    } else {
                        self.unfold(other, &right)?
                    };
                    heavy.1 = false;
                }
            }
            if let Some(result) = self.decide(a, b)? {
                return Ok(Step::Decided(result));
            }
        }
    }

    fn same_sum(&mut self, a: Val, b: Val) -> Res<Option<bool>> {
        if !self.certified(Word::Add) {
            return Ok(None);
        }
        let equal = self.attempt(SUM_BUDGET, |core| {
            let (left, first) = core.addends(a)?;
            let (right, second) = core.addends(b)?;
            if first != second {
                return Ok((left == right).then_some(false));
            }
            if first.is_zero() {
                return Ok(None);
            }
            Ok(core.conv(left, right)?.then_some(true))
        })?;
        Ok(equal.flatten())
    }

    fn addends(&mut self, at: Val) -> Res<(Val, Nat)> {
        let mut total = Nat::ZERO;
        let mut base = at;
        let (mut next, mut opened) = (at, 0_u32);
        while opened < SUM_UNFOLDS {
            self.tick()?;
            let look = self.look(next)?;
            if self.is(look.name, Word::Add)
                && let &[right, left] = self.heap.args(next)
            {
                if self.heap.level(right) != 0 {
                    break;
                }
                let Some(value) = self.eval_nat(right)? else {
                    break;
                };
                total = total.add(&value);
                (base, next, opened) = (left, left, 0);
                continue;
            }
            match look.kind {
                Kind::Definition { rank, method, .. } if rank == u64::MAX || method != 0 => {
                    (next, _) = self.unfold(next, &look)?;
                    opened = opened.saturating_add(1);
                }
                _ => break,
            }
        }
        Ok((base, total))
    }

    fn same_head(&mut self, a: Val, b: Val, left: &Look, right: &Look) -> Res<bool> {
        if !self.lists_equal(left.levels, right.levels)? {
            return Ok(false);
        }
        let failed = failed_key(a, b);
        if self.caches.conv.get(failed) == Some(REFUTED) {
            return Ok(false);
        }
        hit(Event::SameHead);
        let equal = self.shortcut(SAME_BUDGET, |core| core.spines(a, b, left.name))?;
        if equal != Some(true) {
            hit(Event::SameHeadFailed);
        }
        if equal == Some(false) {
            self.caches.conv.set(failed, REFUTED);
        }
        Ok(equal == Some(true))
    }

    fn spines(&mut self, a: Val, b: Val, name: NameId) -> Res<bool> {
        let count = self.arity(a);
        if a == b || count != self.arity(b) {
            return Ok(a == b);
        }
        self.walk(count)?;
        let skip = self.constant(name).map_or(0, |c| c.skip);
        let (mut left, mut right, mut peeled) = (a, b, Vec::new());
        while left != right
            && let Cell::AppStep { prev: l, arg, .. } = self.heap.cell(left)
            && let Cell::AppStep { prev, arg: y, .. } = self.heap.cell(right)
        {
            if l == prev && peeled.is_empty() {
                return self.agrees(skip, count.saturating_sub(1), arg, y);
            }
            peeled.push((arg, y));
            (left, right) = (l, prev);
        }
        let rest = count.saturating_sub(peeled.len());
        for (past, at) in (0..rest).rev().zip(0..).filter(|_| left != right) {
            let x = self.heap.app_arg(left, past).ok_or(Fail::Invalid)?;
            let y = self.heap.app_arg(right, past).ok_or(Fail::Invalid)?;
            if !self.agrees(skip, at, x, y)? {
                return Ok(false);
            }
        }
        for (at, &(x, y)) in (rest..count).zip(peeled.iter().rev()) {
            if !self.agrees(skip, at, x, y)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn agrees(&mut self, skip: u64, at: usize, left: Val, right: Val) -> Res<bool> {
        let bit = u32::try_from(at).ok().and_then(|at| skip.checked_shr(at));
        Ok(bit.is_some_and(|bit| bit & 1 != 0) || left == right || self.conv(left, right)?)
    }

    fn congruent(&mut self, a: Val, b: Val) -> Res<bool> {
        let (left, right) = (self.heap.head(a), self.heap.head(b));
        match (self.heap.cell(left), self.heap.cell(right)) {
            (
                Cell::Const { name, levels },
                Cell::Const {
                    name: other,
                    levels: others,
                },
            ) if name == other => Ok(self.lists_equal(levels, others)? && self.spines(a, b, name)?),
            (
                Cell::Proj { name, idx, value },
                Cell::Proj {
                    name: other,
                    idx: at,
                    value: inner,
                },
            ) if name == other && idx == at => {
                Ok(self.conv(value, inner)? && self.spines(a, b, NAMELESS)?)
            }
            (Cell::Local { .. }, Cell::Local { .. }) => {
                Ok(left == right && self.spines(a, b, NAMELESS)?)
            }
            _ => Ok(false),
        }
    }

    fn offset(&mut self, a: Val, left: &Look, b: Val, right: &Look) -> Res<Option<bool>> {
        let counts = |look: &Look| {
            look.name == NAMELESS
                || self.is(look.name, Word::Succ)
                || self.is(look.name, Word::Zero)
        };
        if !self.certified(Word::Nat) || !counts(left) || !counts(right) {
            return Ok(None);
        }
        nat_offset::run(self, a, b)
    }

    fn text_equal(&mut self, literal: Val, other: Val, look: &Look) -> Res<bool> {
        if !self.is(look.name, Word::OfList) || !matches!(self.heap.cell(literal), Cell::Str(_)) {
            return Ok(false);
        }
        let text = self.literal_form(literal)?;
        self.spines(text, other, look.name)
    }

    fn eta(&mut self, a: Val, b: Val) -> Res<bool> {
        run_eta(self, a, b)
    }

    fn struct_eta(&mut self, a: Val, b: Val) -> Res<bool> {
        let Some(ctor) = self.as_ctor(a) else {
            return Ok(false);
        };
        if !self
            .inductive(ctor.induct)
            .is_some_and(|i| i.traits.has(Traits::ETA))
        {
            return Ok(false);
        }
        let base = self.args.len();
        self.spread(a)?;
        let args: Vec<Val> = self.args.drain(base..).collect();
        if args.len() != ctor.params.saturating_add(ctor.fields) {
            return Ok(false);
        }
        let ty = self.infer(a)?;
        let other = self.infer(b)?;
        if !self.conv(ty, other)? {
            return Ok(false);
        }
        for (idx, &arg) in (0_u32..).zip(args.iter().rev().skip(ctor.params)) {
            let field = self.projection(ctor.induct, idx, b)?;
            if !self.conv(arg, field)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn partial_eta(&mut self, a: Val, b: Val) -> Res<bool> {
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

    fn unit_eta(&mut self, a: Val, b: Val) -> Res<bool> {
        let ty = self.infer(a)?;
        if !self.unit_like(ty)? {
            return Ok(false);
        }
        let other = self.infer(b)?;
        self.conv(ty, other)
    }

    fn unit_like(&mut self, ty: Val) -> Res<bool> {
        let known = self.caches.get(Side::Unit, ty);
        if known != Val::NONE {
            return Ok(known == Val(2));
        }
        let value = self.nested(|core, _| core.unit_step(ty))?;
        self.caches
            .set(Side::Unit, ty, Val(if value { 2 } else { 1 }));
        Ok(value)
    }

    fn unit_step(&mut self, ty: Val) -> Res<bool> {
        self.tick()?;
        let at = self.whnf(ty, Mode::Full)?;
        if self.v320 && matches!(self.heap.cell(at), Cell::Pi { .. } | Cell::PiOf(_)) {
            let domain = self.domain(at)?;
            let local = self.open_with(&[at], domain)?;
            let inner = self.codomain(at, local)?;
            return self.unit_like(inner);
        }
        let Some((name, levels)) = self.head_const(at) else {
            return Ok(false);
        };
        let Some(info) = self.inductive(name) else {
            return Ok(false);
        };
        let params = info.params;
        let &[ctor] = info.ctors.as_slice() else {
            return Ok(false);
        };
        if !info.traits.has(Traits::ETA) || self.arity(at) != params {
            return Ok(false);
        }
        let Some(Kind::Constructor(shape)) = self.constant(ctor).map(|c| c.kind) else {
            return Err(Fail::Invalid.into());
        };
        if shape.fields != 0 && !self.v320 {
            return Ok(false);
        }
        let mut tail = self.ctor_type(ctor, levels, at)?;
        for _ in 0..shape.fields {
            tail = self.as_pi(tail)?.ok_or(Fail::Invalid)?;
            let domain = self.domain(tail)?;
            if !self.is_prop(domain)? && !self.unit_like(domain)? {
                return Ok(false);
            }
            let local = self.open_with(&[tail], domain)?;
            tail = self.codomain(tail, local)?;
        }
        Ok(true)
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
        &super::recall::Fixed,
        &super::table::Memo,
        &super::table::Memo,
        bool,
    ) {
        let (on, c) = (self.caches.enabled(4), &self.caches);
        (&mut self.heap, &self.fixed, &c.rooted, &c.conv, on)
    }
    fn tick(&mut self) -> Res<()> {
        Self::tick(self)
    }
    fn eval(&mut self, term: super::term::TermId, scope: &Scope) -> Res<Val> {
        Self::eval(self, term, scope)
    }
    fn conv(&mut self, a: Val, b: Val) -> Res<bool> {
        Self::conv(self, a, b)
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
    fn eval(&mut self, term: super::term::TermId, scope: &Scope) -> Res<Val> {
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

#[cfg(test)]
mod app_step_dag_test;
#[cfg(test)]
mod conv_dag_test;
#[cfg(test)]
mod conv_eta_test;
#[cfg(test)]
mod conv_lazy_delta_test;
#[cfg(test)]
mod conv_nat_offset_test;
