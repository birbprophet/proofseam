use alloc::vec::Vec;

use super::constant::{Kind, Proof, Traits};
use super::fail::{Code, Fail, Res};
use super::state::{Core, Mode, Side};
use super::table::pair;
use super::tally::{Event, hit};
use super::term::Node;
use super::value::{Cell, Val};
use super::words::Word;
use crate::level::NameId;
use crate::nat::Nat;

#[derive(Clone, Copy)]
struct Look {
    name: NameId,
    levels: u32,
    kind: Kind,
    proof: Proof,
}

const ALIGN_BUDGET: u64 = 1 << 12;
const SAME_BUDGET: u64 = 1 << 20;
const HEAVY_STEPS: u64 = ALIGN_BUDGET >> 1;
const REFUTED: u64 = 0;
const HEAVY: u64 = 1;
const LEAST_BUDGET: u64 = 1 << 8;
const MOST_WASTED: u64 = 1 << 23;
pub(super) const NATIVE_BUDGET: u64 = 1 << 16;
const SUM_BUDGET: u64 = 1 << 12;
const SUM_UNFOLDS: u32 = 4;
const RETURN_UNFOLDS: u32 = 4;

const NAMELESS: NameId = NameId(u32::MAX);

enum Step {
    Decided(bool),
    Stuck(Val, Val),
}

fn key(a: Val, b: Val) -> u64 {
    if a <= b {
        pair(a.0, b.0)
    } else {
        pair(b.0, a.0)
    }
}

fn failed_key(a: Val, b: Val) -> u64 {
    if a <= b {
        pair(b.0, a.0)
    } else {
        pair(a.0, b.0)
    }
}

impl Core<'_> {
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

    fn decide(&mut self, a: Val, b: Val) -> Res<Option<bool>> {
        if a == b {
            return Ok(Some(true));
        }
        match (self.heap.cell(a), self.heap.cell(b)) {
            (Cell::Sort(left), Cell::Sort(right)) => self.levels_equal(left, right).map(Some),
            (Cell::Nat(left), Cell::Nat(right)) => self.nats_equal(left, right).map(Some),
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

    fn nats_equal(&self, left: u32, right: u32) -> Res<bool> {
        let terms = &self.heap.terms;
        let first = terms.nat_value(left).ok_or(Fail::Invalid)?;
        let second = terms.nat_value(right).ok_or(Fail::Invalid)?;
        Ok(left == right || first == second)
    }

    fn binders(&mut self, a: Val, b: Val) -> Res<bool> {
        self.tick()?;
        let (
            Cell::Lam { term: left, .. } | Cell::Pi { term: left, .. },
            Cell::Lam { term: right, .. } | Cell::Pi { term: right, .. },
        ) = (self.heap.cell(a), self.heap.cell(b))
        else {
            let domain = self.domain(a)?;
            let expected = self.domain(b)?;
            if !self.conv(domain, expected)? {
                return Ok(false);
            }
            let local = self.open_with(&[a, b], domain)?;
            let first = self.codomain(a, local)?;
            let second = self.codomain(b, local)?;
            return self.conv(first, second);
        };
        let start = self.heap.vars_len();
        let (mut left, mut right) = (left, right);
        let mut scope = self.heap.opened(a)?;
        let mut frame = self.heap.opened(b)?;
        let mut level = self.heap.level(a).max(self.heap.level(b));
        while let (Node::Pi(ty, body), Node::Pi(own, inner))
        | (Node::Lam(ty, body), Node::Lam(own, inner)) = (self.node(left), self.node(right))
        {
            self.tick()?;
            let domain = self.eval(ty, &scope)?;
            let expected = self.eval(own, &frame)?;
            if !self.conv(domain, expected)? {
                return Ok(false);
            }
            let used =
                self.heap.terms.get(body).uses_bound() || self.heap.terms.get(inner).uses_bound();
            let local = if used {
                level = level.max(self.heap.level(domain));
                let local = self.heap.local(level, domain)?;
                level = level.checked_add(1).ok_or(Fail::Nodes)?;
                local
            } else {
                Val::NONE
            };
            scope = self.heap.bind(&scope, local)?;
            frame.top = scope.top;
            frame.count = scope.count;
            left = body;
            right = inner;
        }
        let first = self.eval(left, &scope)?;
        let second = self.eval(right, &frame)?;
        self.heap.vars.truncate(start);
        self.conv(first, second)
    }

    fn look(&self, at: Val) -> Res<Look> {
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
        budget: u64,
        f: impl FnOnce(&mut Self) -> Res<bool>,
    ) -> Res<Option<bool>> {
        let budget = if self.wasted > MOST_WASTED {
            budget.min(LEAST_BUDGET)
        } else {
            budget
        };
        let start = self.steps;
        let result = self.attempt(budget, f)?;
        if result.is_none() && self.ceiling == self.limits.max_steps {
            let spent = self.steps.wrapping_sub(start);
            self.wasted = self.wasted.saturating_add(spent);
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

    fn unfold(&mut self, at: Val, look: &Look) -> Res<(Val, Look)> {
        let (Kind::Definition { value, .. } | Kind::Theorem { value }) = look.kind else {
            return Err(Fail::Invalid.into());
        };
        let known = self.caches.get(Side::Unfold, at);
        let result = if known == Val::NONE {
            let arity = self.arity(at);
            let result = self
                .nested(|core, base| {
                    let start = if let Kind::Definition { method, .. } = look.kind
                        && method != 0
                        && arity >= method
                    {
                        let mut prefix = at;
                        for _ in method..arity {
                            let Cell::App(f, a) = core.heap.cell(prefix) else {
                                return Err(Fail::Invalid.into());
                            };
                            core.args.push(a);
                            prefix = f;
                        }
                        core.method(prefix, look.name, look.levels, value)?
                    } else {
                        core.spread(at);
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

    fn returns(&mut self, at: Val, look: &Look, goal: Val) -> Res<bool> {
        let reached = self.attempt(ALIGN_BUDGET, |core| {
            let mut rest = at;
            loop {
                core.tick()?;
                let Cell::App(f, arg) = core.heap.cell(rest) else {
                    return Ok(false);
                };
                if arg == goal {
                    break;
                }
                rest = f;
            }
            let (mut next, mut look) = (at, *look);
            for _ in 0..RETURN_UNFOLDS {
                if core.rank(&look).is_none() {
                    break;
                }
                (next, look) = core.unfold(next, &look)?;
                if next == goal {
                    return Ok(true);
                }
            }
            Ok(false)
        })?;
        Ok(reached == Some(true))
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
        if next == at {
            return Ok(None);
        }
        Ok(Some((next, self.look(next)?)))
    }

    fn lazy_delta(&mut self, a: Val, b: Val) -> Res<Step> {
        let (mut a, mut b) = (a, b);
        let mut left = self.look(a)?;
        let mut right = self.look(b)?;
        let mut heavy = (false, false);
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
                    && ((first < second && self.returns(a, &left, b)?)
                        || (second < first && self.returns(b, &right, a)?))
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
                && let Cell::App(inner, right) = self.heap.cell(next)
                && let Cell::App(head, left) = self.heap.cell(inner)
                && head == self.heap.head(next)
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
        let base = self.args.len();
        let (mut a, mut b) = (a, b);
        while a != b {
            match (self.heap.cell(a), self.heap.cell(b)) {
                (Cell::App(first, left), Cell::App(second, right)) => {
                    self.args.push(left);
                    self.args.push(right);
                    a = first;
                    b = second;
                }
                (Cell::App(..), _) | (_, Cell::App(..)) => {
                    self.args.truncate(base);
                    return Ok(false);
                }
                _ => break,
            }
        }
        let mut skip = self.constant(name).map_or(0, |c| c.skip);
        if skip != 0 {
            for _ in 0..self.arity(a) {
                skip = skip.wrapping_shr(1);
            }
        }
        while self.args.len() > base {
            let right = self.args.pop().ok_or(Fail::Invalid)?;
            let left = self.args.pop().ok_or(Fail::Invalid)?;
            let skipped = skip & 1 != 0;
            skip = skip.wrapping_shr(1);
            if !skipped && !self.conv(left, right)? {
                self.args.truncate(base);
                return Ok(false);
            }
        }
        Ok(true)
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

    fn zero(&self, at: Val) -> bool {
        self.nat_literal(at)
            .map_or_else(|| self.is_word(at, Word::Zero), Nat::is_zero)
    }

    fn predecessor(&mut self, at: Val, look: &Look) -> Res<Option<Val>> {
        if let Some(value) = self.nat_literal(at) {
            return value.pred().map(|pred| self.nat_value(pred)).transpose();
        }
        if self.is(look.name, Word::Succ) {
            return Ok(self.succ_arg(at));
        }
        Ok(None)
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
        if self.zero(a) && self.zero(b) {
            return Ok(Some(true));
        }
        let (mut a, mut b) = (a, b);
        let (mut left, mut right) = (*left, *right);
        let mut stripped = false;
        while !(self.nat_literal(a).is_some() && self.nat_literal(b).is_some()) {
            let Some(first) = self.predecessor(a, &left)? else {
                break;
            };
            let Some(second) = self.predecessor(b, &right)? else {
                break;
            };
            self.tick()?;
            a = first;
            b = second;
            stripped = true;
            if a == b {
                return Ok(Some(true));
            }
            left = self.look(a)?;
            right = self.look(b)?;
        }
        if stripped {
            return self.conv(a, b).map(Some);
        }
        Ok(None)
    }

    fn text_equal(&mut self, literal: Val, other: Val, look: &Look) -> Res<bool> {
        let cell = self.heap.cell(literal);
        if !self.is(look.name, Word::OfList) || !matches!(cell, Cell::Str(_)) {
            return Ok(false);
        }
        let text = self.literal_form(cell)?;
        self.spines(text, other, look.name)
    }

    fn eta(&mut self, a: Val, b: Val) -> Res<bool> {
        if !matches!(self.heap.cell(a), Cell::Lam { .. })
            || matches!(self.heap.cell(b), Cell::Lam { .. })
        {
            return Ok(false);
        }
        let domain = self.domain(a)?;
        let other = self.infer(b)?;
        let Some(other) = self.as_pi(other)? else {
            return Ok(false);
        };
        let expected = self.domain(other)?;
        if !self.conv(domain, expected)? {
            return Ok(false);
        }
        let local = self.open_with(&[a, b], domain)?;
        let left = self.codomain(a, local)?;
        let right = self.heap.app(b, local)?;
        self.conv(left, right)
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
        self.spread(a);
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
        if self.arity(a) >= wanted {
            return Ok(false);
        }
        let ty = self.infer(a)?;
        let other = self.infer(b)?;
        if !self.conv(ty, other)? {
            return Ok(false);
        }
        let Some(ty) = self.as_pi(ty)? else {
            return Ok(false);
        };
        let domain = self.domain(ty)?;
        let local = self.open_with(&[a, b], domain)?;
        let left = self.heap.app(a, local)?;
        let right = self.heap.app(b, local)?;
        self.conv(left, right)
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
