use alloc::vec::Vec;
use core::cmp::Ordering;

use super::heap::Clos;
use super::table::index;
use super::term::{Node, TermId};
use super::{Core, Fail, Kind, Mode, Proof, Res, Traits, Word};
use crate::level::NameId;
use crate::nat::Nat;

#[derive(Clone, Copy)]
struct Look {
    head: Clos,
    name: NameId,
    levels: u32,
    kind: Kind,
    proof: Proof,
}

const ALIGN_BUDGET: u64 = 4096;

const NAMELESS: NameId = NameId(u32::MAX);

enum Step {
    Decided(bool),
    Stuck(Clos, Clos),
}

fn ordered(a: Clos, b: Clos) -> (u64, u64) {
    let (first, second) = (a.key(), b.key());
    if first <= second {
        (first, second)
    } else {
        (second, first)
    }
}

impl Core {
    pub(super) fn conv(&mut self, a: Clos, b: Clos) -> Res<bool> {
        if a == b {
            return Ok(true);
        }
        let (a, b) = (self.solid(a)?, self.solid(b)?);
        if a == b {
            return Ok(true);
        }
        let (first, second) = ordered(a, b);
        if let Some(known) = self.caches.conv.get(first, second) {
            return Ok(known != 0);
        }
        let equal = self.nested(|core, _| core.compare(a, b))?;
        self.caches.conv.set(first, second, u32::from(equal));
        Ok(equal)
    }

    fn known_equal(&self, a: Clos, b: Clos) -> bool {
        let (first, second) = ordered(a, b);
        self.caches.conv.get(first, second) == Some(1)
    }

    pub(super) fn same(&mut self, a: Clos, b: Clos, fuel: &mut u32) -> Res<bool> {
        let (mut a, mut b) = (a, b);
        loop {
            if a == b {
                return Ok(true);
            }
            let Some(left) = fuel.checked_sub(1) else {
                return Ok(false);
            };
            *fuel = left;
            if a.as_local().is_some() || b.as_local().is_some() {
                return Ok(false);
            }
            if a.term == b.term && self.heap.same_env(a.term, a.env, b.env) {
                return Ok(true);
            }
            if a.env == 0 && b.env == 0 && self.known_equal(a, b) {
                return Ok(true);
            }
            match (self.node(a.term), self.node(b.term)) {
                (Node::TypeOf(term), _) => {
                    let subject = self.heap.close(term, a.env)?;
                    a = self.infer(subject, false)?;
                }
                (_, Node::TypeOf(term)) => {
                    let subject = self.heap.close(term, b.env)?;
                    b = self.infer(subject, false)?;
                }
                (Node::App(head, last), Node::App(other, end)) => {
                    let left = self.heap.close(head, a.env)?;
                    let right = self.heap.close(other, b.env)?;
                    if !self.same(left, right, fuel)? {
                        return Ok(false);
                    }
                    let left = self.heap.close(last, a.env)?;
                    let right = self.heap.close(end, b.env)?;
                    a = left;
                    b = right;
                }
                (
                    Node::Const { name, levels },
                    Node::Const {
                        name: other,
                        levels: others,
                    },
                ) => {
                    if name != other {
                        return Ok(false);
                    }
                    let left = self.list_at(levels, a.env)?;
                    let right = self.list_at(others, b.env)?;
                    return self.lists_equal(left, right);
                }
                (Node::Sort(left), Node::Sort(right)) => {
                    let left = self.level_at(left, a.env)?;
                    let right = self.level_at(right, b.env)?;
                    return self.levels_equal(left, right);
                }
                (Node::Pi(ty, body), Node::Pi(other, inner))
                | (Node::Lam(ty, body), Node::Lam(other, inner)) => {
                    let domain = self.heap.close(ty, a.env)?;
                    let right = self.heap.close(other, b.env)?;
                    if !self.same(domain, right, fuel)? {
                        return Ok(false);
                    }
                    (a, b) = self.under(a, body, b, inner, domain)?;
                }
                (
                    Node::Proj { name, idx, value },
                    Node::Proj {
                        name: other,
                        idx: at,
                        value: inner,
                    },
                ) => {
                    if name != other || idx != at {
                        return Ok(false);
                    }
                    let left = self.heap.close(value, a.env)?;
                    let right = self.heap.close(inner, b.env)?;
                    a = left;
                    b = right;
                }
                (Node::Nat(left), Node::Nat(right)) => {
                    return self.nats_equal(left, right);
                }
                (Node::Str(left), Node::Str(right)) | (Node::Bytes(left), Node::Bytes(right)) => {
                    return Ok(left == right);
                }
                _ => return Ok(false),
            }
        }
    }

    fn under(
        &mut self,
        a: Clos,
        left: TermId,
        b: Clos,
        right: TermId,
        domain: Clos,
    ) -> Res<(Clos, Clos)> {
        let used = self.heap.terms.get(left).uses(0) || self.heap.terms.get(right).uses(0);
        let local = if used {
            let level = self
                .heap
                .level(a)
                .max(self.heap.level(b))
                .max(self.heap.level(domain));
            Clos::local(self.new_local(level, domain)?)
        } else {
            Clos::closed(self.placeholder)
        };
        let first = self.bind(a.env, left, local)?;
        let second = self.bind(b.env, right, local)?;
        Ok((
            self.heap.close(left, first)?,
            self.heap.close(right, second)?,
        ))
    }

    fn decide(&mut self, a: Clos, b: Clos) -> Res<Option<bool>> {
        if a == b {
            return Ok(Some(true));
        }
        if a.as_local().is_some() || b.as_local().is_some() {
            return Ok(None);
        }
        match (self.node(a.term), self.node(b.term)) {
            (Node::Sort(left), Node::Sort(right)) => {
                let left = self.level_at(left, a.env)?;
                let right = self.level_at(right, b.env)?;
                self.levels_equal(left, right).map(Some)
            }
            (Node::Nat(left), Node::Nat(right)) => self.nats_equal(left, right).map(Some),
            (Node::Str(left), Node::Str(right)) | (Node::Bytes(left), Node::Bytes(right)) => {
                Ok(Some(left == right))
            }
            (Node::Sort(_), Node::Pi(..)) | (Node::Pi(..), Node::Sort(_)) => Ok(Some(false)),
            (Node::Pi(..), Node::Pi(..)) | (Node::Lam(..), Node::Lam(..)) => {
                self.binders(a, b).map(Some)
            }
            _ => Ok(None),
        }
    }

    fn nats_equal(&self, left: u32, right: u32) -> Res<bool> {
        let terms = &self.heap.terms;
        let first = terms.nat_value(left).ok_or(Fail::Invalid)?;
        let second = terms.nat_value(right).ok_or(Fail::Invalid)?;
        Ok(left == right || first == second)
    }

    fn binders(&mut self, a: Clos, b: Clos) -> Res<bool> {
        let (mut a, mut b) = (a, b);
        loop {
            self.tick()?;
            if a == b {
                return Ok(true);
            }
            if a.as_local().is_some() || b.as_local().is_some() {
                return self.conv(a, b);
            }
            let ((ty, body), (other, inner)) = match (self.node(a.term), self.node(b.term)) {
                (Node::Pi(ty, body), Node::Pi(other, inner))
                | (Node::Lam(ty, body), Node::Lam(other, inner)) => ((ty, body), (other, inner)),
                _ => return self.conv(a, b),
            };
            let domain = self.heap.close(ty, a.env)?;
            let right = self.heap.close(other, b.env)?;
            if !self.conv(domain, right)? {
                return Ok(false);
            }
            (a, b) = self.under(a, body, b, inner, domain)?;
        }
    }

    fn look(&self, at: Clos) -> Res<Look> {
        let head = self.head(at)?;
        let mut look = Look {
            head,
            name: NAMELESS,
            levels: 0,
            kind: Kind::Opaque,
            proof: Proof::Maybe,
        };
        if head.as_local().is_some() {
            return Ok(look);
        }
        match self.node(head.term) {
            Node::Const { name, levels } => {
                let constant = self.constant(name).ok_or(Fail::Unknown(name))?;
                look.name = name;
                look.levels = levels;
                look.kind = constant.kind;
                look.proof = constant.proof;
            }
            Node::Sort(_) | Node::Pi(..) | Node::Nat(_) | Node::Str(_) | Node::Bytes(_) => {
                look.proof = Proof::Never;
            }
            _ => {}
        }
        Ok(look)
    }

    fn irrelevant(&mut self, a: Clos, b: Clos) -> Res<Option<bool>> {
        let left = self.look(a)?.proof;
        if left == Proof::Never || self.look(b)?.proof == Proof::Never {
            return Ok(None);
        }
        let ty = self.infer(a, false)?;
        if left == Proof::Maybe && !self.is_prop(ty)? {
            return Ok(None);
        }
        let other = self.infer(b, false)?;
        self.conv(ty, other).map(Some)
    }

    fn is_word(&self, at: Clos, word: Word) -> bool {
        at.as_local().is_none()
            && matches!(self.node(at.term), Node::Const { name, .. } if self.is(name, word))
    }

    fn aligned(&mut self, a: Clos, b: Clos) -> Res<bool> {
        let (left, right) = (self.look(a)?, self.look(b)?);
        if left.name == NAMELESS || left.name != right.name || a == left.head || b == right.head {
            return Ok(false);
        }
        let first = self.list_at(left.levels, left.head.env)?;
        let second = self.list_at(right.levels, right.head.env)?;
        if !self.lists_equal(first, second)? {
            return Ok(false);
        }
        let result = self.attempt(ALIGN_BUDGET, |core| core.spines(a, b, left.name))?;
        Ok(result.unwrap_or(false))
    }

    fn compare(&mut self, a: Clos, b: Clos) -> Res<bool> {
        self.tick()?;
        if let Some(result) = self.decide(a, b)? {
            return Ok(result);
        }
        if self.aligned(a, b)? {
            return Ok(true);
        }
        for (value, goal) in [(a, b), (b, a)] {
            if self.is_word(goal, Word::True) && self.ground(value)? {
                let value = self.whnf(value, Mode::Full)?;
                if self.is_word(value, Word::True) {
                    return Ok(true);
                }
            }
        }
        if let Some(result) = self.irrelevant(a, b)? {
            return Ok(result);
        }
        let left = self.whnf(a, Mode::Cheap)?;
        let right = self.whnf(b, Mode::Cheap)?;
        if (left != a || right != b)
            && let Some(result) = self.decide(left, right)?
        {
            return Ok(result);
        }
        let (left, right) = match self.lazy_delta(left, right)? {
            Step::Decided(result) => return Ok(result),
            Step::Stuck(left, right) => (left, right),
        };
        if self.congruent(left, right)? {
            return Ok(true);
        }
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

    fn unfold(&mut self, at: Clos, look: &Look) -> Res<(Clos, Look)> {
        let (Kind::Definition { value, .. } | Kind::Theorem { value }) = look.kind else {
            return Err(Fail::Invalid);
        };
        let result = if let Some(known) = self.caches.unfold.get(at.key()) {
            Clos::from_key(known)
        } else {
            let env = self.const_root(look.head, look.name, look.levels)?;
            let value = self.heap.close(value, env)?;
            let result = self.nested(|core, base| {
                core.spine(at)?;
                let start = if let Kind::Definition { value, method, .. } = look.kind
                    && method != 0
                    && core.stack.len().saturating_sub(base) >= method
                {
                    core.method(look.head, look.name, look.levels, value, method)?
                } else {
                    value
                };
                core.run(start, base, Mode::Cheap)
            })?;
            self.caches.unfold.set(at.key(), result.key());
            result
        };
        Ok((result, self.look(result)?))
    }

    const fn compares_first(look: &Look) -> bool {
        matches!(look.kind, Kind::Definition { method, .. } if method != 0)
    }

    fn unfold_all(&mut self, at: Clos, look: &Look, other: &Look) -> Res<(Clos, Look)> {
        let fixed = matches!(other.kind, Kind::Constructor(_) | Kind::Inductive(_))
            || (other.head.as_local().is_none()
                && matches!(
                    self.node(other.head.term),
                    Node::Nat(_) | Node::Sort(_) | Node::Pi(..)
                ));
        if fixed {
            let next = self.whnf(at, Mode::Full)?;
            if next != at {
                return Ok((next, self.look(next)?));
            }
        }
        self.unfold(at, look)
    }

    fn projected(&mut self, at: Clos, look: &Look) -> Res<Option<(Clos, Look)>> {
        if look.head.as_local().is_some() || !matches!(self.node(look.head.term), Node::Proj { .. })
        {
            return Ok(None);
        }
        let next = self.whnf(at, Mode::Core)?;
        if next == at {
            return Ok(None);
        }
        Ok(Some((next, self.look(next)?)))
    }

    fn lazy_delta(&mut self, a: Clos, b: Clos) -> Res<Step> {
        let (mut a, mut b) = (a, b);
        let mut left = self.look(a)?;
        let mut right = self.look(b)?;
        loop {
            self.tick()?;
            if let Some(result) = self.offset(a, &left, b, &right)? {
                return Ok(Step::Decided(result));
            }
            if let Some(value) = self.native_try(a, left.kind)? {
                return self.conv(value, b).map(Step::Decided);
            }
            if let Some(value) = self.native_try(b, right.kind)? {
                return self.conv(a, value).map(Step::Decided);
            }
            if self.text_equal(a, b, &right)? || self.text_equal(b, a, &left)? {
                return Ok(Step::Decided(true));
            }
            match (self.rank(&left), self.rank(&right)) {
                (None, None) => return Ok(Step::Stuck(a, b)),
                (Some(_), None) => {
                    if let Some(next) = self.projected(b, &right)? {
                        (b, right) = next;
                    } else {
                        (a, left) = self.unfold_all(a, &left, &right)?;
                    }
                }
                (None, Some(_)) => {
                    if let Some(next) = self.projected(a, &left)? {
                        (a, left) = next;
                    } else {
                        (b, right) = self.unfold_all(b, &right, &left)?;
                    }
                }
                (Some(first), Some(second)) => match first.cmp(&second) {
                    Ordering::Greater => (a, left) = self.unfold(a, &left)?,
                    Ordering::Less => (b, right) = self.unfold(b, &right)?,
                    Ordering::Equal => {
                        if left.name == right.name
                            && (first != u64::MAX || Self::compares_first(&left))
                            && self.same_head(a, b, &left, &right)?
                        {
                            return Ok(Step::Decided(true));
                        }
                        (a, left) = self.unfold(a, &left)?;
                        (b, right) = self.unfold(b, &right)?;
                    }
                },
            }
            if let Some(result) = self.decide(a, b)? {
                return Ok(Step::Decided(result));
            }
        }
    }

    fn same_head(&mut self, a: Clos, b: Clos, left: &Look, right: &Look) -> Res<bool> {
        let first = self.list_at(left.levels, left.head.env)?;
        let second = self.list_at(right.levels, right.head.env)?;
        if !self.lists_equal(first, second)? {
            return Ok(false);
        }
        let (low, high) = if a.key() >= b.key() {
            (a.key(), b.key())
        } else {
            (b.key(), a.key())
        };
        if self.caches.conv.get(low, high) == Some(0) {
            return Ok(false);
        }
        let equal = self.nested(|core, _| core.spines(a, b, left.name))?;
        if !equal {
            self.caches.conv.set(low, high, 0);
        }
        Ok(equal)
    }

    fn spines(&mut self, a: Clos, b: Clos, name: NameId) -> Res<bool> {
        let base = self.stack.len();
        self.spine(a)?;
        let middle = self.stack.len();
        self.spine(b)?;
        let end = self.stack.len();
        let skip = self.constant(name).map_or(0, |c| c.skip);
        let result = self.arguments(base, middle, end, skip)?;
        self.stack.truncate(base);
        Ok(result)
    }

    fn arguments(&mut self, base: usize, middle: usize, end: usize, skip: u64) -> Res<bool> {
        let count = middle.saturating_sub(base);
        if count != end.saturating_sub(middle) {
            return Ok(false);
        }
        let mut skip = skip;
        for at in 0..count {
            let skipped = skip & 1 != 0;
            skip = skip.wrapping_shr(1);
            if skipped {
                continue;
            }
            let left = self.arg(base, middle, at).ok_or(Fail::Invalid)?;
            let right = self.arg(middle, end, at).ok_or(Fail::Invalid)?;
            if !self.conv(left, right)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn congruent(&mut self, a: Clos, b: Clos) -> Res<bool> {
        let left = self.head(a)?;
        let right = self.head(b)?;
        if left.as_local().is_some() || right.as_local().is_some() {
            return Ok(left == right && self.spines(a, b, NAMELESS)?);
        }
        match (self.node(left.term), self.node(right.term)) {
            (
                Node::Const { name, levels },
                Node::Const {
                    name: other,
                    levels: others,
                },
            ) if name == other => {
                let first = self.list_at(levels, left.env)?;
                let second = self.list_at(others, right.env)?;
                Ok(self.lists_equal(first, second)? && self.spines(a, b, name)?)
            }
            (
                Node::Proj { name, idx, value },
                Node::Proj {
                    name: other,
                    idx: at,
                    value: inner,
                },
            ) if name == other && idx == at => {
                let first = self.heap.close(value, left.env)?;
                let second = self.heap.close(inner, right.env)?;
                Ok(self.conv(first, second)? && self.spines(a, b, NAMELESS)?)
            }
            _ => Ok(false),
        }
    }

    fn zero(&self, at: Clos) -> bool {
        self.nat_literal(at)
            .map_or_else(|| self.is_word(at, Word::Zero), Nat::is_zero)
    }

    fn predecessor(&mut self, at: Clos, look: &Look) -> Res<Option<Clos>> {
        if let Some(value) = self.nat_literal(at) {
            return value.pred().map(|pred| self.nat_clos(pred)).transpose();
        }
        if self.is(look.name, Word::Succ) {
            return self.succ_arg(at);
        }
        Ok(None)
    }

    fn offset(&mut self, a: Clos, left: &Look, b: Clos, right: &Look) -> Res<Option<bool>> {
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

    fn text_equal(&mut self, literal: Clos, other: Clos, look: &Look) -> Res<bool> {
        if literal.as_local().is_some() || !self.is(look.name, Word::OfList) {
            return Ok(false);
        }
        let node = self.node(literal.term);
        if !matches!(node, Node::Str(_)) {
            return Ok(false);
        }
        let text = self.literal_form(node)?;
        self.spines(text, other, look.name)
    }

    fn eta(&mut self, a: Clos, b: Clos) -> Res<bool> {
        if a.as_local().is_some() {
            return Ok(false);
        }
        let Node::Lam(ty, body) = self.node(a.term) else {
            return Ok(false);
        };
        if b.as_local().is_none() && matches!(self.node(b.term), Node::Lam(..)) {
            return Ok(false);
        }
        let domain = self.heap.close(ty, a.env)?;
        let other = self.infer(b, false)?;
        let Some((expected, _, _)) = self.pi(other)? else {
            return Ok(false);
        };
        if !self.conv(domain, expected)? {
            return Ok(false);
        }
        let local = self.fresh(&[a, b, domain], domain)?;
        let env = self.bind(a.env, body, local)?;
        let left = self.heap.close(body, env)?;
        let right = self.apply(b, local)?;
        self.conv(left, right)
    }

    fn fresh(&mut self, near: &[Clos], ty: Clos) -> Res<Clos> {
        let level = near.iter().map(|&at| self.heap.level(at)).max();
        let id = self.new_local(level.unwrap_or(0), ty)?;
        Ok(Clos::local(id))
    }

    fn struct_eta(&mut self, a: Clos, b: Clos) -> Res<bool> {
        let head = self.head(a)?;
        let Some(ctor) = self.as_ctor(head) else {
            return Ok(false);
        };
        if !self
            .inductive(ctor.induct)
            .is_some_and(|i| i.traits.has(Traits::ETA))
        {
            return Ok(false);
        }
        let base = self.stack.len();
        self.spine(a)?;
        let args: Vec<Clos> = self.stack.drain(base..).collect();
        if args.len() != ctor.params.saturating_add(ctor.fields) {
            return Ok(false);
        }
        let ty = self.infer(a, false)?;
        let other = self.infer(b, false)?;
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

    fn partial_eta(&mut self, a: Clos, b: Clos) -> Res<bool> {
        let Some((name, _, _)) = self.head_const(a)? else {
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
                let rec = self.recursors.get(index(at)).ok_or(Fail::Invalid)?;
                if !(rec.eta || rec.k) || rec.rules.is_empty() {
                    return Ok(false);
                }
                rec.major.saturating_add(1)
            }
            _ => return Ok(false),
        };
        let base = self.stack.len();
        self.spine(a)?;
        let count = self.stack.len().saturating_sub(base);
        self.stack.truncate(base);
        if count >= wanted {
            return Ok(false);
        }
        let ty = self.infer(a, false)?;
        let other = self.infer(b, false)?;
        if !self.conv(ty, other)? {
            return Ok(false);
        }
        let Some((domain, _, _)) = self.pi(ty)? else {
            return Ok(false);
        };
        let local = self.fresh(&[a, b, domain], domain)?;
        let left = self.apply(a, local)?;
        let right = self.apply(b, local)?;
        self.conv(left, right)
    }

    fn unit_eta(&mut self, a: Clos, b: Clos) -> Res<bool> {
        let ty = self.infer(a, false)?;
        if !self.unit_like(ty)? {
            return Ok(false);
        }
        let other = self.infer(b, false)?;
        self.conv(ty, other)
    }

    fn unit_like(&mut self, ty: Clos) -> Res<bool> {
        if let Some(known) = self.caches.unit.get(ty.key()) {
            return Ok(known != 0);
        }
        let value = self.nested(|core, _| core.unit_step(ty))?;
        self.caches.unit.set(ty.key(), u64::from(value));
        Ok(value)
    }

    fn unit_step(&mut self, ty: Clos) -> Res<bool> {
        self.tick()?;
        let at = self.whnf(ty, Mode::Full)?;
        if at.as_local().is_some() {
            return Ok(false);
        }
        if let Node::Pi(domain, body) = self.node(at.term) {
            let domain = self.heap.close(domain, at.env)?;
            let env = self.open(at.env, body, domain)?;
            let inner = self.heap.close(body, env)?;
            return self.unit_like(inner);
        }
        let Some((name, levels, head)) = self.head_const(at)? else {
            return Ok(false);
        };
        let Some(info) = self.inductive(name) else {
            return Ok(false);
        };
        let params = info.params;
        let &[ctor] = info.ctors.as_slice() else {
            return Ok(false);
        };
        if !info.traits.has(Traits::ETA) {
            return Ok(false);
        }
        let list = self.list_at(levels, head.env)?;
        let term = self.make(Node::Const {
            name: ctor,
            levels: list,
        })?;
        let mut tail = self.infer(Clos::closed(term), false)?;
        let Some(Kind::Constructor(shape)) = self.constant(ctor).map(|c| c.kind) else {
            return Err(Fail::Invalid);
        };
        let base = self.stack.len();
        self.spine(at)?;
        let end = self.stack.len();
        for slot in 0..params {
            let arg = self.arg(base, end, slot).ok_or(Fail::Invalid)?;
            tail = self.instantiate(tail, arg)?;
        }
        self.stack.truncate(base);
        for _ in 0..shape.fields {
            let (domain, body, env) = self.pi(tail)?.ok_or(Fail::Invalid)?;
            if !self.is_prop(domain)? && !self.unit_like(domain)? {
                return Ok(false);
            }
            let local = self.fresh(&[tail, domain], domain)?;
            let env = self.bind(env, body, local)?;
            tail = self.heap.close(body, env)?;
        }
        Ok(true)
    }
}
