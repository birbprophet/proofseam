use alloc::vec::Vec;

use super::caches::Side;
use super::fail::{Fail, Res};
use super::recall::Key;
use super::state::Core;
use super::table::pair;
use super::tally::{Event, hit};
use super::term::{Node, TermId};
use super::value::{Cell, Scope, Shape, Val};
use super::words::Word;
use crate::expr::is_byte_hex;
use crate::level::LevelId;

const FIT_SIZE: u32 = 9;

#[derive(Clone, Copy, Debug)]
pub(super) struct Typed {
    pub(super) ty: Val,
    pub(super) value: Val,
}

impl Core<'_> {
    pub(super) fn check(&mut self, term: TermId, scope: &Scope, want: bool) -> Res<Typed> {
        let info = self.heap.terms.get(term);
        match info.node {
            Node::BVar(_)
            | Node::FVar { .. }
            | Node::Sort(_)
            | Node::Const { .. }
            | Node::Nat(_) => {
                let mut value = self.leaf(term, scope);
                if value == Val::NONE {
                    value = self.eval(term, scope)?;
                }
                let ty = self.infer(value)?;
                return Ok(Typed { ty, value });
            }
            _ => {}
        }
        let shared = self.heap.terms.rechecked(term, info);
        let mut key = Key::EMPTY;
        if shared {
            self.heap.key(term, scope, &mut key)?;
            let known = self.caches.recalled(&key);
            if known.ty != Val::NONE {
                hit(Event::CheckKnown);
                let (ty, mut value) = (known.ty, known.value);
                if want && value == Val::NONE {
                    value = self.eval(term, scope)?;
                    self.caches.recall(&key, value, Val::NONE);
                }
                return Ok(Typed { ty, value });
            }
        }
        let found = self.nested(|core, _| core.check_step(term, scope, want))?;
        if shared {
            self.caches.recall(&key, found.value, found.ty);
        }
        if found.value != Val::NONE {
            self.caches.set(Side::Type, found.value, found.ty);
        }
        Ok(found)
    }

    fn check_step(&mut self, term: TermId, scope: &Scope, want: bool) -> Res<Typed> {
        self.tick()?;
        hit(Event::CheckStep);
        match self.node(term) {
            Node::App(..) => self.check_app(term, scope, want),
            Node::Lam(..) => {
                let fixed = self.check_body(term, scope)?;
                let value = self.heap.close(Shape::Lam, term, scope)?;
                if fixed != Val::NONE && self.heap.level(fixed) <= self.heap.level(value) {
                    self.caches.set(Side::Body, value, fixed);
                }
                let ty = self.heap.make(Cell::PiOf(value))?;
                Ok(Typed { ty, value })
            }
            Node::Pi(..) => {
                let level = self.check_pi(term, scope)?;
                let ty = self.sort(level)?;
                let value = self.heap.close(Shape::Pi, term, scope)?;
                Ok(Typed { ty, value })
            }
            Node::Let(..) => self.check_let(term, scope, want),
            Node::Proj { name, idx, value } => {
                let subject = self.check(value, scope, true)?;
                let value = self.projection(name, idx, subject.value)?;
                let ty = self.projected_type(name, idx, subject.value, subject.ty)?;
                Ok(Typed { ty, value })
            }
            Node::Str(_) => self.check_literal(term, scope, Word::Str),
            Node::Bytes(id) => {
                let text = self.heap.terms.text(id).ok_or(Fail::Invalid)?;
                if !is_byte_hex(text) {
                    return Err(Fail::Invalid.into());
                }
                self.check_literal(term, scope, Word::Bytes)
            }
            _ => Err(Fail::Invalid.into()),
        }
    }

    fn check_literal(&mut self, term: TermId, scope: &Scope, word: Word) -> Res<Typed> {
        let value = self.eval(term, scope)?;
        let name = self.word(word);
        if self.inductive(name).is_none() {
            return Err(Fail::Unknown(name).into());
        }
        let ty = self.declared_value(word)?;
        if !self.literal_typed(word, ty)? {
            return Err(Fail::Mismatch(value.0).into());
        }
        Ok(Typed { ty, value })
    }

    pub(super) fn check_sort(
        &mut self,
        term: TermId,
        scope: &Scope,
        want: bool,
    ) -> Res<(LevelId, Val)> {
        let found = self.check(term, scope, want)?;
        let level = self.as_sort(found.ty)?.ok_or(Fail::NotSort(found.ty.0))?;
        Ok((level, found.value))
    }

    fn enter_binder(
        &mut self,
        term: TermId,
        scope: &Scope,
        ty: TermId,
        body: TermId,
    ) -> Res<(LevelId, Scope)> {
        let used = self.heap.terms.get(body).uses_bound();
        let (level, domain) = self.check_sort(ty, scope, used)?;
        let local = self.binder_local(term, scope, body, domain)?;
        Ok((level, self.heap.deepen(scope, local)?))
    }

    pub(super) fn binder_local(
        &mut self,
        term: TermId,
        scope: &Scope,
        body: TermId,
        domain: Val,
    ) -> Res<Val> {
        if !self.heap.terms.get(body).uses_bound() {
            return Ok(Val::NONE);
        }
        let depth = self.heap.reach(term, scope)?.max(self.heap.level(domain));
        self.heap.local(depth, domain)
    }

    fn check_body(&mut self, term: TermId, scope: &Scope) -> Res<Val> {
        let (mut term, mut scope) = (term, *scope);
        let mut binders = 0_usize;
        while let Node::Lam(ty, body) = self.node(term) {
            self.tick()?;
            (_, scope) = self.enter_binder(term, &scope, ty, body)?;
            term = body;
            binders = binders.saturating_add(1);
        }
        let found = self.check(term, &scope, false)?;
        Ok(if binders == 1 { found.ty } else { Val::NONE })
    }

    fn check_pi(&mut self, term: TermId, scope: &Scope) -> Res<LevelId> {
        let (mut term, mut scope) = (term, *scope);
        let mut domains = Vec::new();
        while let Node::Pi(ty, body) = self.node(term) {
            self.tick()?;
            let level;
            (level, scope) = self.enter_binder(term, &scope, ty, body)?;
            domains.push(level);
            term = body;
        }
        let (mut level, _) = self.check_sort(term, &scope, false)?;
        for &domain in domains.iter().rev() {
            level = self.levels.mk_imax(domain, level).ok_or(Fail::Nodes)?;
        }
        Ok(level)
    }

    fn check_let(&mut self, term: TermId, scope: &Scope, want: bool) -> Res<Typed> {
        let (mut term, mut scope) = (term, *scope);
        while let Node::Let(ty, value, body) = self.node(term) {
            self.tick()?;
            let (_, expected) = self.check_sort(ty, &scope, true)?;
            let value = self.check_goal(value, &scope, expected, true)?;
            scope = self.heap.deepen(&scope, value)?;
            term = body;
        }
        self.check(term, &scope, want)
    }

    fn check_app(&mut self, term: TermId, scope: &Scope, want: bool) -> Res<Typed> {
        let base = self.spine.len();
        let mut head = term;
        while let Node::App(f, x) = self.node(head) {
            self.spine.push(x);
            self.stride(self.spine.len().wrapping_sub(base))?;
            head = f;
        }
        let node = self.node(head);
        let (mut value, mut ty) = if let Some(known) = self.ready(node, head, scope) {
            known
        } else {
            let found = self.check(head, scope, want)?;
            (found.value, found.ty)
        };
        let args = self.args.len();
        while self.spine.len() > base {
            ty = self.as_pi(ty)?.ok_or(Fail::NotFunction(ty.0))?;
            let vars = self.heap.vars_len();
            let Cell::Pi { term, .. } = self.heap.cell(ty) else {
                let arg = self.spine.pop().ok_or(Fail::Invalid)?;
                let expected = self.domain(ty)?;
                let arg = self.check_goal(arg, scope, expected, true)?;
                ty = self.codomain(ty, arg)?;
                if want {
                    self.args.push(arg);
                }
                continue;
            };
            hit(Event::Telescope);
            let mut frame = self.heap.frame(ty)?;
            let mut body = term;
            while self.spine.len() > base
                && let Node::Pi(domain, inner) = self.node(body)
            {
                hit(Event::TelescopeBinder);
                let arg = self.spine.pop().ok_or(Fail::Invalid)?;
                let used = want || self.heap.terms.get(inner).uses_bound();
                let node = self.node(arg);
                let found = if matches!(node, Node::Lam(..)) {
                    let expected = self.eval(domain, frame.scope())?;
                    self.check_goal(arg, scope, expected, used)?
                } else if let Some((value, ty)) = self.ready(node, arg, scope) {
                    self.expect(ty, domain, frame.scope())?;
                    value
                } else {
                    let found = self.check(arg, scope, used)?;
                    self.expect(found.ty, domain, frame.scope())?;
                    found.value
                };
                if want {
                    self.args.push(found);
                }
                self.heap.grow(&mut frame, found)?;
                body = inner;
            }
            let known = if want && self.spine.len() == base {
                if let Some(own) = self.args.get_mut(args..) {
                    own.reverse();
                }
                value = self.wrap(value, args)?;
                self.caches.get(Side::Type, value)
            } else {
                Val::NONE
            };
            ty = match known.some() {
                Some(known) => known,
                None => self.eval(body, frame.scope())?,
            };
            self.heap.vars.truncate(vars);
        }
        if self.args.len() > args {
            if let Some(own) = self.args.get_mut(args..) {
                own.reverse();
            }
            value = self.wrap(value, args)?;
        }
        Ok(Typed {
            ty,
            value: if want { value } else { Val::NONE },
        })
    }

    #[inline]
    fn ready(&self, node: Node, term: TermId, scope: &Scope) -> Option<(Val, Val)> {
        match node {
            Node::BVar(idx) => {
                let value = self.heap.peek(scope, idx);
                match self.heap.cell(value) {
                    Cell::Local { ty, .. } => Some((value, ty)),
                    _ => None,
                }
            }
            Node::Const { .. } | Node::Sort(_) | Node::Nat(_) if scope.root() == 0 => {
                let value = self.fixed.get(term).some()?;
                let ty = self.caches.get(Side::Type, value).some()?;
                Some((value, ty))
            }
            _ => None,
        }
    }

    #[inline]
    fn expect(&mut self, actual: Val, wanted: TermId, scope: &Scope) -> Res<()> {
        hit(Event::Expect);
        let info = self.heap.terms.get(wanted);
        let same = if let Node::BVar(idx) = info.node {
            self.heap.peek(scope, idx) == actual
        } else if info.closed() {
            self.eval(wanted, scope)? == actual
        } else {
            info.size() <= FIT_SIZE && self.fits(wanted, scope, actual)?
        };
        if same {
            hit(Event::ExpectFits);
            return Ok(());
        }
        self.reconcile(actual, wanted, scope)
    }

    #[inline(never)]
    fn reconcile(&mut self, actual: Val, wanted: TermId, scope: &Scope) -> Res<()> {
        let wanted = self.eval(wanted, scope)?;
        hit(if actual == wanted {
            Event::ExpectEvaluated
        } else {
            Event::ExpectCompared
        });
        if self.conv(actual, wanted)? {
            return Ok(());
        }
        Err(Fail::Mismatch(actual.0).into())
    }

    pub(super) fn check_goal(
        &mut self,
        term: TermId,
        scope: &Scope,
        expected: Val,
        want: bool,
    ) -> Res<Val> {
        let info = self.heap.terms.get(term);
        if !matches!(info.node, Node::Lam(..)) {
            let found = self.check(term, scope, want)?;
            if !self.conv(found.ty, expected)? {
                return Err(Fail::Mismatch(found.ty.0).into());
            }
            return Ok(found.value);
        }
        let memo = if self.heap.terms.rechecked(term, info) {
            let at = self.heap.close(Shape::Lam, term, scope)?;
            Some(pair(at.0, expected.0))
        } else {
            None
        };
        if memo.is_none_or(|key| self.caches.fits.get(key).is_none()) {
            self.nested(|core, _| core.check_against(term, scope, expected))?;
            if let Some(key) = memo {
                self.caches.fits.set(key, 1);
            }
        }
        if want {
            self.heap.close(Shape::Lam, term, scope)
        } else {
            Ok(Val::NONE)
        }
    }

    fn check_against(&mut self, term: TermId, scope: &Scope, expected: Val) -> Res<()> {
        let (mut term, mut scope, mut expected) = (term, *scope, expected);
        while let Node::Lam(..) = self.node(term) {
            expected = self.as_pi(expected)?.ok_or(Fail::Mismatch(expected.0))?;
            let Cell::Pi { term: goal, .. } = self.heap.cell(expected) else {
                let Node::Lam(ty, body) = self.node(term) else {
                    return Err(Fail::Invalid.into());
                };
                self.tick()?;
                let (_, own) = self.check_sort(ty, &scope, true)?;
                let domain = self.domain(expected)?;
                if !self.conv(own, domain)? {
                    return Err(Fail::Mismatch(own.0).into());
                }
                let level = self.heap.reach(term, &scope)?.max(self.heap.level(own));
                let local = self.heap.local(level.max(self.heap.level(expected)), own)?;
                expected = self.codomain(expected, local)?;
                scope = self.heap.deepen(&scope, local)?;
                term = body;
                continue;
            };
            let mut goal = goal;
            let mut frame = self.heap.opened(expected)?;
            while let Node::Lam(ty, body) = self.node(term)
                && let Node::Pi(domain, codomain) = self.node(goal)
            {
                self.tick()?;
                let used = self.heap.terms.get(body).uses_bound()
                    || self.heap.terms.get(codomain).uses_bound();
                let (_, own) = self.check_sort(ty, &scope, true)?;
                self.expect(own, domain, &frame)?;
                let local = if used {
                    let level = self
                        .heap
                        .reach(term, &scope)?
                        .max(self.heap.reach(goal, &frame)?)
                        .max(self.heap.level(own));
                    self.heap.local(level, own)?
                } else {
                    Val::NONE
                };
                scope = self.heap.deepen_pair(&scope, &mut frame, local)?;
                term = body;
                goal = codomain;
            }
            if !matches!(self.node(term), Node::Lam(..) | Node::Let(..)) {
                let found = self.check(term, &scope, false)?;
                return self.expect(found.ty, goal, &frame);
            }
            expected = self.eval(goal, &frame)?;
        }
        self.check_goal(term, &scope, expected, false)?;
        Ok(())
    }

    #[inline]
    fn is_prefix(&mut self, known: Val, actual: Val, past: usize) -> Res<bool> {
        if past == 0 {
            return Ok(known == actual);
        }
        let rest = self.arity(actual).saturating_sub(past);
        if self.heap.head(known) != self.heap.head(actual) || self.arity(known) != rest {
            return Ok(false);
        }
        self.walk(rest)?;
        Ok(self.heap.args(actual).get(past..) == Some(self.heap.args(known)))
    }

    fn fits(&mut self, term: TermId, scope: &Scope, actual: Val) -> Res<bool> {
        let (mut term, mut actual, mut past) = (term, actual, 0_usize);
        loop {
            let info = self.heap.terms.get(term);
            let known = self.leaf_of(info, term, scope);
            if known != Val::NONE {
                return self.is_prefix(known, actual, past);
            }
            let node = info.node;
            if let Some(&arg) = self.heap.args(actual).get(past) {
                let Node::App(f, x) = node else {
                    return Ok(false);
                };
                let known = self.leaf(x, scope);
                let same = if known == Val::NONE {
                    self.fits(x, scope, arg)?
                } else {
                    known == arg
                };
                if !same {
                    return Ok(false);
                }
                (term, past) = (f, past.wrapping_add(1));
                continue;
            }
            if past != 0 {
                (actual, past) = (self.heap.head(actual), 0);
            }
            match (node, self.heap.cell(actual)) {
                (Node::Lam(..), Cell::Lam { .. }) | (Node::Pi(..), Cell::Pi { .. }) => {
                    return Ok(self.heap.covers(term, scope, actual));
                }
                (Node::Const { name, .. }, Cell::Const { name: other, .. }) if name != other => {
                    return Ok(false);
                }
                (Node::Const { .. }, Cell::Const { .. })
                | (Node::Sort(_), Cell::Sort(_))
                | (Node::Nat(_), Cell::Nat(_))
                | (Node::Str(_), Cell::Str(_))
                | (Node::Bytes(_), Cell::Bytes(_)) => {
                    return Ok(self.eval(term, scope)? == actual);
                }
                (
                    Node::Proj { name, idx, value },
                    Cell::Proj {
                        name: other,
                        idx: at,
                        value: inner,
                    },
                ) if name == other && idx == at => {
                    term = value;
                    actual = inner;
                }
                _ => return Ok(false),
            }
        }
    }
}
