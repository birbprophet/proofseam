use alloc::vec::Vec;

use super::fail::{Fail, Res};
use super::state::{Core, Side, Word};
use super::table::{pair, split};
use super::tally::{Event, hit};
use super::term::{Node, TermId};
use super::value::{Cell, Scope, Shape, UNKNOWN, Val};
use crate::level::LevelId;

const FIT_FUEL: u32 = 64;

#[derive(Clone, Copy, Debug)]
pub(super) struct Typed {
    pub(super) ty: Val,
    pub(super) value: Val,
}

impl Core {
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
        let context = self.heap.context_of(info, scope);
        let shared = info.shared() && context != UNKNOWN;
        let own = pair(term.0, context);
        if shared && let Some(known) = self.caches.checked.get(own) {
            let (ty, value) = split(known);
            if ty != 0 {
                hit(Event::CheckKnown);
                let (ty, mut value) = (Val(ty), Val(value));
                if want && value == Val::NONE {
                    value = self.eval(term, scope)?;
                    self.caches.set_checked(own, ty, value);
                }
                return Ok(Typed { ty, value });
            }
        }
        let copy = if self.heap.terms.get(term).shared() && self.caches.enabled(0) {
            let at = self.heap.close(Shape::Thunk, term, scope)?;
            let key = pair(at.0, UNKNOWN);
            if let Some(known) = self.caches.checked.get(key) {
                let (ty, value) = split(known);
                if ty != 0 {
                    let mut found = Typed {
                        ty: Val(ty),
                        value: Val(value),
                    };
                    if want && found.value == Val::NONE {
                        found.value = self.eval(term, scope)?;
                        self.caches.set_checked(key, found.ty, found.value);
                    }
                    if shared {
                        self.caches.set_checked(own, found.ty, found.value);
                    }
                    return Ok(found);
                }
            }
            Some(key)
        } else {
            None
        };
        let found = self.nested(|core, _| core.check_step(term, scope, want))?;
        if shared {
            self.caches.set_checked(own, found.ty, found.value);
        }
        if let Some(key) = copy {
            self.caches.set_checked(key, found.ty, found.value);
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
                self.check_body(term, scope)?;
                let value = self.heap.close(Shape::Lam, term, scope)?;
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
            Node::Bytes(_) => self.check_literal(term, scope, Word::Bytes),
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
        let used = self.heap.terms.get(body).uses(0);
        let (level, domain) = self.check_sort(ty, scope, used)?;
        let local = if used {
            let depth = self.heap.reach(term, scope).max(self.heap.level(domain));
            self.heap.local(depth, domain)?
        } else {
            Val::NONE
        };
        Ok((level, self.heap.deepen(scope, local)?))
    }

    fn check_body(&mut self, term: TermId, scope: &Scope) -> Res<()> {
        let (mut term, mut scope) = (term, *scope);
        while let Node::Lam(ty, body) = self.node(term) {
            self.tick()?;
            (_, scope) = self.enter_binder(term, &scope, ty, body)?;
            term = body;
        }
        self.check(term, &scope, false)?;
        Ok(())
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
            head = f;
        }
        let Typed { mut ty, mut value } = self.check(head, scope, want)?;
        while self.spine.len() > base {
            ty = self.as_pi(ty)?.ok_or(Fail::NotFunction(ty.0))?;
            let vars = self.heap.vars_len();
            let Cell::Pi { term, env } = self.heap.cell(ty) else {
                let arg = self.spine.pop().ok_or(Fail::Invalid)?;
                let expected = self.domain(ty)?;
                let arg = self.check_goal(arg, scope, expected, true)?;
                ty = self.codomain(ty, arg)?;
                if want {
                    value = self.heap.app(value, arg)?;
                }
                continue;
            };
            hit(Event::Telescope);
            let mut frame = self.heap.opened(term, env);
            let mut body = term;
            while self.spine.len() > base
                && let Node::Pi(domain, inner) = self.node(body)
            {
                hit(Event::TelescopeBinder);
                let arg = self.spine.pop().ok_or(Fail::Invalid)?;
                let used = want || self.heap.terms.get(inner).uses(0);
                let found = if matches!(self.node(arg), Node::Lam(..)) {
                    let expected = self.eval(domain, &frame)?;
                    self.check_goal(arg, scope, expected, used)?
                } else if let Some((value, ty)) = self.variable(arg, scope) {
                    self.expect(ty, domain, &frame)?;
                    value
                } else {
                    let found = self.check(arg, scope, used)?;
                    self.expect(found.ty, domain, &frame)?;
                    found.value
                };
                if want {
                    value = self.heap.app(value, found)?;
                }
                frame = self.heap.bind(&frame, found)?;
                body = inner;
            }
            let known = if want && self.spine.len() == base {
                self.caches.get(Side::Type, value)
            } else {
                Val::NONE
            };
            ty = match known.some() {
                Some(known) => known,
                None => self.eval(body, &frame)?,
            };
            self.heap.vars.truncate(vars);
        }
        Ok(Typed {
            ty,
            value: if want { value } else { Val::NONE },
        })
    }

    #[inline]
    fn variable(&self, term: TermId, scope: &Scope) -> Option<(Val, Val)> {
        let Node::BVar(idx) = self.node(term) else {
            return None;
        };
        let value = self.heap.peek(scope, idx);
        match self.heap.cell(value) {
            Cell::Local { ty, .. } => Some((value, ty)),
            _ => None,
        }
    }

    fn expect(&mut self, actual: Val, wanted: TermId, scope: &Scope) -> Res<()> {
        let mut fuel = FIT_FUEL;
        hit(Event::Expect);
        if self.fits(wanted, scope, actual, &mut fuel)? {
            hit(Event::ExpectFits);
            return Ok(());
        }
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
        let memo = if info.shared() {
            let at = self.heap.close(Shape::Thunk, term, scope)?;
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
            let Cell::Pi { term: goal, env } = self.heap.cell(expected) else {
                let Node::Lam(ty, body) = self.node(term) else {
                    return Err(Fail::Invalid.into());
                };
                self.tick()?;
                let (_, own) = self.check_sort(ty, &scope, true)?;
                let domain = self.domain(expected)?;
                if !self.conv(own, domain)? {
                    return Err(Fail::Mismatch(own.0).into());
                }
                let level = self.heap.reach(term, &scope).max(self.heap.level(own));
                let local = self.heap.local(level.max(self.heap.level(expected)), own)?;
                expected = self.codomain(expected, local)?;
                scope = self.heap.deepen(&scope, local)?;
                term = body;
                continue;
            };
            let mut goal = goal;
            let mut frame = self.heap.opened(goal, env);
            while let Node::Lam(ty, body) = self.node(term)
                && let Node::Pi(domain, codomain) = self.node(goal)
            {
                self.tick()?;
                let used =
                    self.heap.terms.get(body).uses(0) || self.heap.terms.get(codomain).uses(0);
                let (_, own) = self.check_sort(ty, &scope, true)?;
                self.expect(own, domain, &frame)?;
                let local = if used {
                    let level = self
                        .heap
                        .reach(term, &scope)
                        .max(self.heap.reach(goal, &frame))
                        .max(self.heap.level(own));
                    self.heap.local(level, own)?
                } else {
                    Val::NONE
                };
                scope = self.heap.deepen(&scope, local)?;
                frame = Scope {
                    top: scope.top,
                    count: frame.count.checked_add(1).ok_or(Fail::Nodes)?,
                    ..frame
                };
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

    fn fits(&mut self, term: TermId, scope: &Scope, actual: Val, fuel: &mut u32) -> Res<bool> {
        let (mut term, mut actual) = (term, actual);
        loop {
            let known = self.leaf(term, scope);
            if known != Val::NONE {
                return Ok(known == actual);
            }
            let node = self.node(term);
            let Some(left) = fuel.checked_sub(1) else {
                return Ok(false);
            };
            *fuel = left;
            match (node, self.heap.cell(actual)) {
                (Node::App(f, x), Cell::App(g, y)) => {
                    let known = self.leaf(x, scope);
                    let same = if known == Val::NONE {
                        self.fits(x, scope, y, fuel)?
                    } else {
                        known == y
                    };
                    if !same {
                        return Ok(false);
                    }
                    term = f;
                    actual = g;
                }
                (Node::Lam(..), Cell::Lam { term: own, env })
                | (Node::Pi(..), Cell::Pi { term: own, env }) => {
                    return Ok(own == self.heap.terms.first_copy(term)
                        && self.heap.covers(term, scope, env));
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
