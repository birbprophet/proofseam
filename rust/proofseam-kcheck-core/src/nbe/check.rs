mod inner_memo;

use alloc::vec::Vec;

use super::constant::{
    FIT_SIZE, TelCache, TelCheckCtx, TelHost, TelOp, check_app_tail_entry, check_const_app_entry,
    expect_val_entry,
};
use super::fail::{Fail, Res};
use super::recall::Key;
use super::state::{Core, Side};
use super::table::pair;
use super::tally::{Event, hit};
use super::term::{Node, TermId};
use super::value::{Cell, Heap, Scope, Shape, Val};
use super::words::Word;
use crate::expr::is_byte_hex;
use crate::level::{LevelArena, LevelId, NameId};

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
        let shared = self.heap.terms.shared(term, info);
        let mut key = Key::EMPTY;
        if shared {
            self.heap.key(term, scope, &mut key)?;
            let known = self.caches.recalled(&key);
            if known.ty != Val::NONE {
                hit(Event::CheckKnown);
                let (ty, mut value) = (known.ty, known.value);
                if want && value == Val::NONE {
                    let (depth, vars, args) = (self.depth, self.heap.vars_len(), self.args.len());
                    let res = self.eval(term, scope);
                    (self.depth) = depth;
                    self.heap.truncate_vars(vars);
                    self.args.truncate(args);
                    value = res?;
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
                let fixed = inner_memo::check_body(self, term, scope)?;
                let value = self.heap.close(Shape::Lam, term, scope)?;
                if fixed != Val::NONE && self.heap.level(fixed) <= self.heap.level(value) {
                    self.caches.set(Side::Body, value, fixed);
                }
                let ty = self.heap.make(Cell::PiOf(value))?;
                Ok(Typed { ty, value })
            }
            Node::Pi(..) => {
                let (level, ready) = inner_memo::check_pi(self, term, scope)?;
                let ty = self.sort(level)?;
                let value = self.heap.close(Shape::Pi, term, scope)?;
                inner_memo::store_pi(self, ready)?;
                Ok(Typed { ty, value })
            }
            Node::Let(..) => inner_memo::check_let(self, term, scope, want)
                .map(|(ty, value)| Typed { ty, value }),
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

    fn check_app(&mut self, term: TermId, scope: &Scope, want: bool) -> Res<Typed> {
        let base = self.spine.len();
        let result = (|| {
            let mut head = term;
            while let Node::App(f, x) = self.node(head) {
                self.spine.push(x);
                self.stride(self.spine.len().wrapping_sub(base))?;
                head = f;
            }
            let node = self.node(head);
            let args = self.args.len();
            if let Node::Const { name, levels } = node
                && self.spine.len() > base
                && self.caches.enabled(0)
                && let Some(out) = check_const_app_entry(
                    self,
                    &TelCheckCtx {
                        head,
                        name,
                        levels,
                        scope,
                        want,
                        base,
                        args,
                    },
                )?
            {
                return if out.done {
                    Ok(Typed {
                        ty: out.ty,
                        value: out.value,
                    })
                } else {
                    check_app_tail_entry(self, out.value, out.ty, scope, want, base, args)
                        .map(|(ty, value)| Typed { ty, value })
                };
            }
            let (value, ty) = if let Some(known) = self.ready(node, head, scope) {
                known
            } else {
                let found = self.check(head, scope, want)?;
                (found.value, found.ty)
            };
            check_app_tail_entry(self, value, ty, scope, want, base, args)
                .map(|(ty, value)| Typed { ty, value })
        })();
        self.spine.truncate(base);
        result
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
        expect_val_entry(self, actual, wanted, scope, FIT_SIZE)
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
        let memo = if self.heap.terms.shared(term, info) {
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
}

impl<'a> TelHost<'a> for Core<'a> {
    fn tel_parts(
        &mut self,
    ) -> (
        &mut Heap<'a>,
        &mut Vec<Val>,
        &mut Vec<TermId>,
        &mut TelCache,
    ) {
        (
            &mut self.heap,
            &mut self.args,
            &mut self.spine,
            &mut self.caches.telescopes,
        )
    }
    fn tel_heap(&self) -> &Heap<'a> {
        &self.heap
    }
    fn tel_cache(&self) -> &TelCache {
        &self.caches.telescopes
    }
    fn tel_lookup(&self, name: NameId) -> Option<(TermId, usize)> {
        let place = self.library.place(name)?;
        let c = self
            .library
            .constants
            .get(place)
            .filter(|_| place < self.visible)?;
        Some((c.ty, c.arity))
    }
    fn tel_enabled(&self, bit: u32) -> bool {
        self.caches.enabled(bit)
    }
    fn tel_fixed_get(&self, term: TermId) -> Val {
        self.fixed.get(term)
    }
    fn tel_fixed_set(&mut self, term: TermId, val: Val) {
        self.fixed.set(term, val);
    }
    fn tel_type_get(&self, val: Val) -> Val {
        self.caches.get(Side::Type, val)
    }
    fn tel_ready(&self, node: Node, term: TermId, scope: &Scope) -> Option<(Val, Val)> {
        self.ready(node, term, scope)
    }
    fn tel_peel_steps(&mut self, cur: Val) -> (Val, Val, usize) {
        self.heap
            .peel_app_steps_chunk(cur, &mut self.args, |v| self.caches.get(Side::Type, v))
    }
    fn tel_op(&mut self, op: TelOp<'_>) -> Res<(Val, Val)> {
        match op {
            TelOp::Eval(t, s) => self.eval(t, s).map(|v| (v, Val::NONE)),
            TelOp::ListAt(ls, r) => self.list_at(ls, r).map(|l| (Val(l), Val::NONE)),
            TelOp::ConstRoot(n, l) => self.const_root(n, l).map(|r| (Val(r), Val::NONE)),
            TelOp::Check(t, s, u) => self.check(t, s, u).map(|f| (f.value, f.ty)),
            TelOp::CheckGoal(t, s, e, u) => self.check_goal(t, s, e, u).map(|v| (v, Val::NONE)),
            TelOp::Conv(a, b) => self.conv(a, b).map(|r| (Val(u32::from(r)), Val::NONE)),
            TelOp::Wrap(h, b) => self.wrap(h, b).map(|v| (v, Val::NONE)),
            TelOp::ApplyType(t, b) => self.apply_type(t, b).map(|v| (v, Val::NONE)),
            TelOp::AsPi(t) => self.as_pi(t).map(|v| (v.unwrap_or(Val::NONE), Val::NONE)),
            TelOp::Domain(t) => self.domain(t).map(|v| (v, Val::NONE)),
            TelOp::Codomain(t, a) => self.codomain(t, a).map(|v| (v, Val::NONE)),
            TelOp::Walk(n) => self.walk(n).map(|()| (Val::NONE, Val::NONE)),
            TelOp::Infer(v) => self.infer(v).map(|t| (t, Val::NONE)),
        }
    }
}

#[cfg(test)]
mod check_dag_test;

impl<'a> inner_memo::Host<'a> for Core<'a> {
    fn parts(&mut self) -> (&mut Heap<'a>, &mut LevelArena) {
        (&mut self.heap, &mut self.levels)
    }
    fn node(&self, term: TermId) -> Node {
        Self::node(self, term)
    }
    fn op(&mut self, op: inner_memo::Op<'_>) -> Res<(Val, Val)> {
        use inner_memo::Op;
        match op {
            Op::Tick => self.tick().map(|()| (Val::NONE, Val::NONE)),
            Op::Sort(l) => self.sort(l).map(|v| (v, Val::NONE)),
            Op::AsSort(ty) => self
                .as_sort(ty)?
                .map(|l| (Val(l.0), Val::NONE))
                .ok_or_else(|| Fail::NotSort(ty.0).into()),
            Op::Check(t, s, w) => self.check(t, s, w).map(|f| (f.ty, f.value)),
            Op::CheckSort(t, s, w) => self.check_sort(t, s, w).map(|(l, v)| (Val(l.0), v)),
            Op::CheckVal(v, s, e) => self.check_goal(v, s, e, true).map(|v| (v, Val::NONE)),
            Op::CacheOn => Ok((Val(u32::from(self.caches.enabled(0))), Val::NONE)),
            Op::Recalled(k) => {
                let f = self.caches.recalled(k);
                Ok((f.ty, f.value))
            }
            Op::Recall(k, v, ty) => {
                self.caches.recall(k, v, ty);
                Ok((Val::NONE, Val::NONE))
            }
        }
    }
}
