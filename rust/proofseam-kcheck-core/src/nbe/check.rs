mod apply;
pub(super) mod inner_memo;

use alloc::vec::Vec;
use core::num::NonZeroU32;

use super::constant::{FIT_SIZE, TelCache, TelHost, expect_val_entry};
use super::fail::{Fail, Res};
use super::recall::{Found, Key};
#[cfg(feature = "verify-caches")]
use super::state::audit::{Claim, Site};
use super::state::{Core, Side};
use super::table::{index, pair};
use super::tally::{Event, hit};
use super::term::{Node, Term, TermId};
use super::value::{Cell, Heap, Scope, Shape, Val};
use super::words::Word;
use crate::expr::is_byte_hex;
use crate::level::{LevelArena, LevelId, NameId};

#[derive(Clone, Copy, Debug)]
pub(super) struct Typed {
    pub(super) ty: Val,
    pub(super) value: Val,
}

#[derive(Clone, Copy)]
struct Held {
    ty: NonZeroU32,
    value: Val,
}

const _: () = assert!(size_of::<Res<Held>>() == 8);

impl Held {
    #[inline]
    fn new(ty: Val, value: Val) -> Res<Self> {
        NonZeroU32::new(ty.0)
            .map(|ty| Self { ty, value })
            .ok_or_else(|| Fail::Invalid.into())
    }

    #[inline]
    const fn ty(self) -> Val {
        Val(self.ty.get())
    }

    #[inline]
    const fn typed(self) -> Typed {
        Typed {
            ty: self.ty(),
            value: self.value,
        }
    }
}

#[derive(Clone, Copy)]
struct CheckProjFrame {
    name: NameId,
    idx: u32,
    key_idx: Option<usize>,
}

impl Core<'_> {
    #[inline]
    pub(super) fn check(&mut self, term: TermId, scope: &Scope, want: bool) -> Res<Typed> {
        let outside;
        let info = if let Some(info) = self.heap.terms.base().get(index(term.0)) {
            info
        } else {
            outside = self.heap.terms.outside(term);
            &outside
        };
        self.check_term(term, info, scope, want).map(Held::typed)
    }

    #[inline]
    fn check_term(&mut self, term: TermId, info: &Term, scope: &Scope, want: bool) -> Res<Held> {
        match info.node {
            Node::BVar(_)
            | Node::FVar { .. }
            | Node::Sort(_)
            | Node::Const { .. }
            | Node::Nat(_) => self.check_leaf(term, scope),
            _ if self.heap.terms.shared(term, info) => self.check_shared(term, info, scope, want),
            _ => self.check_fresh(term, info, scope, want),
        }
    }

    #[inline(never)]
    fn check_leaf(&mut self, term: TermId, scope: &Scope) -> Res<Held> {
        let mut value = self.leaf(term, scope);
        if value == Val::NONE {
            value = self.eval(term, scope)?;
        }
        Held::new(self.checked_leaf_type(value)?, value)
    }

    #[inline(never)]
    fn check_shared(&mut self, term: TermId, info: &Term, scope: &Scope, want: bool) -> Res<Held> {
        let Some(context) = self.sighting(info, scope) else {
            return self.check_keyed(term, info, scope, want);
        };
        let seen = self.caches.sights.find(term, context);
        if let Some(ty) = NonZeroU32::new(seen.ty.0)
            && !(want && seen.value == Val::NONE)
        {
            hit(Event::CheckKnown);
            #[cfg(feature = "verify-caches")]
            self.audit_typed(Site::Sights, term, scope, seen.ty, seen.value);
            return Ok(Held {
                ty,
                value: seen.value,
            });
        }
        let found = self.check_keyed(term, info, scope, want)?;
        let Typed { ty, value } = found.typed();
        self.caches.sights.note(term, context, Found { value, ty });
        Ok(found)
    }

    #[inline]
    const fn sighting(&self, info: &Term, scope: &Scope) -> Option<u32> {
        if !self.hurried() || scope.root() != 0 || !self.caches.enabled(0) {
            return None;
        }
        if info.closed() {
            return Some(0);
        }
        self.heap.context_of(scope)
    }

    #[inline]
    fn check_keyed(&mut self, term: TermId, info: &Term, scope: &Scope, want: bool) -> Res<Held> {
        let mut key = Key::EMPTY;
        self.heap.key_of(term, info, scope, &mut key)?;
        let known = self.caches.recalled(&key);
        if let Some(ty) = NonZeroU32::new(known.ty.0) {
            hit(Event::CheckKnown);
            #[cfg(feature = "verify-caches")]
            self.audit_typed(Site::RecallType, term, scope, known.ty, known.value);
            let mut value = known.value;
            if want && value == Val::NONE {
                value = self.check_value(term, scope, &key)?;
            }
            return Ok(Held { ty, value });
        }
        let found = self.check_fresh(term, info, scope, want)?;
        self.caches.recall(&key, found.value, found.ty());
        Ok(found)
    }

    #[cold]
    #[inline(never)]
    fn check_value(&mut self, term: TermId, scope: &Scope, key: &Key) -> Res<Val> {
        let (depth, vars, args) = (self.depth, self.heap.vars_len(), self.args.len());
        let res = self.eval(term, scope);
        self.depth = depth;
        self.heap.truncate_vars(vars);
        self.args.truncate(args);
        let value = res?;
        self.caches.recall(key, value, Val::NONE);
        Ok(value)
    }

    #[inline(never)]
    fn check_fresh(&mut self, term: TermId, info: &Term, scope: &Scope, want: bool) -> Res<Held> {
        if let Node::App(f, x) = info.node {
            self.check_apply(f, x, scope, want)
        } else {
            self.check_other(term, info.node, scope, want)
        }
    }

    #[inline(never)]
    fn check_apply(&mut self, f: TermId, x: TermId, scope: &Scope, want: bool) -> Res<Held> {
        let found = self.nested(|core, _| {
            core.tick()?;
            hit(Event::CheckStep);
            core.check_app(f, x, scope, want)
        })?;
        if found.value != Val::NONE {
            self.caches.set(Side::Type, found.value, found.ty());
        }
        Ok(found)
    }

    #[inline(never)]
    fn check_other(&mut self, term: TermId, node: Node, scope: &Scope, want: bool) -> Res<Held> {
        let found = self.nested(|core, _| {
            core.tick()?;
            hit(Event::CheckStep);
            core.check_step(term, node, scope, want)
        })?;
        if found.value != Val::NONE {
            self.caches.set(Side::Type, found.value, found.ty());
        }
        Ok(found)
    }

    #[inline]
    fn check_step(&mut self, term: TermId, node: Node, scope: &Scope, want: bool) -> Res<Held> {
        let Typed { ty, value } = match node {
            Node::Lam(..) => {
                let fixed = inner_memo::check_body(self, term, scope)?;
                let value = self.heap.close(Shape::Lam, term, scope)?;
                if fixed != Val::NONE && self.heap.level(fixed).within(self.heap.level(value)) {
                    self.caches.set(Side::Body, value, fixed);
                }
                let ty = self.heap.make(Cell::PiOf(value))?;
                Typed { ty, value }
            }
            Node::Pi(..) => {
                let (level, ready) = inner_memo::check_pi(self, term, scope)?;
                let ty = self.sort(level)?;
                let value = self.heap.close(Shape::Pi, term, scope)?;
                inner_memo::store_pi(self, ready)?;
                Typed { ty, value }
            }
            Node::Let(..) => {
                let (ty, value) = inner_memo::check_let(self, term, scope, want)?;
                Typed { ty, value }
            }
            Node::Proj { name, idx, value } => self.check_proj(name, idx, value, scope)?,
            Node::Str(_) => self.check_literal(term, scope, Word::Str)?,
            Node::Bytes(id) => {
                if !self.heap.terms.text(id).is_some_and(is_byte_hex) {
                    return Err(Fail::Invalid.into());
                }
                self.check_literal(term, scope, Word::Bytes)?
            }
            _ => return Err(Fail::Invalid.into()),
        };
        Held::new(ty, value)
    }

    #[inline(never)]
    fn check_proj(&mut self, name: NameId, idx: u32, mut cur: TermId, scope: &Scope) -> Res<Typed> {
        let metered = self.meter_frames();
        let limit = index(self.limits.max_nodes);
        let mut frames = Vec::new();
        let mut keys = Vec::new();
        let result = (|| {
            self.push_child_frame(
                &mut frames,
                CheckProjFrame {
                    name,
                    idx,
                    key_idx: None,
                },
                metered,
            )?;
            let mut subject = loop {
                let info = self.heap.terms.get(cur);
                let Node::Proj {
                    name: proj_name,
                    idx: proj_idx,
                    value: inner,
                } = info.node
                else {
                    break self.check(cur, scope, true)?;
                };
                let shared = self.heap.terms.shared(cur, info);
                let mut key_idx = None;
                if shared {
                    let mut key = Key::EMPTY;
                    self.heap.key(cur, scope, &mut key)?;
                    let known = self.caches.recalled(&key);
                    if known.ty != Val::NONE {
                        hit(Event::CheckKnown);
                        #[cfg(feature = "verify-caches")]
                        self.audit_typed(Site::RecallType, cur, scope, known.ty, known.value);
                        let (ty, mut value) = (known.ty, known.value);
                        if value == Val::NONE {
                            let (depth, vars, args) =
                                (self.depth, self.heap.vars_len(), self.args.len());
                            let res = self.eval(cur, scope);
                            self.depth = depth;
                            self.heap.truncate_vars(vars);
                            self.args.truncate(args);
                            value = res?;
                            self.caches.recall(&key, value, Val::NONE);
                        }
                        break Typed { ty, value };
                    }
                    let remaining = limit.saturating_sub(keys.len());
                    let grow = keys.len().max(1).min(remaining);
                    if remaining == 0
                        || (keys.len() == keys.capacity() && keys.try_reserve_exact(grow).is_err())
                    {
                        return Err(Fail::Nodes.into());
                    }
                    key_idx = Some(keys.len());
                    keys.push(key);
                }
                self.push_child_frame(
                    &mut frames,
                    CheckProjFrame {
                        name: proj_name,
                        idx: proj_idx,
                        key_idx,
                    },
                    metered,
                )?;
                self.tick()?;
                hit(Event::CheckStep);
                cur = inner;
            };
            while let Some(frame) = frames.last().copied() {
                let value = self.projection(frame.name, frame.idx, subject.value)?;
                let ty = self.projected_type(frame.name, frame.idx, subject.value, subject.ty)?;
                let _ = self.pop_child_frame(&mut frames, metered);
                subject = Typed { ty, value };
                if !frames.is_empty() {
                    if let Some(key_idx) = frame.key_idx
                        && let Some(key) = keys.get(key_idx)
                    {
                        self.caches.recall(key, subject.value, subject.ty);
                    }
                    if subject.value != Val::NONE {
                        self.caches.set(Side::Type, subject.value, subject.ty);
                    }
                }
            }
            Ok(subject)
        })();
        self.drop_child_frames(&mut frames, metered);
        result
    }

    #[inline(never)]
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
        let closed = if self.heap.terms.shared(term, info) {
            self.heap.close(Shape::Lam, term, scope)?
        } else {
            Val::NONE
        };
        let memo = closed.some().map(|at| pair(at.0, expected.0));
        #[cfg(feature = "verify-caches")]
        if memo.is_some_and(|key| self.caches.fits.get(key).is_some()) {
            self.audit(Site::Goal, &Claim::Goal(term, scope, expected));
        }
        if memo.is_none_or(|key| self.caches.fits.get(key).is_none()) {
            self.nested(|core, _| {
                inner_memo::check_against(core, (term, closed), scope, expected)
            })?;
            if let Some(key) = memo {
                self.caches.fits.set(key, 1);
            }
        }
        if want && closed == Val::NONE {
            return self.heap.close(Shape::Lam, term, scope);
        }
        Ok(if want { closed } else { Val::NONE })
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
    fn tel_pmask(&self, name: NameId) -> u64 {
        self.pmask(name)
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
    #[inline]
    fn tel_rooted_get(&self, term: TermId, root: u32) -> Val {
        self.caches
            .rooted
            .find(pair(term.0, root))
            .map_or(Val::NONE, Val)
    }
    fn tel_type_get(&self, val: Val) -> Val {
        self.caches.get(Side::Type, val)
    }
    fn tel_ready(&self, node: Node, term: TermId, scope: &Scope) -> Option<(Val, Val)> {
        self.ready(node, term, scope)
    }
    fn tel_peel_steps(&mut self, cur: Val) -> Res<(Val, Val, usize)> {
        let peeled = self
            .heap
            .peel_app_steps_chunk(cur, &mut self.args, |v| self.caches.inferred(v))?;
        #[cfg(feature = "verify-caches")]
        if peeled.1 != Val::NONE && self.caches.get(Side::Type, peeled.0) == Val::NONE {
            self.audit(Site::Inferred, &Claim::Inferred(peeled.0, peeled.1));
        }
        Ok(peeled)
    }
    #[inline]
    fn tel_eval(&mut self, term: TermId, scope: &Scope) -> Res<Val> {
        self.eval(term, scope)
    }
    fn tel_list_at(&mut self, list: u32, root: u32) -> Res<u32> {
        self.list_at(list, root)
    }
    fn tel_const_root(&mut self, name: NameId, list: u32) -> Res<u32> {
        self.const_root(name, list)
    }
    #[inline]
    fn tel_check(&mut self, term: TermId, scope: &Scope, want: bool) -> Res<(Val, Val)> {
        self.check(term, scope, want)
            .map(|found| (found.value, found.ty))
    }
    fn tel_check_goal(&mut self, term: TermId, scope: &Scope, goal: Val, want: bool) -> Res<Val> {
        self.check_goal(term, scope, goal, want)
    }
    fn tel_conv(&mut self, a: Val, b: Val) -> Res<bool> {
        self.conv(a, b)
    }
    fn tel_wrap(&mut self, head: Val, base: usize) -> Res<Val> {
        self.wrap(head, base)
    }
    fn tel_apply_type(&mut self, ty: Val, base: usize) -> Res<Val> {
        self.apply_type(ty, base)
    }
    fn tel_as_pi(&mut self, ty: Val) -> Res<Option<Val>> {
        self.as_pi(ty)
    }
    fn tel_domain(&mut self, ty: Val) -> Res<Val> {
        self.domain(ty)
    }
    fn tel_codomain(&mut self, ty: Val, arg: Val) -> Res<Val> {
        self.codomain(ty, arg)
    }
    fn tel_walk(&mut self, count: usize) -> Res<()> {
        self.walk(count)
    }
    #[inline]
    fn tel_hurried(&self) -> bool {
        self.hurried()
    }
    fn tel_infer(&mut self, at: Val) -> Res<Val> {
        self.infer(at)
    }
}

#[cfg(test)]
mod check_against_dag_test;
#[cfg(test)]
mod check_dag_test;
#[cfg(test)]
mod proj_depth_test;

impl<'a> inner_memo::Host<'a> for Core<'a> {
    fn parts(&mut self) -> (&mut Heap<'a>, &mut LevelArena) {
        (&mut self.heap, &mut self.levels)
    }
    fn memo(&mut self, bodies: bool) -> Option<inner_memo::Tables<'_, 'a>> {
        let c = &mut self.caches;
        if !c.enabled(0) {
            return None;
        }
        let near = if bodies { &mut c.bodies } else { &mut c.fits };
        Some((&self.heap, near, c.far[0].get_mut(usize::from(bodies))?))
    }
    fn node(&self, term: TermId) -> Node {
        Self::node(self, term)
    }
    #[cfg(feature = "verify-caches")]
    fn audit(&self, site: Site, claim: &Claim<'_>) {
        Self::audit(self, site, claim);
    }
    fn op(&mut self, op: inner_memo::Op<'_>) -> Res<(Val, Val)> {
        use inner_memo::Op;
        match op {
            Op::Tick => self.tick().map(|()| (Val::NONE, Val::NONE)),
            Op::Sort(l) => self.sort(l).map(|v| (v, Val::NONE)),
            Op::AsSort(ty) => Ok((
                Val(self.as_sort(ty)?.ok_or(Fail::NotSort(ty.0))?.0),
                Val::NONE,
            )),
            Op::AsPi(ty) => Ok((self.as_pi(ty)?.ok_or(Fail::Mismatch(ty.0))?, Val::NONE)),
            Op::Domain(ty) => self.domain(ty).map(|v| (v, Val::NONE)),
            Op::Codomain(ty, arg) => self.codomain(ty, arg).map(|v| (v, Val::NONE)),
            Op::Conv(a, b) => self.conv(a, b).map(|r| (Val(u32::from(r)), Val::NONE)),
            Op::Eval(t, s) => self.eval(t, s).map(|v| (v, Val::NONE)),
            Op::Expect(a, w, s) => self.expect(a, w, s).map(|()| (Val::NONE, Val::NONE)),
            Op::Check(t, s, w) => self.check(t, s, w).map(|f| (f.ty, f.value)),
            Op::Imax(a, b) => self.level_imax(a, b).map(|l| (Val(l.0), Val::NONE)),
            Op::CheckSort(t, s, w) => self.check_sort(t, s, w).map(|(l, v)| (Val(l.0), v)),
            Op::CheckVal(v, s, e, w) => self.check_goal(v, s, e, w).map(|v| (v, Val::NONE)),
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
