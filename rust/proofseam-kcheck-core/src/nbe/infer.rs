use alloc::vec::Vec;

use super::constant::{
    Kind, ProjHost, ProjIndMeta, ProjSlot, TickOp, ValOp, apply_const_type_entry, make_ind_meta,
    projected_type_entry,
};
use super::fail::{Fail, Res};
use super::state::{Core, Mode, Side};
use super::tally::{Event, hit};
use super::term::Node;
use super::value::{Cell, DEEP, Heap, Val};
use super::words::Word;
use crate::level::{LevelId, NameId};

impl Core<'_> {
    pub(super) fn infer(&mut self, at: Val) -> Res<Val> {
        if let Cell::Local { ty, .. } = self.heap.cell(at) {
            return Ok(ty);
        }
        let known = self.caches.get(Side::Type, at);
        if known != Val::NONE {
            return Ok(known);
        }
        let ty = self.nested(|core, base| core.infer_step(at, base))?;
        self.caches.set(Side::Type, at, ty);
        Ok(ty)
    }

    fn infer_step(&mut self, at: Val, base: usize) -> Res<Val> {
        hit(Event::Infer);
        self.tick()?;
        match self.heap.cell(at) {
            Cell::App { .. } => {
                let head = self.spread(at)?;
                if let Cell::Const { name, levels } = self.heap.cell(head)
                    && self.caches.enabled(0)
                    && let Some(ty) = apply_const_type_entry(self, name, levels, base)?
                {
                    return Ok(ty);
                }
                let ty = self.infer(head)?;
                self.apply_type(ty, base)
            }
            Cell::Const { name, levels } => {
                let root = self.const_root(name, levels)?;
                let ty = self.constant(name).ok_or(Fail::Unknown(name))?.ty;
                let scope = self.heap.scope(root)?;
                self.eval(ty, &scope)
            }
            Cell::Sort(level) => {
                let next = self.levels.succ(level).ok_or(Fail::Nodes)?;
                self.sort(next)
            }
            Cell::Nat(_) => {
                if !self.certified(Word::Nat) {
                    return Err(Fail::Unknown(self.word(Word::Nat)).into());
                }
                self.named(Word::Nat)
            }
            Cell::Str(_) => self.declared_value(Word::Str),
            Cell::Bytes(_) => self.declared_value(Word::Bytes),
            Cell::Proj { name, idx, value } => {
                let ty = self.infer(value)?;
                self.projected_type(name, idx, value, ty)
            }
            Cell::Lam { .. } => self.heap.make(Cell::PiOf(at)),
            Cell::Pi { .. } | Cell::PiOf(_) => self.infer_pi(at),
            Cell::Local { .. } | Cell::Thunk { .. } | Cell::Void => Err(Fail::Invalid.into()),
        }
    }

    pub(super) fn apply_type(&mut self, ty: Val, base: usize) -> Res<Val> {
        let mut ty = ty;
        while self.args.len() > base {
            ty = self.as_pi(ty)?.ok_or(Fail::NotFunction(ty.0))?;
            let Cell::Pi { term, .. } = self.heap.cell(ty) else {
                let arg = self.args.pop().ok_or(Fail::Invalid)?;
                ty = self.codomain(ty, arg)?;
                continue;
            };
            let vars = self.heap.vars_len();
            hit(Event::Telescope);
            let mut frame = self.heap.frame(ty)?;
            let mut body = term;
            while self.args.len() > base
                && let Node::Pi(_, inner) = self.node(body)
            {
                hit(Event::TelescopeBinder);
                let arg = self.args.pop().ok_or(Fail::Invalid)?;
                self.heap.grow(&mut frame, arg)?;
                body = inner;
            }
            ty = self.eval(body, frame.scope())?;
            self.heap.truncate_vars(vars);
        }
        Ok(ty)
    }

    pub(super) fn as_pi(&mut self, at: Val) -> Res<Option<Val>> {
        if matches!(self.heap.cell(at), Cell::Pi { .. } | Cell::PiOf(_)) {
            return Ok(Some(at));
        }
        let at = self.whnf(at, Mode::Full)?;
        Ok(matches!(self.heap.cell(at), Cell::Pi { .. } | Cell::PiOf(_)).then_some(at))
    }

    pub(super) fn infer_pi(&mut self, at: Val) -> Res<Val> {
        let (mut at, mut domains) = (at, Vec::new());
        while matches!(self.heap.cell(at), Cell::Pi { .. } | Cell::PiOf(_)) {
            let target = match self.heap.cell(at) {
                Cell::Pi { term, .. } => Some((at, term, true)),
                Cell::PiOf(lam) if self.caches.get(Side::Body, lam) == Val::NONE => {
                    match self.heap.cell(lam) {
                        Cell::Lam { term, .. } => Some((lam, term, false)),
                        _ => None,
                    }
                }
                _ => None,
            };
            let Some((target, term, is_pi)) = target else {
                let domain = self.domain(at)?;
                domains.push(self.sort_of(domain)?);
                let local = self.open_with(&[at], domain)?;
                at = self.codomain(at, local)?;
                continue;
            };
            let vars = self.heap.vars_len();
            let result = (|| {
                let (mut frame, mut body) = (self.heap.frame(target)?, term);
                let outer = self.heap.level(target);
                let (mut max_level, mut first) = (outer, true);
                while let Node::Pi(ty, inner) | Node::Lam(ty, inner) = self.node(body) {
                    if is_pi != matches!(self.node(body), Node::Pi(..)) {
                        break;
                    }
                    let domain = self.eval(ty, frame.scope())?;
                    domains.push(self.sort_of(domain)?);
                    let info = self.heap.terms.get(body);
                    let range = self.heap.terms.range(body, info);
                    let base = if first {
                        outer
                    } else if range > DEEP {
                        max_level.max(self.heap.terms.level(body))
                    } else {
                        self.heap.reach(body, frame.scope())?
                    };
                    first = false;
                    let fresh = base.max(self.heap.level(domain));
                    let next_level = fresh.checked_add(1).ok_or(Fail::Nodes)?;
                    let local = if self.heap.terms.get(inner).uses_bound() {
                        self.heap.local(fresh, domain)?
                    } else {
                        Val::NONE
                    };
                    max_level = max_level.max(next_level);
                    self.heap.grow(&mut frame, local)?;
                    body = inner;
                    let more = matches!(
                        (is_pi, self.node(body)),
                        (true, Node::Pi(..)) | (false, Node::Lam(..))
                    );
                    if more {
                        self.tick()?;
                        if !is_pi {
                            self.tick()?;
                        }
                    }
                }
                self.eval(body, frame.scope())
            })();
            self.heap.truncate_vars(vars);
            let next = result?;
            at = if is_pi { next } else { self.infer(next)? };
        }
        let mut level = self.sort_of(at)?;
        for &domain in domains.iter().rev() {
            level = self.levels.mk_imax(domain, level).ok_or(Fail::Nodes)?;
        }
        self.sort(level)
    }

    pub(super) fn open_with(&mut self, near: &[Val], ty: Val) -> Res<Val> {
        let lvl = near.iter().map(|&at| self.heap.level(at)).max();
        self.heap
            .local(lvl.unwrap_or(0).max(self.heap.level(ty)), ty)
    }

    pub(super) fn sort_of(&mut self, at: Val) -> Res<LevelId> {
        let ty = self.infer(at)?;
        self.as_sort(ty)?.ok_or_else(|| Fail::NotSort(at.0).into())
    }

    pub(super) fn as_sort(&mut self, ty: Val) -> Res<Option<LevelId>> {
        if let Cell::Sort(level) = self.heap.cell(ty) {
            return Ok(Some(level));
        }
        let ty = self.whnf(ty, Mode::Full)?;
        Ok(match self.heap.cell(ty) {
            Cell::Sort(level) => Some(level),
            _ => None,
        })
    }

    pub(super) fn is_prop(&mut self, ty: Val) -> Res<bool> {
        let sort = self.infer(ty)?;
        self.as_sort(sort)?
            .map_or(Ok(false), |l| self.level_zero(l))
    }

    pub(super) fn projected_type(&mut self, n: NameId, i: u32, s: Val, ty: Val) -> Res<Val> {
        self.fault = i;
        projected_type_entry(self, n, i, s, ty)
    }
}

impl<'a> ProjHost<'a> for Core<'a> {
    fn heap_and_args(&mut self) -> (&mut Heap<'a>, &mut Vec<Val>) {
        (&mut self.heap, &mut self.args)
    }
    fn heap_ref(&self) -> &Heap<'a> {
        &self.heap
    }
    fn tick_op(&mut self, op: TickOp) -> Res<()> {
        match op {
            TickOp::Tick => self.tick(),
            TickOp::Enter => self.enter(),
            TickOp::Leave => {
                self.leave();
                Ok(())
            }
            TickOp::Stride(n) => self.stride(n),
            TickOp::Put(e) => {
                if self.caches.enabled(0) {
                    self.caches.proj.put(e);
                }
                Ok(())
            }
        }
    }
    fn val_op(&mut self, op: ValOp<'_>) -> Res<Val> {
        match op {
            ValOp::Eval(t, s) => self.eval(t, s),
            ValOp::Finish(h, true, b) if matches!(self.heap.cell(h), Cell::Lam { .. }) => {
                let h = self.beta(h, b)?;
                self.wrap(h, b)
            }
            ValOp::Finish(h, _, b) => self.wrap(h, b),
            ValOp::MakeConst(n, ls, r) => self
                .list_at(ls, r)
                .and_then(|levels| self.heap.make(Cell::Const { name: n, levels })),
            ValOp::MakeSort(l, r) => self.level_at(l, r).and_then(|level| self.sort(level)),
            ValOp::Domain(a) => self.domain(a),
            ValOp::Codomain(a, v) => self.codomain(a, v),
            ValOp::Whnf(ty) => self.whnf(ty, Mode::Full),
            ValOp::CtorPi(c, ls, t) => self.ctor_type(c, ls, t),
            ValOp::IsProp(d) => self.is_prop(d).map(|b| Val(u32::from(b))),
            ValOp::AsPi(a) => self.as_pi(a).map(|v| v.unwrap_or(Val::NONE)),
            ValOp::RootFor(c, ls) => self.const_root(c, ls).map(Val),
        }
    }
    fn uses_bound_val(&self, at: Val) -> bool {
        self.uses_bound(at)
    }
    fn ind_meta(&self, found: NameId, name: NameId) -> Option<ProjIndMeta> {
        let info = self.inductive(found)?;
        let &[ctor] = info.ctors.as_slice() else {
            return None;
        };
        let Kind::Constructor(s) = self.constant(ctor)?.kind else {
            return None;
        };
        Some(make_ind_meta(info, found, name, ctor, s.fields))
    }
    fn cache_take(&mut self, key: u64) -> ProjSlot {
        if self.caches.enabled(0) {
            self.caches
                .proj
                .take(key)
                .map_or(ProjSlot::Miss, ProjSlot::Hit)
        } else {
            ProjSlot::Disabled
        }
    }
}

#[cfg(test)]
mod const_telescope_test;
#[cfg(test)]
mod infer_frame_test;
#[cfg(test)]
mod projected_type_test;
