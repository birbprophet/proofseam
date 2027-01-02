pub(super) mod infer_pi_memo;

use alloc::vec::Vec;

use super::constant::{
    Kind, ProjHost, ProjIndMeta, ProjSlot, TickOp, ValOp, infer_app_entry, make_ind_meta,
    projected_type_entry,
};
use super::fail::{Fail, Res};
use super::recall::{Key, Recall};
#[cfg(feature = "verify-caches")]
use super::state::audit::{Claim, Site};
use super::state::{Core, Mode, Side};
use super::tally::{Event, hit};
use super::term::{Node, TermId};
use super::value::{Cell, Heap, Reach, Scope, Val};
use super::words::Word;
use crate::level::{LevelArena, LevelId, NameId};

#[derive(Clone, Copy)]
struct InferProjFrame {
    at: Val,
    name: NameId,
    idx: u32,
    subject: Val,
}

impl Core<'_> {
    pub(super) fn checked_leaf_type(&mut self, at: Val) -> Res<Val> {
        self.memo_type(at, Side::Type)
    }

    pub(super) fn infer(&mut self, at: Val) -> Res<Val> {
        self.memo_type(at, Side::Inferred)
    }

    #[inline]
    fn memo_type(&mut self, at: Val, side: Side) -> Res<Val> {
        if let Cell::Local { ty, .. } = self.heap.cell(at) {
            return Ok(ty);
        }
        let cached = if side == Side::Type {
            self.caches.get(Side::Type, at)
        } else {
            self.inferred(at)
        };
        if let Some(known) = cached.some() {
            return Ok(known);
        }
        let ty = self.nested(|core, base| core.infer_step(at, base))?;
        self.caches.set(side, at, ty);
        Ok(ty)
    }

    #[inline]
    fn inferred(&self, at: Val) -> Val {
        let known = self.caches.inferred(at);
        #[cfg(feature = "verify-caches")]
        if known != Val::NONE && self.caches.get(Side::Type, at) == Val::NONE {
            self.audit(Site::Inferred, &Claim::Inferred(at, known));
        }
        known
    }

    fn infer_step(&mut self, at: Val, base: usize) -> Res<Val> {
        hit(Event::Infer);
        self.tick()?;
        match self.heap.cell(at) {
            Cell::App { .. } | Cell::AppStep { .. } => infer_app_entry(self, at, base),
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
            Cell::Proj { name, idx, value } => self.infer_proj(name, idx, value),
            Cell::Lam { .. } => self.heap.make(Cell::PiOf(at)),
            Cell::Pi { .. } | Cell::PiOf(_) => self.infer_pi(at),
            Cell::Local { .. } | Cell::Thunk { .. } | Cell::Void | Cell::Erased => {
                Err(Fail::Invalid.into())
            }
        }
    }

    fn infer_proj(&mut self, name: NameId, idx: u32, mut cur: Val) -> Res<Val> {
        let metered = self.meter_frames();
        let mut frames = Vec::new();
        let result = (|| {
            self.push_child_frame(
                &mut frames,
                InferProjFrame {
                    at: Val::NONE,
                    name,
                    idx,
                    subject: cur,
                },
                metered,
            )?;
            let mut ty = loop {
                if let Cell::Local { ty, .. } = self.heap.cell(cur) {
                    break ty;
                }
                if let Some(known) = self.inferred(cur).some() {
                    break known;
                }
                let Cell::Proj {
                    name: proj_name,
                    idx: proj_idx,
                    value: inner,
                } = self.heap.cell(cur)
                else {
                    break self.infer(cur)?;
                };
                self.push_child_frame(
                    &mut frames,
                    InferProjFrame {
                        at: cur,
                        name: proj_name,
                        idx: proj_idx,
                        subject: inner,
                    },
                    metered,
                )?;
                hit(Event::Infer);
                self.tick()?;
                cur = inner;
            };
            while let Some(frame) = frames.last().copied() {
                ty = self.projected_type(frame.name, frame.idx, frame.subject, ty)?;
                let _ = self.pop_child_frame(&mut frames, metered);
                if frame.at != Val::NONE {
                    self.caches.set(Side::Inferred, frame.at, ty);
                }
            }
            Ok(ty)
        })();
        self.drop_child_frames(&mut frames, metered);
        result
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
        let mut at = at;
        if !self.heap.is_pi(at) {
            at = self.whnf(at, Mode::Full)?;
        }
        Ok(self.heap.is_pi(at).then_some(at))
    }

    pub(super) fn infer_pi(&mut self, at: Val) -> Res<Val> {
        infer_pi_memo::run(self, at)
    }

    pub(super) fn open_with(&mut self, near: &[Val], ty: Val) -> Res<Val> {
        let used = near
            .iter()
            .map(|&at| self.heap.level(at))
            .fold(self.heap.level(ty), Reach::max);
        self.heap.fresh(used, ty)
    }

    pub(super) fn sort_of(&mut self, at: Val) -> Res<LevelId> {
        let ty = self.infer(at)?;
        self.as_sort(ty)?.ok_or_else(|| Fail::NotSort(at.0).into())
    }

    pub(super) fn as_sort(&mut self, ty: Val) -> Res<Option<LevelId>> {
        let mut ty = ty;
        if self.heap.cell_sort(ty).is_none() {
            ty = self.whnf(ty, Mode::Full)?;
        }
        Ok(self.heap.cell_sort(ty))
    }

    pub(super) fn is_prop(&mut self, ty: Val) -> Res<bool> {
        let level = self.sort_of(ty)?;
        self.level_zero(level)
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
        if !self.caches.enabled(0) {
            return ProjSlot::Disabled;
        }
        self.caches
            .proj
            .take(key)
            .map_or(ProjSlot::Miss, ProjSlot::Hit)
    }
    #[cfg(feature = "verify-caches")]
    fn audit(&self, site: Site, claim: &Claim<'_>) {
        Self::audit(self, site, claim);
    }
}

impl<'a> infer_pi_memo::Host<'a> for Core<'a> {
    fn parts(&mut self) -> (&mut Heap<'a>, &Recall, &infer_pi_memo::InferPiCache) {
        (&mut self.heap, &self.caches.recall, &self.caches.infer_pi)
    }
    fn tick(&mut self) -> Res<()> {
        Self::tick(self)
    }
    fn eval(&mut self, term: TermId, scope: &Scope) -> Res<Val> {
        Self::eval(self, term, scope)
    }
    fn infer(&mut self, at: Val) -> Res<Val> {
        Self::infer(self, at)
    }
    fn domain(&mut self, at: Val) -> Res<Val> {
        Self::domain(self, at)
    }
    fn codomain(&mut self, at: Val, arg: Val) -> Res<Val> {
        Self::codomain(self, at, arg)
    }
    fn open_with(&mut self, near: &[Val], ty: Val) -> Res<Val> {
        Self::open_with(self, near, ty)
    }
    fn side_type(&self, at: Val) -> Val {
        self.inferred(at)
    }
    fn side_body(&self, lam: Val) -> Val {
        self.caches.get(Side::Body, lam)
    }
    fn sort(&mut self, level: LevelId) -> Res<Val> {
        Self::sort(self, level)
    }
    fn sort_of(&mut self, at: Val) -> Res<LevelId> {
        Self::sort_of(self, at)
    }
    fn levels_mut(&mut self) -> &mut LevelArena {
        &mut self.levels
    }
    fn cache_pi_level(&mut self, key: &Key, level: LevelId) {
        if self.caches.enabled(0) {
            self.caches
                .infer_pi
                .store(key, level, self.caches.pending.is_some());
        }
    }
    fn memo_on(&self) -> bool {
        self.caches.enabled(0)
    }
    #[cfg(feature = "verify-caches")]
    fn audit(&self, site: Site, claim: &Claim<'_>) {
        Self::audit(self, site, claim);
    }
}

#[cfg(test)]
mod app_step_test;
#[cfg(test)]
mod const_telescope_test;
#[cfg(test)]
mod infer_frame_test;
#[cfg(test)]
mod infer_pi_dag_test;
#[cfg(test)]
mod is_prop_sort_test;
#[cfg(test)]
mod projected_type_test;
