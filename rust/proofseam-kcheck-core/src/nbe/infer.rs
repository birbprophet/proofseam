mod infer_pi_memo;

use alloc::vec::Vec;

use super::constant::{
    Kind, ProjHost, ProjIndMeta, ProjSlot, TickOp, ValOp, infer_app_entry, make_ind_meta,
    projected_type_entry,
};
use super::fail::{Fail, Res};
use super::recall::{Key, Recall};
use super::state::{Core, Mode, Side};
use super::tally::{Event, hit};
use super::term::{Node, TermId};
use super::value::{Cell, Heap, Scope, Val};
use super::words::Word;
use crate::level::{LevelArena, LevelId, NameId};

impl Core<'_> {
    pub(super) fn infer(&mut self, at: Val) -> Res<Val> {
        if let Cell::Local { ty, .. } = self.heap.cell(at) {
            return Ok(ty);
        }
        if let Some(known) = self.caches.get(Side::Type, at).some() {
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
        let lvl = near
            .iter()
            .map(|&at| self.heap.level(at))
            .max()
            .unwrap_or(0);
        self.heap.local(lvl.max(self.heap.level(ty)), ty)
    }

    fn sort_of_val(&mut self, at: Val) -> Res<(LevelId, Val)> {
        let ty = self.infer(at)?;
        let level = self.as_sort(ty)?.ok_or(Fail::NotSort(at.0))?;
        let sort_val = if self.heap.cell_sort(ty) == Some(level) {
            ty
        } else {
            Val::NONE
        };
        Ok((level, sort_val))
    }

    #[cfg(test)]
    pub(super) fn sort_of(&mut self, at: Val) -> Res<LevelId> {
        self.sort_of_val(at).map(|(level, _)| level)
    }

    pub(super) fn as_sort(&mut self, ty: Val) -> Res<Option<LevelId>> {
        let mut ty = ty;
        if self.heap.cell_sort(ty).is_none() {
            ty = self.whnf(ty, Mode::Full)?;
        }
        Ok(self.heap.cell_sort(ty))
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
        if !self.caches.enabled(0) {
            return ProjSlot::Disabled;
        }
        self.caches
            .proj
            .take(key)
            .map_or(ProjSlot::Miss, ProjSlot::Hit)
    }
}

impl<'a> infer_pi_memo::Host<'a> for Core<'a> {
    fn parts(&mut self) -> (&mut Heap<'a>, &Recall) {
        (&mut self.heap, &self.caches.recall)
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
        self.caches.get(Side::Type, at)
    }
    fn side_body(&self, lam: Val) -> Val {
        self.caches.get(Side::Body, lam)
    }
    fn sort(&mut self, level: LevelId) -> Res<Val> {
        Self::sort(self, level)
    }
    fn sort_of_val(&mut self, at: Val) -> Res<(LevelId, Val)> {
        Self::sort_of_val(self, at)
    }
    fn levels_mut(&mut self) -> &mut LevelArena {
        &mut self.levels
    }
    fn recall_ty(&mut self, key: &Key, ty: Val) {
        self.caches.recall(key, Val::NONE, ty);
    }
    fn memo_on(&self) -> bool {
        self.caches.enabled(0)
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
mod projected_type_test;
