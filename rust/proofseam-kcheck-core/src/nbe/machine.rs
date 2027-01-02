use alloc::collections::VecDeque;
use alloc::vec::Vec;

use super::constant::{Ctor, Form, Kind, Proof};
use super::fail::{Fail, Res};
#[cfg(feature = "verify-caches")]
use super::state::audit::{Claim, Site};
use super::state::{Core, FrameDepth, Mode, STRIDE_BITS, Side};
use super::table::{hash1, index};
use super::tally::{Event, hit};
use super::term::{Node, Term, TermId, Terms};
use super::value::{Cell, FLAT_APP_LIMIT, Frame, Val};
use super::words::Word;
use crate::env::QuotKind;
use crate::level::NameId;

const MOST_PASSED: usize = 4;
const SPINES: usize = 128;
const MOST_POOLED: usize = 64;
const SPINE_ARGS: usize = 1 << 19;

#[derive(Debug)]
#[cfg_attr(feature = "verify-caches", derive(Clone))]
struct Spine {
    term: TermId,
    head: TermId,
    args: Vec<TermId>,
    recent: bool,
}

#[derive(Debug, Default)]
#[cfg_attr(feature = "verify-caches", derive(Clone))]
pub(super) struct Spines {
    buckets: Vec<Vec<Spine>>,
    clock: VecDeque<TermId>,
    held: usize,
}

impl Spines {
    fn bucket(term: TermId) -> usize {
        index(hash1(u64::from(term.0))) & (SPINES - 1)
    }

    fn find(bucket: &mut [Spine], term: TermId) -> Option<(usize, &mut Spine)> {
        bucket.iter_mut().enumerate().find(|(_, e)| e.term == term)
    }

    fn lookup(&mut self, term: TermId) -> Option<(TermId, usize, usize)> {
        let bucket = self.buckets.get_mut(Self::bucket(term))?;
        let (slot, entry) = Self::find(bucket, term)?;
        entry.recent = true;
        Some((entry.head, entry.args.len(), slot))
    }

    fn field(&self, term: TermId, slot: usize, at: usize) -> Option<TermId> {
        let entry = self.buckets.get(Self::bucket(term))?.get(slot)?;
        if entry.term != term {
            return None;
        }
        entry.args.get(at).copied()
    }

    fn make_room(&mut self, count: usize) -> Res<()> {
        while self.clock.len() >= SPINES || self.held.saturating_add(count) > SPINE_ARGS {
            let term = self.clock.pop_front().ok_or(Fail::Invalid)?;
            let bucket = self
                .buckets
                .get_mut(Self::bucket(term))
                .ok_or(Fail::Invalid)?;
            let (slot, entry) = Self::find(bucket, term).ok_or(Fail::Invalid)?;
            if entry.recent {
                entry.recent = false;
                self.clock.push_back(term);
            } else {
                self.held = self.held.saturating_sub(entry.args.len());
                bucket.swap_remove(slot);
            }
        }
        Ok(())
    }

    fn insert(
        &mut self,
        terms: &Terms<'_>,
        term: TermId,
        head: TermId,
        count: usize,
    ) -> Res<usize> {
        self.make_room(count)?;
        let (mut args, mut cur) = (Vec::with_capacity(count), term);
        while let Node::App(f, x, _) = terms.node(cur) {
            args.push(x);
            cur = f;
        }
        if self.buckets.is_empty() {
            self.buckets.resize_with(SPINES, Vec::new);
        }
        let bucket = self
            .buckets
            .get_mut(Self::bucket(term))
            .ok_or(Fail::Invalid)?;
        let slot = bucket.len();
        self.held = self.held.saturating_add(args.len());
        self.clock.push_back(term);
        bucket.push(Spine {
            term,
            head,
            args,
            recent: false,
        });
        Ok(slot)
    }

    #[cfg(test)]
    const fn is_empty(&self) -> bool {
        self.clock.is_empty()
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Pick {
    pub(super) name: NameId,
    pub(super) idx: u32,
}

#[derive(Clone, Copy, Debug)]
enum ProjProbe {
    Hit(Option<Val>),
    Miss {
        side: Option<Side>,
        child_pick: Option<Pick>,
    },
}

#[derive(Clone, Copy, Debug)]
pub(super) struct ProjFrame {
    at: Val,
    value: Val,
    cur_head: Val,
    pick: Pick,
    mode: Mode,
    side: Option<Side>,
    depth: FrameDepth,
}

pub(super) enum Next {
    Head(Val),
    Field(Val),
}

impl Next {
    pub(super) const fn value(self) -> Val {
        match self {
            Self::Head(value) | Self::Field(value) => value,
        }
    }
}

impl Core<'_> {
    pub(super) fn whnf(&mut self, at: Val, mode: Mode) -> Res<Val> {
        if self.is_value(at, mode) {
            return Ok(at);
        }
        let side = match mode {
            Mode::Full => Side::Full,
            Mode::Core => Side::Core,
            Mode::Cheap => Side::Cheap,
        };
        let mut known = self.caches.get(side, at);
        if known == Val::NONE && mode == Mode::Cheap {
            known = self.caches.get(Side::Core, at);
        }
        if known != Val::NONE {
            return Ok(known);
        }
        hit(Event::WhnfMiss);
        let value = self
            .nested(|core, base| core.run(at, base, mode, None))?
            .value();
        self.caches.set(side, at, value);
        Ok(value)
    }

    pub(super) fn nested<T>(&mut self, f: impl FnOnce(&mut Self, usize) -> Res<T>) -> Res<T> {
        self.enter()?;
        let base = self.args.len();
        let vars = self.heap.vars_len();
        let trail = self.trail.len();
        let result = f(self, base);
        self.trail.truncate(trail);
        self.args.truncate(base);
        self.heap.truncate_vars(vars);
        self.leave();
        result
    }

    fn is_value(&self, at: Val, mode: Mode) -> bool {
        let head = self.heap.head(at);
        let applied = head != at;
        match self.heap.cell(head) {
            Cell::Lam { .. } => !applied,
            Cell::Const { name, .. } => match self.constant(name).map(|c| c.kind) {
                Some(Kind::Definition { .. } | Kind::Theorem { .. }) => mode != Mode::Full,
                Some(Kind::Recursor(_) | Kind::Quot(QuotKind::Lift | QuotKind::Ind)) => !applied,
                Some(Kind::Constructor(_)) => {
                    !(applied && mode == Mode::Full && self.is(name, Word::Succ))
                }
                _ => true,
            },
            Cell::Proj { .. } | Cell::Thunk { .. } | Cell::Void => false,
            _ => true,
        }
    }

    pub(super) fn run(
        &mut self,
        start: Val,
        base: usize,
        mode: Mode,
        pick: Option<Pick>,
    ) -> Res<Next> {
        let mut head = start;
        let mut origin: Option<(Val, usize)> = None;
        let trail = self.trail.len();
        loop {
            self.tick()?;
            if origin.is_none()
                && let Some(known) = self.passed(start, head, base, mode)?
            {
                self.args.truncate(base);
                self.arrived(trail, known);
                return Ok(Next::Head(known));
            }
            match self.heap.cell(head) {
                Cell::App { count, .. } | Cell::AppStep { count, .. } => {
                    self.spend(u64::from(count.saturating_sub(1)))?;
                    if origin.is_none() {
                        origin = Some((head, self.args.len()));
                    }
                    head = self.unstack(head)?;
                }
                Cell::Lam { term, .. } => {
                    if self.args.len() <= base {
                        break;
                    }
                    let vars = self.heap.vars_len();
                    let frame = self.heap.frame(head)?;
                    let next = self.descend(term, frame, base, pick, Form::plain(term))?;
                    self.heap.truncate_vars(vars);
                    let Next::Head(next) = next else {
                        return Ok(next);
                    };
                    head = next;
                    origin = None;
                }
                Cell::Proj { name, idx, value } => {
                    let inner = if mode == Mode::Cheap {
                        Mode::Cheap
                    } else {
                        Mode::Full
                    };
                    let Some(field) = self.project_chain(head, Pick { name, idx }, value, inner)?
                    else {
                        break;
                    };
                    head = field;
                    origin = None;
                }
                Cell::Const { name, levels } => {
                    let Some(next) = self.step_const(name, levels, base, mode, pick, origin)?
                    else {
                        break;
                    };
                    let Next::Head(next) = next else {
                        return Ok(next);
                    };
                    head = next;
                    origin = None;
                }
                Cell::Void | Cell::Thunk { .. } => return Err(Fail::Invalid.into()),
                _ => break,
            }
        }
        if let Some((at, len)) = origin {
            self.args.truncate(len);
            head = at;
        }
        let value = self.wrap(head, base)?;
        self.arrived(trail, value);
        Ok(Next::Head(value))
    }

    fn passed(&mut self, start: Val, head: Val, base: usize, mode: Mode) -> Res<Option<Val>> {
        if mode != Mode::Full || head == start {
            return Ok(None);
        }
        let count = self.args.len().wrapping_sub(base);
        let at = match self.heap.cell(head) {
            Cell::App { .. } | Cell::AppStep { .. } if count == 0 => head,
            Cell::Proj { .. } if (1..=MOST_PASSED).contains(&count) => {
                let args = self.args.get(base..).unwrap_or_default();
                self.heap.apply(head, args)?
            }
            _ => return Ok(None),
        };
        hit(Event::Passed);
        let known = self.caches.get(Side::Full, at).some();
        if known.is_some() {
            hit(Event::PassedKnown);
        } else {
            self.trail.push(at);
        }
        Ok(known)
    }

    fn arrived(&mut self, trail: usize, value: Val) {
        while self.trail.len() > trail {
            if let Some(at) = self.trail.pop() {
                self.caches.set(Side::Full, at, value);
            }
        }
    }

    fn finish_proj_frame(&mut self, frame: ProjFrame, outcome: Next) -> Res<Option<Val>> {
        if let Some(side) = frame.side {
            let subject = outcome.value();
            self.caches.set(side, frame.value, subject);
            self.field(frame.pick.name, subject, frame.pick.idx)
        } else {
            match outcome {
                Next::Field(field) => {
                    self.caches.set(Side::Unfold, frame.at, field);
                    Ok(Some(field))
                }
                Next::Head(subject) => {
                    self.caches.set(Side::Full, frame.value, subject);
                    self.field(frame.pick.name, subject, frame.pick.idx)
                }
            }
        }
    }

    fn run_proj_child(
        &mut self,
        value: Val,
        base: usize,
        mode: Mode,
        pick: Option<Pick>,
        note_passed: bool,
    ) -> Res<Next> {
        let child_vars = self.heap.vars_len();
        let child_trail = self.trail.len();
        if note_passed {
            self.trail.push(value);
        }
        let res = self.run(value, base, mode, pick);
        match res {
            Ok(Next::Head(found)) => self.arrived(child_trail, found),
            _ => self.trail.truncate(child_trail),
        }
        self.args.truncate(base);
        self.heap.truncate_vars(child_vars);
        res
    }

    fn pop_proj_frame(&mut self, frames: &mut Vec<ProjFrame>) -> Option<ProjFrame> {
        let frame = frames.pop()?;
        self.outer_eval_frames = self.outer_eval_frames.saturating_sub(1);
        self.release_depth(frame.depth);
        Some(frame)
    }

    fn drop_proj_frames(&mut self, frames: &mut Vec<ProjFrame>) {
        while self.pop_proj_frame(frames).is_some() {}
    }

    fn probe_proj(&mut self, at: Val, pick: Pick, value: Val, mode: Mode) -> Res<ProjProbe> {
        let cheap_or_cached = mode != Mode::Full
            || self.is_value(value, mode)
            || self.caches.get(Side::Full, value) != Val::NONE;
        if cheap_or_cached {
            let side = match mode {
                Mode::Full => Side::Full,
                Mode::Core => Side::Core,
                Mode::Cheap => Side::Cheap,
            };
            if self.is_value(value, mode) {
                return Ok(ProjProbe::Hit(self.field(pick.name, value, pick.idx)?));
            }
            let mut known = self.caches.get(side, value);
            if known == Val::NONE && mode == Mode::Cheap {
                known = self.caches.get(Side::Core, value);
            }
            if known == Val::NONE {
                hit(Event::WhnfMiss);
                return Ok(ProjProbe::Miss {
                    side: Some(side),
                    child_pick: None,
                });
            }
            return Ok(ProjProbe::Hit(self.field(pick.name, known, pick.idx)?));
        }
        let known = self.caches.get(Side::Unfold, at);
        if known == Val::NONE {
            Ok(ProjProbe::Miss {
                side: None,
                child_pick: Some(pick),
            })
        } else {
            Ok(ProjProbe::Hit(Some(known)))
        }
    }

    fn run_proj_unwind(
        &mut self,
        frames: &mut [ProjFrame],
        field: Val,
        base: usize,
        parent_mode: Mode,
        parent_pick: Option<Pick>,
        parent_depth: FrameDepth,
    ) -> Res<Next> {
        let app_head = parent_mode == Mode::Full
            && matches!(
                self.heap.cell(field),
                Cell::App { .. } | Cell::AppStep { .. }
            );
        let known = if app_head {
            hit(Event::Passed);
            let found = self.caches.get(Side::Full, field).some();
            if found.is_some() {
                hit(Event::PassedKnown);
            }
            found
        } else {
            None
        };
        if let Some(found) = known {
            self.tick()?;
            return Ok(Next::Head(found));
        }
        if parent_depth == FrameDepth::Elided {
            self.enter()?;
            self.release_depth(FrameDepth::Elided);
            if let Some(parent) = frames.last_mut() {
                parent.depth = FrameDepth::Metered;
            }
        }
        self.run_proj_child(field, base, parent_mode, parent_pick, app_head)
    }

    fn project_chain(
        &mut self,
        mut at: Val,
        mut pick: Pick,
        mut value: Val,
        mut mode: Mode,
    ) -> Res<Option<Val>> {
        let base = self.args.len();
        let metered = self.meter_frames();
        let mut frames = Vec::new();
        let result = (|| 'outer: loop {
            let mut maybe_field = match self.probe_proj(at, pick, value, mode)? {
                ProjProbe::Hit(field) => field,
                ProjProbe::Miss { side, child_pick } => {
                    let depth = if metered || !matches!(self.heap.cell(value), Cell::Proj { .. }) {
                        FrameDepth::Metered
                    } else {
                        FrameDepth::Elided
                    };
                    if frames.capacity() == 0 {
                        frames = self.proj_pool.pop().unwrap_or_default();
                    }
                    self.push_frame(
                        &mut frames,
                        ProjFrame {
                            at,
                            value,
                            cur_head: value,
                            pick,
                            mode,
                            side,
                            depth,
                        },
                        depth,
                    )?;
                    if let Cell::Proj {
                        name: n,
                        idx: i,
                        value: v,
                    } = self.heap.cell(value)
                    {
                        self.tick()?;
                        at = value;
                        pick = Pick { name: n, idx: i };
                        value = v;
                        continue 'outer;
                    }
                    let out = self.run_proj_child(value, base, mode, child_pick, false)?;
                    let frame = self.pop_proj_frame(&mut frames).ok_or(Fail::Invalid)?;
                    self.finish_proj_frame(frame, out)?
                }
            };
            loop {
                let Some(parent) = frames.last_mut() else {
                    return Ok(maybe_field);
                };
                let outcome = if let Some(field) = maybe_field {
                    parent.cur_head = field;
                    let parent_mode = parent.mode;
                    let parent_depth = parent.depth;
                    let parent_pick = if parent.side.is_some() {
                        None
                    } else {
                        Some(parent.pick)
                    };
                    if let Cell::Proj {
                        name: n,
                        idx: i,
                        value: v,
                    } = self.heap.cell(field)
                    {
                        self.tick()?;
                        at = field;
                        pick = Pick { name: n, idx: i };
                        value = v;
                        mode = parent_mode;
                        continue 'outer;
                    }
                    self.run_proj_unwind(
                        &mut frames,
                        field,
                        base,
                        parent_mode,
                        parent_pick,
                        parent_depth,
                    )?
                } else {
                    Next::Head(parent.cur_head)
                };
                let frame = self.pop_proj_frame(&mut frames).ok_or(Fail::Invalid)?;
                maybe_field = self.finish_proj_frame(frame, outcome)?;
            }
        })();
        self.drop_proj_frames(&mut frames);
        self.pool_frames(frames);
        result
    }

    #[inline]
    fn pool_frames(&mut self, frames: Vec<ProjFrame>) {
        let pool = &mut self.proj_pool;
        if (1..=MOST_POOLED).contains(&frames.capacity())
            && pool.len() < MOST_POOLED
            && (pool.len() < pool.capacity() || pool.try_reserve(1).is_ok())
        {
            pool.push(frames);
        }
    }

    pub(super) fn picked(&mut self, term: TermId, pick: Pick) -> Res<Option<TermId>> {
        let (head, count, slot) = self.spine(term)?;
        let Node::Const { name, .. } = self.node(head) else {
            return Ok(None);
        };
        Ok(self.pick_in(term, pick, (name, count, slot)))
    }

    pub(super) fn pick_in(
        &self,
        term: TermId,
        pick: Pick,
        (name, count, slot): (NameId, usize, Option<usize>),
    ) -> Option<TermId> {
        let Kind::Constructor(ctor) = self.constant(name)?.kind else {
            return None;
        };
        let at = index(pick.idx);
        if ctor.induct != pick.name
            || at >= ctor.fields
            || count != ctor.params.saturating_add(ctor.fields)
        {
            return None;
        }
        let mut at = ctor.fields.saturating_sub(at).saturating_sub(1);
        if let Some(slot) = slot {
            return self.heap.spines.field(term, slot, at);
        }
        let mut term = term;
        while let Node::App(f, x, _) = self.node(term) {
            if at == 0 {
                return Some(x);
            }
            at = at.saturating_sub(1);
            term = f;
        }
        None
    }

    fn spine(&mut self, term: TermId) -> Res<(TermId, usize, Option<usize>)> {
        let on = self.caches.enabled(3);
        if on && let Some((head, count, slot)) = self.heap.spines.lookup(term) {
            self.strides(count)?;
            return Ok((head, count, Some(slot)));
        }
        let (mut head, mut count) = (term, 0_usize);
        while let Node::App(f, _, _) = self.node(head) {
            count = count.saturating_add(1);
            self.stride(count)?;
            head = f;
        }
        if !on || count <= FLAT_APP_LIMIT || count > SPINE_ARGS {
            return Ok((head, count, None));
        }
        let slot = self
            .heap
            .spines
            .insert(&self.heap.terms, term, head, count)?;
        Ok((head, count, Some(slot)))
    }

    pub(super) fn strides(&mut self, count: usize) -> Res<()> {
        let ticks = u64::try_from(count.wrapping_shr(STRIDE_BITS)).unwrap_or(u64::MAX);
        let room = self.ceiling.saturating_sub(self.steps);
        self.steps = self.steps.saturating_add(ticks.min(room));
        if ticks <= room { Ok(()) } else { self.tick() }
    }

    pub(super) fn descend(
        &mut self,
        at: TermId,
        frame: Frame,
        base: usize,
        pick: Option<Pick>,
        form: Form,
    ) -> Res<Next> {
        let (mut term, mut frame, mut passed) = (at, frame, 0_usize);
        let terms = self.heap.terms.base();
        loop {
            let known = terms.get(index(term.0));
            let node = known.map_or_else(|| self.node(term), Term::node);
            if !matches!(node, Node::Lam(..)) {
                passed = passed.wrapping_add(1);
                self.stride(passed)?;
            }
            match node {
                Node::App(f, x, _) => {
                    if let Some(pick) = pick
                        && self.args.len() == base
                        && let Some(field) = self.picked_from(term, pick, form)?
                    {
                        let found = self.eval(field, frame.scope())?;
                        #[cfg(feature = "verify-caches")]
                        self.audit(Site::Field, &Claim::Field(term, frame.scope(), pick, found));
                        return Ok(Next::Field(found));
                    }
                    let arg = self.eval(x, frame.scope())?;
                    self.args.push(arg);
                    term = f;
                }
                Node::Lam(_, body, _) if self.args.len() > base => {
                    let arg = self.args.pop().ok_or(Fail::Invalid)?;
                    self.heap.grow(&mut frame, arg)?;
                    term = body;
                }
                Node::Let(_, value, body) => {
                    let value = self.eval(value, frame.scope())?;
                    self.heap.grow(&mut frame, value)?;
                    term = body;
                }
                _ => return self.eval(term, frame.scope()).map(Next::Head),
            }
        }
    }

    fn step_const(
        &mut self,
        name: NameId,
        levels: u32,
        base: usize,
        mode: Mode,
        pick: Option<Pick>,
        origin: Option<(Val, usize)>,
    ) -> Res<Option<Next>> {
        let constant = self.constant(name).ok_or(Fail::Unknown(name))?;
        let (kind, pmask) = (constant.kind, constant.pmask);
        match kind {
            Kind::Definition {
                value,
                native,
                method,
                ..
            } if mode == Mode::Full => {
                if let Some(native) = native
                    && self.args.len() == base.saturating_add(2)
                    && let Some(result) = self.native_step(native, base)?
                {
                    self.args.truncate(base);
                    return Ok(Some(Next::Head(result)));
                }
                let method = usize::from(method);
                if method != 0 && self.args.len().saturating_sub(base) >= method {
                    let from = self.args.len().saturating_sub(method);
                    let known = self.reused(from, origin).filter(|_| pmask == 0);
                    let at = if let Some(at) = known {
                        at
                    } else {
                        let head = self.heap.make(Cell::Const { name, levels })?;
                        self.wrap(head, from)?
                    };
                    self.args.truncate(from);
                    let head = self.method(at, name, levels, value)?;
                    return Ok(Some(Next::Head(head)));
                }
                self.expand(name, levels, value, base, pick).map(Some)
            }
            Kind::Theorem { value } if mode == Mode::Full && !self.v320 => {
                self.expand(name, levels, value, base, pick).map(Some)
            }
            Kind::Recursor(at) => Ok(self.iota(name, levels, at, base)?.map(Next::Head)),
            Kind::Quot(QuotKind::Lift) => Ok(self.quot_step(5, base)?.map(Next::Head)),
            Kind::Quot(QuotKind::Ind) => Ok(self.quot_step(4, base)?.map(Next::Head)),
            Kind::Constructor(_)
                if mode == Mode::Full
                    && self.is(name, Word::Succ)
                    && self.args.len() == base.saturating_add(1) =>
            {
                Ok(self.succ_step(base)?.map(Next::Head))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn spread(&mut self, at: Val) -> Res<Val> {
        self.walk(self.arity(at))?;
        self.unstack(at)
    }

    fn unstack(&mut self, at: Val) -> Res<Val> {
        self.heap.extend_args(at, &mut self.args)?;
        Ok(self.heap.head(at))
    }

    pub(super) fn head_const(&self, at: Val) -> Option<(NameId, u32)> {
        match self.heap.cell(self.heap.head(at)) {
            Cell::Const { name, levels } => Some((name, levels)),
            _ => None,
        }
    }

    pub(super) fn arg(&self, base: usize, end: usize, at: usize) -> Option<Val> {
        let slot = end.checked_sub(at)?.checked_sub(1)?;
        if slot < base {
            return None;
        }
        self.args.get(slot).copied()
    }

    pub(super) fn field(&mut self, name: NameId, subject: Val, idx: u32) -> Res<Option<Val>> {
        let subject = self.expose_literal(subject)?;
        let Some(ctor) = self.as_ctor(subject) else {
            return Ok(None);
        };
        if ctor.induct != name || index(idx) >= ctor.fields {
            return Ok(None);
        }
        Ok(self.heap.app_field(
            subject,
            ctor.params.saturating_add(ctor.fields),
            ctor.fields.saturating_sub(index(idx)).saturating_sub(1),
        ))
    }

    pub(super) fn as_ctor(&self, at: Val) -> Option<Ctor> {
        let (name, _) = self.head_const(at)?;
        match self.constant(name)?.kind {
            Kind::Constructor(ctor) => Some(ctor),
            _ => None,
        }
    }

    fn quot_step(&mut self, major: usize, base: usize) -> Res<Option<Val>> {
        let end = self.args.len();
        let (Some(subject), Some(function)) = (self.arg(base, end, major), self.arg(base, end, 3))
        else {
            return Ok(None);
        };
        let subject = self.whnf(subject, Mode::Full)?;
        let made = self.head_const(subject).is_some_and(|(name, _)| {
            matches!(
                self.constant(name).map(|c| c.kind),
                Some(Kind::Quot(QuotKind::Ctor))
            )
        });
        let &[element, _, _] = self.heap.args(subject) else {
            return Ok(None);
        };
        if !made {
            return Ok(None);
        }
        self.args
            .truncate(end.saturating_sub(major).saturating_sub(1));
        self.args.push(element);
        Ok(Some(function))
    }

    pub(super) fn arity(&self, at: Val) -> usize {
        self.heap.app_arity(at)
    }

    fn iota(&mut self, name: NameId, levels: u32, at: u32, base: usize) -> Res<Option<Val>> {
        let end = self.args.len();
        let rec = self.recursor(at).ok_or(Fail::Invalid)?;
        let (major_at, prefix, k, eta, proof, induct, params) = (
            rec.major, rec.prefix, rec.k, rec.eta, rec.proof, rec.induct, rec.params,
        );
        let Some(&first) = rec.rules.first() else {
            return Ok(None);
        };
        let Some(major) = self.arg(base, end, major_at) else {
            return Ok(None);
        };
        let rule = if k {
            if !self.k_applies(major, induct, first.ctor, params)? {
                return Ok(None);
            }
            first
        } else {
            let proven = eta && self.is_proof(major, proof)?;
            let found = if proven && self.v320 {
                None
            } else {
                let value = self.whnf(major, Mode::Full)?;
                self.major_fields(value, at)?
            };
            match found {
                Some(rule) => rule,
                None if eta && (self.v320 || !proven) => {
                    let count = u32::try_from(first.fields).map_err(|_| Fail::Nodes)?;
                    self.walk(first.fields)?;
                    for idx in (0..count).rev() {
                        let field = self.projection(induct, idx, major)?;
                        self.args.push(field);
                    }
                    first
                }
                None => return Ok(None),
            }
        };
        let fields = self.args.len().saturating_sub(end);
        let minor = self.arg(base, end, rule.minor).ok_or(Fail::Invalid)?;
        let keep = end.saturating_sub(major_at).saturating_sub(1);
        let (start, calls) = rule.calls;
        if calls != 0 {
            let root = self.const_root(name, levels)?;
            let vars = self.heap.vars_len();
            let mut frame = self.heap.root_frame(root)?;
            for at in 0..prefix {
                let value = self.arg(base, end, at).ok_or(Fail::Invalid)?;
                self.heap.grow(&mut frame, value)?;
            }
            for at in 0..fields {
                let value = self
                    .arg(end, end.saturating_add(fields), at)
                    .ok_or(Fail::Invalid)?;
                self.heap.grow(&mut frame, value)?;
            }
            let from = self.args.len();
            for at in (start..start.saturating_add(calls)).rev() {
                let call = self.library.call(&self.own, at).ok_or(Fail::Invalid)?;
                let call = self.eval(call, frame.scope())?;
                self.args.push(call);
            }
            self.args.extend_from_within(end..from);
            self.heap.truncate_vars(vars);
            self.args.copy_within(from.., keep);
            self.args
                .truncate(keep.saturating_add(fields).saturating_add(calls));
        } else {
            self.args.copy_within(end.., keep);
            self.args.truncate(keep.saturating_add(fields));
        }
        Ok(Some(minor))
    }

    fn is_proof(&mut self, at: Val, known: Proof) -> Res<bool> {
        match known {
            Proof::Always => Ok(true),
            Proof::Never => Ok(false),
            Proof::Maybe => {
                let ty = self.infer(at)?;
                self.is_prop(ty)
            }
        }
    }

    fn major_fields(&mut self, value: Val, at: u32) -> Res<Option<super::constant::Rule>> {
        let value = self.expose_literal(value)?;
        if let Some(number) = self.nat_literal(value) {
            let pred = number.pred();
            let rec = self.recursor(at).ok_or(Fail::Invalid)?;
            if rec.induct != self.word(Word::Nat) {
                return Ok(None);
            }
            let rule = rec.rules.get(usize::from(pred.is_some())).copied();
            if let Some(pred) = pred {
                let pred = self.nat_value(pred)?;
                self.args.push(pred);
            }
            return Ok(rule);
        }
        let (Some(ctor), Some((name, _))) = (self.as_ctor(value), self.head_const(value)) else {
            return Ok(None);
        };
        let start = self.args.len();
        self.spread(value)?;
        let count = self.args.len().saturating_sub(start);
        let rec = self.recursor(at).ok_or(Fail::Invalid)?;
        if let Some(rule) = rec.rules.get(index(ctor.cidx)).copied()
            && rule.ctor == name
            && rule.fields == ctor.fields
            && count == ctor.params.saturating_add(ctor.fields)
        {
            self.args.truncate(start.saturating_add(ctor.fields));
            return Ok(Some(rule));
        }
        self.args.truncate(start);
        Ok(None)
    }

    pub(super) fn projection(&mut self, induct: NameId, idx: u32, subject: Val) -> Res<Val> {
        self.heap.make(Cell::Proj {
            name: induct,
            idx,
            value: subject,
        })
    }

    pub(super) fn k_applies(
        &mut self,
        major: Val,
        induct: NameId,
        ctor: NameId,
        params: usize,
    ) -> Res<bool> {
        let ty = self.infer(major)?;
        let ty = self.whnf(ty, Mode::Full)?;
        let Some((name, levels)) = self.head_const(ty) else {
            return Ok(false);
        };
        if name != induct {
            return Ok(false);
        }
        let count = self.arity(ty);
        if count <= params {
            return Ok(count == params);
        }
        self.walk(params)?;
        let family = self.heap.prefix(ty, params)?;
        let made = self.ctor_type(ctor, levels, family)?;
        self.conv(ty, made)
    }

    pub(super) fn ctor_type(&mut self, ctor: NameId, levels: u32, family: Val) -> Res<Val> {
        let head = self.heap.make(Cell::Const { name: ctor, levels })?;
        let ty = self.infer(head)?;
        self.nested(|core, base| {
            core.spread(family)?;
            core.apply_type(ty, base)
        })
    }
}

#[cfg(test)]
mod fused_test;
#[cfg(test)]
mod proj_spine_test;
