use alloc::vec;
use alloc::vec::Vec;

use super::fail::{Fail, Res};
use super::state::{Core, Mode, Side};
use super::table::{hash1, index};
use super::term::{Node, SCRATCH, TermId};
use super::value::{Cell, Scope, Val};
use super::words::Word;
use crate::level::{LevelId, NameId};

const START: usize = 1 << 6;
const TOP: Scope = Scope::empty();

const INDEX_THRESHOLD: usize = 16;

#[derive(Clone, Copy)]
struct LocalSlot {
    id: u32,
    pos: u32,
    used: bool,
}

impl LocalSlot {
    const EMPTY: Self = Self {
        id: 0,
        pos: u32::MAX,
        used: false,
    };
}

pub(super) struct LocalIndex {
    slots: Vec<LocalSlot>,
    prev: Vec<u32>,
}

impl LocalIndex {
    pub(super) fn with_capacity(len: usize) -> Res<Self> {
        let cap = len
            .checked_mul(2)
            .and_then(usize::checked_next_power_of_two)
            .ok_or(Fail::Nodes)?;
        Ok(Self {
            slots: vec![LocalSlot::EMPTY; cap.max(START)],
            prev: Vec::with_capacity(len),
        })
    }

    pub(super) fn push(&mut self, id: u32, pos: u32) -> Res<()> {
        if pos == u32::MAX {
            return Err(Fail::Nodes.into());
        }
        let mask = self.slots.len().wrapping_sub(1);
        let mut at = index(hash1(u64::from(id))) & mask;
        loop {
            let slot = self.slots.get_mut(at).ok_or(Fail::Invalid)?;
            if !slot.used || slot.id == id {
                let old = if slot.used { slot.pos } else { u32::MAX };
                *slot = LocalSlot {
                    id,
                    pos,
                    used: true,
                };
                self.prev.push(old);
                return Ok(());
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    pub(super) fn build(locals: &[u32]) -> Res<Option<Self>> {
        if locals.len() <= INDEX_THRESHOLD {
            return Ok(None);
        }
        let mut built = Self::with_capacity(locals.len())?;
        for (idx, &id) in locals.iter().enumerate() {
            built.push(id, u32::try_from(idx).map_err(|_| Fail::Nodes)?)?;
        }
        Ok(Some(built))
    }

    #[inline]
    fn find(&self, id: u32, len: usize) -> Option<u32> {
        let mask = self.slots.len().wrapping_sub(1);
        let mut at = index(hash1(u64::from(id))) & mask;
        loop {
            let slot = self.slots.get(at)?;
            if !slot.used {
                return None;
            }
            if slot.id == id {
                if slot.pos == u32::MAX {
                    return None;
                }
                let last = u32::try_from(len.checked_sub(1)?).ok()?;
                return last.checked_sub(slot.pos);
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    #[inline]
    pub(super) fn pop(&mut self, id: u32) {
        let Some(old) = self.prev.pop() else {
            return;
        };
        let mask = self.slots.len().wrapping_sub(1);
        let mut at = index(hash1(u64::from(id))) & mask;
        while let Some(slot) = self.slots.get_mut(at) {
            if !slot.used {
                return;
            }
            if slot.id == id {
                slot.pos = old;
                return;
            }
            at = at.wrapping_add(1) & mask;
        }
    }
}

#[inline]
fn find_in(locals: &[u32], lookup: Option<&LocalIndex>, id: u32) -> Res<Option<u32>> {
    if let Some(lookup) = lookup {
        return Ok(lookup.find(id, locals.len()));
    }
    let Some(at) = locals.iter().rev().position(|&l| l == id) else {
        return Ok(None);
    };
    Ok(Some(u32::try_from(at).map_err(|_| Fail::Nodes)?))
}

#[derive(Clone, Copy)]
pub(super) struct BinderView<'a> {
    pub(super) locals: &'a [u32],
    pub(super) min_level: u32,
    pub(super) lookup: Option<&'a LocalIndex>,
    pub(super) outer: Option<(&'a [u32], Option<&'a LocalIndex>)>,
}

impl<'a> BinderView<'a> {
    const fn local(locals: &'a [u32], min_level: u32, lookup: Option<&'a LocalIndex>) -> Self {
        Self {
            locals,
            min_level,
            lookup,
            outer: None,
        }
    }

    #[inline]
    fn position(self, id: u32) -> Res<Option<u32>> {
        if let Some(pos) = find_in(self.locals, self.lookup, id)? {
            return Ok(Some(pos));
        }
        let Some((outer, lookup)) = self.outer else {
            return Ok(None);
        };
        let Some(pos) = find_in(outer, lookup, id)? else {
            return Ok(None);
        };
        let offset = u32::try_from(self.locals.len()).map_err(|_| Fail::Nodes)?;
        Ok(Some(pos.checked_add(offset).ok_or(Fail::Nodes)?))
    }
}

const SESSION_ENTRIES: usize = 1;
const PACKED_TAG: u32 = 1 << 31;
const PACKED_DEPTH_MAX: u32 = (1 << 15) - 1;

pub(super) struct TelescopeMemo {
    bound: Option<u16>,
    started: bool,
    overflowed: bool,
    entries: usize,
}

impl TelescopeMemo {
    pub(super) const fn new() -> Self {
        Self {
            bound: None,
            started: false,
            overflowed: false,
            entries: 0,
        }
    }

    pub(super) fn binder(&mut self, core: &mut Core<'_>, count: usize, root: TermId) {
        let previous = self.bound;
        self.bound = u16::try_from(count).ok().filter(|_| core.caches.enabled(7));
        if !self.started
            || self.bound.is_none()
            || self.overflowed
            || (previous.is_some() && self.bound <= previous)
            || (self.entries >= SESSION_ENTRIES && self.find(core, root, 1).is_none())
        {
            core.quote_map.begin();
            self.started = true;
            self.overflowed = false;
            self.entries = 0;
        }
    }

    fn keys(&self, next: u32) -> Option<(u32, Option<u32>)> {
        if next >= PACKED_TAG {
            return None;
        }
        let Some(bound) = self.bound.filter(|_| next != 0 && next <= PACKED_DEPTH_MAX) else {
            return Some((next, None));
        };
        let exact = PACKED_TAG | (u32::from(bound) << 15) | next;
        let shifted = u16::try_from(next)
            .ok()?
            .checked_add(bound)
            .map(|sum| PACKED_TAG | (u32::from(sum) << 15));
        Some((exact, shifted))
    }

    pub(super) fn find(&self, core: &Core<'_>, term: TermId, next: u32) -> Option<TermId> {
        let (exact, shifted) = self.keys(next)?;
        shifted
            .and_then(|key| core.quote_map.find(term, key))
            .or_else(|| core.quote_map.find(term, exact))
    }

    pub(super) fn note(
        &mut self,
        core: &mut Core<'_>,
        term: TermId,
        next: u32,
        result: TermId,
        shiftable: bool,
    ) {
        let Some((exact, shifted)) = self.keys(next) else {
            return;
        };
        let key = if shiftable {
            shifted.unwrap_or(exact)
        } else {
            exact
        };
        core.quote_map.note(term, key, result);
        if self.bound.is_some() {
            self.overflowed |= next > PACKED_DEPTH_MAX;
            self.entries = self.entries.saturating_add(1);
        }
    }

    fn note_abstraction(&mut self, core: &mut Core<'_>, term: TermId, next: u32, result: TermId) {
        let fully_abstracted =
            self.bound.is_some() && result != term && core.heap.terms.level(result) == 0;
        self.note(core, term, next, result, fully_abstracted);
    }
}

enum AbstractStage {
    AppRight,
    AppDone { f2: TermId },
    ProjDone,
    BindBody,
    BindDone { ty2: TermId },
    LetVal,
    LetBody { ty2: TermId },
    LetDone { ty2: TermId, val2: TermId },
}

struct AbstractFrame {
    term: TermId,
    next: u32,
    stage: AbstractStage,
}

enum AbstractStep {
    Down(TermId, u32),
    Done(TermId),
}

struct QuoteProjFrame {
    at: Val,
    name: NameId,
    idx: u32,
}

struct ImportProjFrame {
    term: TermId,
    name: NameId,
    idx: u32,
}

impl Core<'_> {
    pub(super) fn local_term(&mut self, at: Val) -> Res<TermId> {
        let level = self.heap.level(at);
        self.make(Node::FVar { id: at.0, level })
    }

    pub(super) fn quote(&mut self, at: Val) -> Res<TermId> {
        let known = self.caches.get(Side::Quote, at);
        if known != Val::NONE {
            return Ok(TermId(known.0));
        }
        self.tick()?;
        self.enter()?;
        let vars = self.heap.vars_len();
        let result = self.quote_cell(at);
        self.heap.truncate_vars(vars);
        self.leave();
        let result = result?;
        self.caches.set(Side::Quote, at, Val(result.0));
        Ok(result)
    }

    fn quote_cell(&mut self, at: Val) -> Res<TermId> {
        let node = match self.heap.cell(at) {
            Cell::App { .. } | Cell::AppStep { .. } => return self.quote_spine(at),
            Cell::Const { name, levels } => Node::Const { name, levels },
            Cell::Sort(level) => Node::Sort(level),
            Cell::Local { .. } => return self.local_term(at),
            Cell::Nat(id) => Node::Nat(id),
            Cell::Str(id) => Node::Str(id),
            Cell::Bytes(id) => Node::Bytes(id),
            Cell::Proj { name, idx, value } => return self.quote_proj(name, idx, value),
            cell @ (Cell::Lam { .. } | Cell::Pi { .. } | Cell::PiOf(_)) => {
                let is_lam = matches!(cell, Cell::Lam { .. });
                let domain = self.domain(at)?;
                let local = self.open_with(&[at], domain)?;
                let next = self.codomain(at, local)?;
                if self.caches.get(Side::Quote, next) != Val::NONE
                    || !matches!(
                        self.heap.cell(next),
                        Cell::Lam { .. } | Cell::Pi { .. } | Cell::PiOf(_)
                    )
                {
                    let body = self.quote(next)?;
                    let body = self.abstracted(body, &[local.0])?;
                    let ty = self.quote(domain)?;
                    if is_lam {
                        Node::Lam(ty, body)
                    } else {
                        Node::Pi(ty, body)
                    }
                } else {
                    return self.quote_binders(is_lam, domain, local, next);
                }
            }
            Cell::Thunk { .. } | Cell::Void | Cell::Erased => return Err(Fail::Invalid.into()),
        };
        self.make(node)
    }

    fn quote_proj(&mut self, name: NameId, idx: u32, mut cur: Val) -> Res<TermId> {
        let metered = self.meter_frames();
        let mut frames = Vec::new();
        let result = (|| {
            self.push_child_frame(
                &mut frames,
                QuoteProjFrame {
                    at: Val::NONE,
                    name,
                    idx,
                },
                metered,
            )?;
            let mut term = loop {
                let known = self.caches.get(Side::Quote, cur);
                if known != Val::NONE {
                    break TermId(known.0);
                }
                let Cell::Proj {
                    name: proj_name,
                    idx: proj_idx,
                    value: inner,
                } = self.heap.cell(cur)
                else {
                    break self.quote(cur)?;
                };
                self.tick()?;
                self.push_child_frame(
                    &mut frames,
                    QuoteProjFrame {
                        at: cur,
                        name: proj_name,
                        idx: proj_idx,
                    },
                    metered,
                )?;
                cur = inner;
            };
            while let Some(frame) = self.pop_child_frame(&mut frames, metered) {
                term = self.make(Node::Proj {
                    name: frame.name,
                    idx: frame.idx,
                    value: term,
                })?;
                if frame.at != Val::NONE {
                    self.caches.set(Side::Quote, frame.at, Val(term.0));
                }
            }
            Ok(term)
        })();
        self.drop_child_frames(&mut frames, metered);
        result
    }

    fn quote_spine(&mut self, at: Val) -> Res<TermId> {
        let (mut base, mut known, mut steps) = (at, Val::NONE, Vec::new());
        while known == Val::NONE
            && let Cell::AppStep { prev, arg, .. } = self.heap.cell(base)
        {
            steps.push((base, arg));
            base = prev;
            known = self.caches.get(Side::Quote, base);
        }
        let (mut term, flat) = if known == Val::NONE {
            (self.quote(self.heap.head(base))?, self.heap.app_arity(base))
        } else {
            (TermId(known.0), 0)
        };
        let cost = self.heap.app_arity(at).saturating_sub(1);
        self.spend(u64::try_from(cost).map_err(|_| Fail::Nodes)?)?;
        for past in (0..flat).rev() {
            let arg = self.quote(self.heap.app_arg(base, past).ok_or(Fail::Invalid)?)?;
            term = self.heap.terms.app(term, arg)?;
        }
        if known == Val::NONE && !steps.is_empty() {
            self.caches.set(Side::Quote, base, Val(term.0));
        }
        while let Some((step, arg)) = steps.pop() {
            let arg = self.quote(arg)?;
            term = self.heap.terms.app(term, arg)?;
            self.caches.set(Side::Quote, step, Val(term.0));
        }
        Ok(term)
    }

    fn quote_binders(
        &mut self,
        first_lam: bool,
        first_domain: Val,
        first_local: Val,
        mut cur: Val,
    ) -> Res<TermId> {
        let max_binders = index(self.limits.max_nodes.min(SCRATCH.saturating_sub(1)));
        if max_binders < 2 {
            return Err(Fail::Nodes.into());
        }
        let mut binders = vec![(first_lam, first_domain)];
        let mut locals = vec![first_local.0];
        let mut min_levels = vec![self.heap.level(first_local).max(1)];
        loop {
            if binders.len() >= max_binders {
                return Err(Fail::Nodes.into());
            }
            self.tick()?;
            let is_lam = matches!(self.heap.cell(cur), Cell::Lam { .. });
            let domain = self.domain(cur)?;
            let local = self.open_with(&[cur], domain)?;
            let next = self.codomain(cur, local)?;
            let local_level = self.heap.level(local).max(1);
            let next_min = min_levels
                .last()
                .copied()
                .unwrap_or(local_level)
                .min(local_level);
            binders.push((is_lam, domain));
            locals.push(local.0);
            min_levels.push(next_min);
            cur = next;
            if self.caches.get(Side::Quote, cur) != Val::NONE
                || !matches!(
                    self.heap.cell(cur),
                    Cell::Lam { .. } | Cell::Pi { .. } | Cell::PiOf(_)
                )
            {
                break;
            }
        }
        let body = self.quote(cur)?;
        let mut lookup = LocalIndex::build(&locals)?;
        let min_level = min_levels.last().copied().unwrap_or(1);
        let mut body =
            self.abstracted_with(body, BinderView::local(&locals, min_level, lookup.as_ref()))?;
        while let Some((is_lam, domain)) = binders.pop() {
            if let Some(popped) = locals.pop()
                && let Some(lookup) = &mut lookup
            {
                lookup.pop(popped);
            }
            min_levels.pop();
            let ty = self.quote(domain)?;
            let ty = match min_levels.last().copied() {
                Some(min_level) => self
                    .abstracted_with(ty, BinderView::local(&locals, min_level, lookup.as_ref()))?,
                None => ty,
            };
            body = self.make(if is_lam {
                Node::Lam(ty, body)
            } else {
                Node::Pi(ty, body)
            })?;
        }
        Ok(body)
    }

    pub(super) fn abstracted(&mut self, term: TermId, locals: &[u32]) -> Res<TermId> {
        let min_level = locals
            .iter()
            .map(|&id| self.heap.level(Val(id)))
            .min()
            .unwrap_or(0)
            .max(1);
        if self.heap.terms.level(term) < min_level || locals.is_empty() {
            return Ok(term);
        }
        let lookup = LocalIndex::build(locals)?;
        self.abstracted_with(term, BinderView::local(locals, min_level, lookup.as_ref()))
    }

    pub(super) fn abstracted_with(&mut self, term: TermId, view: BinderView<'_>) -> Res<TermId> {
        let level = self.heap.terms.level(term);
        let empty = view.locals.is_empty() && view.outer.is_none_or(|(outer, _)| outer.is_empty());
        if level == 0 || empty || level < view.min_level {
            return Ok(term);
        }
        self.quote_map.begin();
        self.abstract_at(term, view, 0)
    }

    fn abstract_at(&mut self, root: TermId, view: BinderView<'_>, start_depth: u32) -> Res<TermId> {
        self.abstract_in(root, view, start_depth, &mut TelescopeMemo::new())
    }

    pub(super) fn abstract_in(
        &mut self,
        root: TermId,
        view: BinderView<'_>,
        start_depth: u32,
        memo: &mut TelescopeMemo,
    ) -> Res<TermId> {
        if self.heap.terms.level(root) < view.min_level {
            return Ok(root);
        }
        let next = start_depth.checked_add(1).ok_or(Fail::Nodes)?;
        if let Some(known) = memo.find(self, root, next) {
            return Ok(known);
        }
        self.tick()?;
        self.enter()?;
        let result = self.abstract_loop(root, view, start_depth, next, memo);
        self.leave();
        result
    }

    fn abstract_step(
        &mut self,
        term: TermId,
        view: BinderView<'_>,
        depth: u32,
        next: u32,
        frames: &mut Vec<AbstractFrame>,
    ) -> Res<AbstractStep> {
        match self.node(term) {
            Node::FVar { id, .. } => {
                let res = match view.position(id)? {
                    Some(at) => self.make(Node::BVar(depth.checked_add(at).ok_or(Fail::Nodes)?))?,
                    None => term,
                };
                Ok(AbstractStep::Done(res))
            }
            Node::App(f, _) => {
                frames.push(AbstractFrame {
                    term,
                    next,
                    stage: AbstractStage::AppRight,
                });
                Ok(AbstractStep::Down(f, depth))
            }
            Node::Proj { value, .. } => {
                frames.push(AbstractFrame {
                    term,
                    next,
                    stage: AbstractStage::ProjDone,
                });
                Ok(AbstractStep::Down(value, depth))
            }
            Node::Lam(ty, _) | Node::Pi(ty, _) => {
                frames.push(AbstractFrame {
                    term,
                    next,
                    stage: AbstractStage::BindBody,
                });
                Ok(AbstractStep::Down(ty, depth))
            }
            Node::Let(ty, _, _) => {
                frames.push(AbstractFrame {
                    term,
                    next,
                    stage: AbstractStage::LetVal,
                });
                Ok(AbstractStep::Down(ty, depth))
            }
            _ => Ok(AbstractStep::Done(term)),
        }
    }

    fn abstract_loop(
        &mut self,
        root: TermId,
        view: BinderView<'_>,
        start_depth: u32,
        root_next: u32,
        memo: &mut TelescopeMemo,
    ) -> Res<TermId> {
        let mut frames = Vec::new();
        let mut cur = match self.abstract_step(root, view, start_depth, root_next, &mut frames)? {
            AbstractStep::Down(child, depth) => (child, depth),
            AbstractStep::Done(res) => {
                memo.note_abstraction(self, root, root_next, res);
                return Ok(res);
            }
        };
        loop {
            let (term, depth) = cur;
            let mut result = if self.heap.terms.level(term) < view.min_level {
                term
            } else {
                let next = depth.checked_add(1).ok_or(Fail::Nodes)?;
                if let Some(known) = memo.find(self, term, next) {
                    known
                } else {
                    self.tick()?;
                    match self.abstract_step(term, view, depth, next, &mut frames)? {
                        AbstractStep::Down(child, child_depth) => {
                            cur = (child, child_depth);
                            continue;
                        }
                        AbstractStep::Done(res) => {
                            memo.note_abstraction(self, term, next, res);
                            res
                        }
                    }
                }
            };
            loop {
                let Some(frame) = frames.pop() else {
                    return Ok(result);
                };
                let (term, next) = (frame.term, frame.next);
                let depth = next.wrapping_sub(1);
                match self.abstract_finish(frame, depth, result, &mut frames)? {
                    AbstractStep::Down(child, child_depth) => {
                        cur = (child, child_depth);
                        break;
                    }
                    AbstractStep::Done(res) => {
                        memo.note_abstraction(self, term, next, res);
                        result = res;
                    }
                }
            }
        }
    }

    fn abstract_finish(
        &mut self,
        frame: AbstractFrame,
        depth: u32,
        result: TermId,
        frames: &mut Vec<AbstractFrame>,
    ) -> Res<AbstractStep> {
        match (frame.stage, self.node(frame.term)) {
            (AbstractStage::AppRight, Node::App(_, x)) => {
                frames.push(AbstractFrame {
                    term: frame.term,
                    next: frame.next,
                    stage: AbstractStage::AppDone { f2: result },
                });
                Ok(AbstractStep::Down(x, depth))
            }
            (AbstractStage::AppDone { f2 }, Node::App(f, x)) => {
                let res = if f2 == f && result == x {
                    frame.term
                } else {
                    self.heap.terms.app(f2, result)?
                };
                Ok(AbstractStep::Done(res))
            }
            (AbstractStage::ProjDone, Node::Proj { name, idx, value }) => {
                let res = if result == value {
                    frame.term
                } else {
                    self.make(Node::Proj {
                        name,
                        idx,
                        value: result,
                    })?
                };
                Ok(AbstractStep::Done(res))
            }
            (AbstractStage::BindBody, Node::Lam(_, body) | Node::Pi(_, body)) => {
                frames.push(AbstractFrame {
                    term: frame.term,
                    next: frame.next,
                    stage: AbstractStage::BindDone { ty2: result },
                });
                Ok(AbstractStep::Down(body, frame.next))
            }
            (AbstractStage::BindDone { ty2 }, Node::Lam(ty, body)) => {
                let res = if ty2 == ty && result == body {
                    frame.term
                } else {
                    self.make(Node::Lam(ty2, result))?
                };
                Ok(AbstractStep::Done(res))
            }
            (AbstractStage::BindDone { ty2 }, Node::Pi(ty, body)) => {
                let res = if ty2 == ty && result == body {
                    frame.term
                } else {
                    self.make(Node::Pi(ty2, result))?
                };
                Ok(AbstractStep::Done(res))
            }
            (AbstractStage::LetVal, Node::Let(_, value, _)) => {
                frames.push(AbstractFrame {
                    term: frame.term,
                    next: frame.next,
                    stage: AbstractStage::LetBody { ty2: result },
                });
                Ok(AbstractStep::Down(value, depth))
            }
            (AbstractStage::LetBody { ty2 }, Node::Let(_, _, body)) => {
                frames.push(AbstractFrame {
                    term: frame.term,
                    next: frame.next,
                    stage: AbstractStage::LetDone { ty2, val2: result },
                });
                Ok(AbstractStep::Down(body, frame.next))
            }
            (AbstractStage::LetDone { ty2, val2 }, Node::Let(ty, value, body)) => {
                let res = if ty2 == ty && val2 == value && result == body {
                    frame.term
                } else {
                    self.make(Node::Let(ty2, val2, result))?
                };
                Ok(AbstractStep::Done(res))
            }
            _ => Err(Fail::Invalid.into()),
        }
    }

    pub(super) fn open_term(&mut self, term: TermId) -> Res<Val> {
        self.eval(term, &TOP)
    }

    pub(super) fn reduce(&mut self, term: TermId) -> Res<TermId> {
        if matches!(
            self.node(term),
            Node::Pi(..) | Node::Lam(..) | Node::Sort(_)
        ) {
            return Ok(term);
        }
        let prev = self.no_erase();
        self.set_no_erase(true);
        let result = (|| {
            let at = self.open_term(term)?;
            let value = self.whnf(at, Mode::Full)?;
            self.quote(value)
        })();
        self.set_no_erase(prev);
        result
    }

    pub(super) fn type_of(&mut self, term: TermId) -> Res<TermId> {
        let prev = self.no_erase();
        self.set_no_erase(true);
        let result = (|| {
            let ty = self.check(term, &TOP, false)?.ty;
            self.quote(ty)
        })();
        self.set_no_erase(prev);
        result
    }

    pub(super) fn imported(&mut self, term: TermId) -> Res<TermId> {
        if !term.is_base() {
            return Ok(term);
        }
        let persist = self.caches.enabled(7);
        if !persist {
            self.quote_map.begin();
        }
        self.import_at(term, persist)
    }

    pub(super) fn import_at(&mut self, term: TermId, persist: bool) -> Res<TermId> {
        if !term.is_base() {
            return Ok(term);
        }
        let found = if persist {
            self.import_cache.find(term, 1)
        } else {
            self.quote_map.find(term, 1)
        };
        if let Some(known) = found {
            return Ok(known);
        }
        self.tick()?;
        self.enter()?;
        let result = (|| match self.node(term) {
            Node::App(a, b) => {
                let a = self.import_at(a, persist)?;
                let b = self.import_at(b, persist)?;
                self.heap.terms.app(a, b)
            }
            Node::Lam(a, b) | Node::Pi(a, b) => {
                let a = self.import_at(a, persist)?;
                let b = self.import_at(b, persist)?;
                let node = if matches!(self.node(term), Node::Lam(..)) {
                    Node::Lam(a, b)
                } else {
                    Node::Pi(a, b)
                };
                self.make(node)
            }
            Node::Let(a, b, c) => {
                let a = self.import_at(a, persist)?;
                let b = self.import_at(b, persist)?;
                let c = self.import_at(c, persist)?;
                self.make(Node::Let(a, b, c))
            }
            Node::Proj { name, idx, value } => self.import_proj(name, idx, value, persist),
            node => self.make(node),
        })();
        self.leave();
        let result = result?;
        if persist {
            self.import_cache.note(term, 1, result);
        } else {
            self.quote_map.note(term, 1, result);
        }
        Ok(result)
    }

    fn import_proj(
        &mut self,
        name: NameId,
        idx: u32,
        mut cur: TermId,
        persist: bool,
    ) -> Res<TermId> {
        let metered = self.meter_frames();
        let mut frames = Vec::new();
        let result = (|| {
            self.push_child_frame(
                &mut frames,
                ImportProjFrame {
                    term: cur,
                    name,
                    idx,
                },
                metered,
            )?;
            let mut value = loop {
                if !cur.is_base() {
                    break cur;
                }
                let found = if persist {
                    self.import_cache.find(cur, 1)
                } else {
                    self.quote_map.find(cur, 1)
                };
                if let Some(known) = found {
                    break known;
                }
                let Node::Proj {
                    name: proj_name,
                    idx: proj_idx,
                    value: inner,
                } = self.node(cur)
                else {
                    break self.import_at(cur, persist)?;
                };
                self.tick()?;
                self.push_child_frame(
                    &mut frames,
                    ImportProjFrame {
                        term: cur,
                        name: proj_name,
                        idx: proj_idx,
                    },
                    metered,
                )?;
                cur = inner;
            };
            while let Some(frame) = self.pop_child_frame(&mut frames, metered) {
                value = self.make(Node::Proj {
                    name: frame.name,
                    idx: frame.idx,
                    value,
                })?;
                if !frames.is_empty() {
                    if persist {
                        self.import_cache.note(frame.term, 1, value);
                    } else {
                        self.quote_map.note(frame.term, 1, value);
                    }
                }
            }
            Ok(value)
        })();
        self.drop_child_frames(&mut frames, metered);
        result
    }

    pub(super) fn sort_term(&mut self, term: TermId) -> Res<LevelId> {
        Ok(self.check_sort(term, &TOP, false)?.0)
    }

    pub(super) fn equal(&mut self, a: TermId, b: TermId) -> Res<bool> {
        let left = self.open_term(a)?;
        let right = self.open_term(b)?;
        self.conv(left, right)
    }

    pub(super) fn var(&mut self, ty: TermId) -> Res<TermId> {
        let val = self.open_term(ty)?;
        self.var_val(ty, val)
    }

    pub(super) fn var_val(&mut self, written: TermId, ty: Val) -> Res<TermId> {
        let level = self.heap.level(ty).max(self.fresh_level);
        let local = self.heap.local(level, ty)?;
        self.var_types.insert(local.0, written);
        self.fresh_level = level.checked_add(1).ok_or(Fail::Nodes)?;
        self.local_term(local)
    }

    pub(super) fn var_type(&self, var: TermId) -> Res<TermId> {
        let Node::FVar { id, .. } = self.node(var) else {
            return Err(Fail::Invalid.into());
        };
        self.var_types
            .get(&id)
            .copied()
            .ok_or_else(|| Fail::Invalid.into())
    }

    pub(super) fn bound(&mut self, vars: &[TermId], body: TermId, lambda: bool) -> Res<TermId> {
        let mut ids = Vec::with_capacity(vars.len());
        let mut min_levels = Vec::with_capacity(vars.len());
        for &var in vars {
            let Node::FVar { id, .. } = self.node(var) else {
                return Err(Fail::Invalid.into());
            };
            let level = self.heap.level(Val(id)).max(1);
            min_levels.push(min_levels.last().copied().unwrap_or(level).min(level));
            ids.push(id);
        }
        let mut lookup = LocalIndex::build(&ids)?;
        let mut body = match min_levels.last().copied() {
            Some(min_level) => {
                self.abstracted_with(body, BinderView::local(&ids, min_level, lookup.as_ref()))?
            }
            None => body,
        };
        for &var in vars.iter().rev() {
            if let Some(popped) = ids.pop()
                && let Some(lookup) = &mut lookup
            {
                lookup.pop(popped);
            }
            min_levels.pop();
            let ty = self.var_type(var)?;
            let ty = match min_levels.last().copied() {
                Some(min_level) => {
                    self.abstracted_with(ty, BinderView::local(&ids, min_level, lookup.as_ref()))?
                }
                None => ty,
            };
            body = self.make(if lambda {
                Node::Lam(ty, body)
            } else {
                Node::Pi(ty, body)
            })?;
        }
        Ok(body)
    }

    pub(super) fn app(&mut self, f: TermId, x: TermId) -> Res<TermId> {
        self.heap.terms.app(f, x)
    }

    pub(super) fn apps(&mut self, mut head: TermId, args: &[TermId]) -> Res<TermId> {
        for &arg in args {
            head = self.app(head, arg)?;
        }
        Ok(head)
    }

    pub(super) fn con(&mut self, name: NameId, levels: &[LevelId]) -> Res<TermId> {
        let levels = self.heap.terms.level_list(levels)?;
        self.make(Node::Const { name, levels })
    }

    pub(super) fn word_app(&mut self, word: Word, args: &[TermId]) -> Res<TermId> {
        let head = self.con(self.word(word), &[])?;
        self.apps(head, args)
    }

    pub(super) fn unwind(&self, mut term: TermId) -> (TermId, Vec<TermId>) {
        let mut args = Vec::new();
        while let Node::App(f, x) = self.node(term) {
            args.push(x);
            term = f;
        }
        args.reverse();
        (term, args)
    }
}

#[cfg(test)]
mod quote_binders_test;

#[cfg(test)]
mod tests {
    use alloc::collections::BTreeMap;
    use alloc::vec::Vec;

    use super::super::recall::QuoteMap;
    use super::{BinderView, LocalIndex};
    use crate::nbe::term::TermId;

    #[test]
    fn quote_map_generation_wraparound_and_eviction_never_leak_stale_entries() {
        let mut map = QuoteMap::new(128);
        let mut model: BTreeMap<(u32, u32), TermId> = BTreeMap::new();
        let mut probes: Vec<(TermId, u32)> = Vec::new();
        let mut state = 0x9e37_79b9_7f4a_7c15_u64;
        let mut next = || -> u32 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            u32::try_from(state & u64::from(u32::MAX)).unwrap_or(0)
        };

        for place in 0..4_u32 {
            for id in 0..48_u32 {
                let term = TermId(if id & 1 == 0 { id } else { id | (1 << 31) });
                probes.push((term, place));
                map.note(term, place, TermId(id.saturating_add(100)));
            }
        }
        assert!(map.held() > 0);
        map.clear();
        assert_eq!(map.held(), 0);
        for &(term, place) in &probes {
            assert_eq!(map.find(term, place), None);
        }

        map.stamp = u32::MAX.wrapping_sub(2);
        for round in 0..12_u32 {
            let empty_round = round == 4 || round == 8;
            if !empty_round {
                let count = if round == 2 || round == 6 {
                    300_u32
                } else {
                    80_u32
                };
                for step in 0..count {
                    let term = TermId((next() & 0x7f) | if next() & 1 == 0 { 0 } else { 1 << 31 });
                    let place = next() & 3;
                    let result = TermId(
                        round
                            .saturating_mul(1_000)
                            .saturating_add(step)
                            .saturating_add(1),
                    );
                    map.note(term, place, result);
                    model.insert((term.0, place), result);
                    if let Some(found) = map.find(term, place) {
                        assert_eq!(found, result, "round {round} step {step}");
                    }
                }
                for &(term, place) in &probes {
                    let got = map.find(term, place);
                    match model.get(&(term.0, place)) {
                        Some(&expected) => {
                            if let Some(found) = got {
                                assert_eq!(found, expected, "round {round}");
                            }
                        }
                        None => assert_eq!(got, None, "stale leak round {round}"),
                    }
                }
            }
            map.begin();
            model.clear();
            assert_eq!(map.held(), 0, "round {round}");
            for &(term, place) in &probes {
                assert_eq!(map.find(term, place), None, "after clear round {round}");
            }
        }
        assert!(map.stamp >= 1 && map.stamp < 16);
    }

    #[test]
    fn local_index_matches_reverse_scan_across_shadowed_pops() {
        let mut state = 0x517c_c1b7_2722_0a95_u64;
        let mut next = || -> u32 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            u32::try_from(state & u64::from(u32::MAX)).unwrap_or(0)
        };
        for len in [0_usize, 1, 16, 17, 32, 64, 192] {
            for mask in [0_u32, 3, 15, 63] {
                let mut locals = Vec::with_capacity(len);
                let mut queries = Vec::from([0_u32, 1, u32::MAX.wrapping_sub(1), u32::MAX]);
                for _ in 0..len {
                    let id = next() & mask;
                    locals.push(id);
                }
                for probe in 0..=mask.min(47) {
                    queries.push(probe);
                }
                let built = LocalIndex::build(&locals);
                assert!(built.is_ok(), "len={len} mask={mask}");
                let mut lookup = built.ok().flatten();
                loop {
                    let view = BinderView::local(&locals, 1, lookup.as_ref());
                    for &id in &queries {
                        let expected = locals
                            .iter()
                            .rev()
                            .position(|&entry| entry == id)
                            .and_then(|at| u32::try_from(at).ok());
                        assert_eq!(
                            view.position(id),
                            Ok(expected),
                            "len={} mask={mask} id={id}",
                            locals.len()
                        );
                    }
                    let Some(popped) = locals.pop() else {
                        break;
                    };
                    if let Some(lookup) = &mut lookup {
                        lookup.pop(popped);
                    }
                }
            }
        }
    }
}
