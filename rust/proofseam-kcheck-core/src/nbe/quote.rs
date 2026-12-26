use alloc::vec;
use alloc::vec::Vec;

use super::caches::Side;
use super::fail::{Fail, Res};
use super::state::{Core, Mode};
use super::table::{hash1, index, pair};
use super::term::{Node, TermId};
use super::value::{Cell, Scope, Val};
use super::words::Word;
use crate::level::{LevelId, NameId};

const START: usize = 1 << 6;
const TOP: Scope = Scope::empty();

#[derive(Clone, Copy, Debug)]
struct QuoteSlot {
    key: u64,
    value: u32,
    stamp: u32,
}

impl QuoteSlot {
    const EMPTY: Self = Self {
        key: 0,
        value: 0,
        stamp: 0,
    };
}

#[derive(Clone, Debug)]
pub(super) struct QuoteMap {
    slots: Vec<QuoteSlot>,
    len: usize,
    limit: usize,
    stamp: u32,
}

impl QuoteMap {
    pub(super) const fn new(limit: usize) -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
            limit,
            stamp: 1,
        }
    }

    pub(super) fn begin(&mut self) {
        if self.len == 0 {
            return;
        }
        self.len = 0;
        if let Some(next) = self.stamp.checked_add(1) {
            self.stamp = next;
        } else {
            self.slots.fill(QuoteSlot::EMPTY);
            self.stamp = 1;
        }
    }

    pub(super) fn clear(&mut self) {
        self.begin();
    }

    #[cfg(test)]
    pub(super) fn held(&self) -> usize {
        self.slots
            .iter()
            .filter(|slot| slot.stamp == self.stamp)
            .count()
    }

    #[inline]
    pub(super) fn find(&self, term: TermId, place: u32) -> Option<TermId> {
        if self.len == 0 {
            return None;
        }
        let mask = self.slots.len().wrapping_sub(1);
        let key = pair(place, term.0);
        let mut at = index(hash1(key)) & mask;
        loop {
            let slot = self.slots.get(at)?;
            if slot.stamp != self.stamp {
                return None;
            }
            if slot.key == key {
                return Some(TermId(slot.value));
            }
            at = at.wrapping_add(1) & mask;
        }
    }

    #[inline]
    pub(super) fn note(&mut self, term: TermId, place: u32, result: TermId) {
        if self.len.wrapping_mul(2) >= self.slots.len() {
            self.grow();
        }
        let key = pair(place, term.0);
        if place_slot(&mut self.slots, self.stamp, key, result.0) {
            self.len = self.len.saturating_add(1);
        }
    }

    #[cold]
    fn grow(&mut self) {
        if self.len >= self.limit && !self.slots.is_empty() {
            self.begin();
            return;
        }
        let size = self.slots.len().wrapping_mul(2).max(START);
        let old = core::mem::replace(&mut self.slots, vec![QuoteSlot::EMPTY; size]);
        for slot in old {
            if slot.stamp == self.stamp {
                place_slot(&mut self.slots, self.stamp, slot.key, slot.value);
            }
        }
    }
}

fn place_slot(slots: &mut [QuoteSlot], stamp: u32, key: u64, value: u32) -> bool {
    let mask = slots.len().wrapping_sub(1);
    let mut at = index(hash1(key)) & mask;
    while let Some(slot) = slots.get_mut(at) {
        if slot.stamp != stamp || slot.key == key {
            let fresh = slot.stamp != stamp;
            *slot = QuoteSlot { key, value, stamp };
            return fresh;
        }
        at = at.wrapping_add(1) & mask;
    }
    false
}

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

struct LocalIndex {
    slots: Vec<LocalSlot>,
    prev: Vec<u32>,
}

impl LocalIndex {
    fn build(locals: &[u32]) -> Res<Option<Self>> {
        if locals.len() <= INDEX_THRESHOLD {
            return Ok(None);
        }
        let cap = locals
            .len()
            .checked_mul(2)
            .and_then(usize::checked_next_power_of_two)
            .ok_or(Fail::Nodes)?;
        let mut slots = vec![LocalSlot::EMPTY; cap.max(START)];
        let mut prev = Vec::with_capacity(locals.len());
        let mask = slots.len().wrapping_sub(1);
        for (idx, &id) in locals.iter().enumerate() {
            let pos = u32::try_from(idx).map_err(|_| Fail::Nodes)?;
            if pos == u32::MAX {
                return Err(Fail::Nodes.into());
            }
            let mut at = index(hash1(u64::from(id))) & mask;
            loop {
                let slot = slots.get_mut(at).ok_or(Fail::Invalid)?;
                if !slot.used || slot.id == id {
                    let old = if slot.used { slot.pos } else { u32::MAX };
                    *slot = LocalSlot {
                        id,
                        pos,
                        used: true,
                    };
                    prev.push(old);
                    break;
                }
                at = at.wrapping_add(1) & mask;
            }
        }
        Ok(Some(Self { slots, prev }))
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
    fn pop(&mut self, id: u32) {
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

#[derive(Clone, Copy)]
struct BinderView<'a> {
    locals: &'a [u32],
    min_level: u32,
    lookup: Option<&'a LocalIndex>,
}

impl BinderView<'_> {
    #[inline]
    fn position(self, id: u32) -> Res<Option<u32>> {
        if let Some(lookup) = self.lookup {
            return Ok(lookup.find(id, self.locals.len()));
        }
        match self.locals.iter().rev().position(|&l| l == id) {
            Some(at) => Ok(Some(u32::try_from(at).map_err(|_| Fail::Nodes)?)),
            None => Ok(None),
        }
    }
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
        let result = self.quote_cell(at)?;
        self.heap.vars.truncate(vars);
        self.leave();
        self.caches.set(Side::Quote, at, Val(result.0));
        Ok(result)
    }

    fn quote_cell(&mut self, at: Val) -> Res<TermId> {
        let node = match self.heap.cell(at) {
            Cell::App { count, .. } => {
                let mut term = self.quote(self.heap.head(at))?;
                self.spend(u64::from(count.saturating_sub(1)))?;
                for past in (0..index(count)).rev() {
                    let &arg = self.heap.args(at).get(past).ok_or(Fail::Invalid)?;
                    let arg = self.quote(arg)?;
                    term = self.heap.terms.app(term, arg)?;
                }
                return Ok(term);
            }
            Cell::Const { name, levels } => Node::Const { name, levels },
            Cell::Sort(level) => Node::Sort(level),
            Cell::Local { .. } => return self.local_term(at),
            Cell::Nat(id) => Node::Nat(id),
            Cell::Str(id) => Node::Str(id),
            Cell::Bytes(id) => Node::Bytes(id),
            Cell::Proj { name, idx, value } => Node::Proj {
                name,
                idx,
                value: self.quote(value)?,
            },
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
            Cell::Thunk { .. } | Cell::Void => return Err(Fail::Invalid.into()),
        };
        self.make(node)
    }

    fn quote_binders(
        &mut self,
        first_lam: bool,
        first_domain: Val,
        first_local: Val,
        mut cur: Val,
    ) -> Res<TermId> {
        let mut binders = vec![(first_lam, first_domain)];
        let mut locals = vec![first_local.0];
        let mut min_levels = vec![self.heap.level(first_local).max(1)];
        loop {
            self.tick()?;
            self.enter()?;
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
        let mut body = self.abstracted_with(
            body,
            BinderView {
                locals: &locals,
                min_level,
                lookup: lookup.as_ref(),
            },
        )?;
        while let Some((is_lam, domain)) = binders.pop() {
            if let Some(popped) = locals.pop()
                && let Some(lookup) = &mut lookup
            {
                lookup.pop(popped);
            }
            min_levels.pop();
            let ty = self.quote(domain)?;
            if !binders.is_empty() {
                self.leave();
            }
            let ty = match min_levels.last().copied() {
                Some(min_level) => self.abstracted_with(
                    ty,
                    BinderView {
                        locals: &locals,
                        min_level,
                        lookup: lookup.as_ref(),
                    },
                )?,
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
        let level = self.heap.terms.level(term);
        if level == 0 || locals.is_empty() {
            return Ok(term);
        }
        let Some(min_level) = locals.iter().map(|&id| self.heap.level(Val(id))).min() else {
            return Ok(term);
        };
        let min_level = min_level.max(1);
        if level < min_level {
            return Ok(term);
        }
        let lookup = LocalIndex::build(locals)?;
        self.quote_map.begin();
        self.abstract_at(
            term,
            BinderView {
                locals,
                min_level,
                lookup: lookup.as_ref(),
            },
            0,
        )
    }

    fn abstracted_with(&mut self, term: TermId, view: BinderView<'_>) -> Res<TermId> {
        let level = self.heap.terms.level(term);
        if level == 0 || view.locals.is_empty() || level < view.min_level {
            return Ok(term);
        }
        self.quote_map.begin();
        self.abstract_at(term, view, 0)
    }

    fn abstract_at(&mut self, term: TermId, view: BinderView<'_>, depth: u32) -> Res<TermId> {
        let info = *self.heap.terms.get(term);
        if self.heap.terms.level(term) < view.min_level {
            return Ok(term);
        }
        let next = depth.checked_add(1).ok_or(Fail::Nodes)?;
        if let Some(known) = self.quote_map.find(term, next) {
            return Ok(known);
        }
        self.tick()?;
        self.enter()?;
        let result = match info.node {
            Node::FVar { id, .. } => match view.position(id)? {
                Some(at) => self.make(Node::BVar(depth.checked_add(at).ok_or(Fail::Nodes)?))?,
                None => term,
            },
            Node::App(f, x) => {
                let f2 = self.abstract_at(f, view, depth)?;
                let x2 = self.abstract_at(x, view, depth)?;
                if f2 == f && x2 == x {
                    term
                } else {
                    self.heap.terms.app(f2, x2)?
                }
            }
            Node::Proj { name, idx, value } => {
                let next_val = self.abstract_at(value, view, depth)?;
                if next_val == value {
                    term
                } else {
                    self.make(Node::Proj {
                        name,
                        idx,
                        value: next_val,
                    })?
                }
            }
            Node::Lam(ty, body) => {
                let ty2 = self.abstract_at(ty, view, depth)?;
                let body2 = self.abstract_at(body, view, next)?;
                if ty2 == ty && body2 == body {
                    term
                } else {
                    self.make(Node::Lam(ty2, body2))?
                }
            }
            Node::Pi(ty, body) => {
                let ty2 = self.abstract_at(ty, view, depth)?;
                let body2 = self.abstract_at(body, view, next)?;
                if ty2 == ty && body2 == body {
                    term
                } else {
                    self.make(Node::Pi(ty2, body2))?
                }
            }
            Node::Let(ty, value, body) => {
                let ty2 = self.abstract_at(ty, view, depth)?;
                let val2 = self.abstract_at(value, view, depth)?;
                let body2 = self.abstract_at(body, view, next)?;
                if ty2 == ty && val2 == value && body2 == body {
                    term
                } else {
                    self.make(Node::Let(ty2, val2, body2))?
                }
            }
            _ => term,
        };
        self.leave();
        self.quote_map.note(term, next, result);
        Ok(result)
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
        let at = self.open_term(term)?;
        let value = self.whnf(at, Mode::Full)?;
        self.quote(value)
    }

    pub(super) fn type_of(&mut self, term: TermId) -> Res<TermId> {
        let ty = self.check(term, &TOP, false)?.ty;
        self.quote(ty)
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

    fn import_at(&mut self, term: TermId, persist: bool) -> Res<TermId> {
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
        let result = match self.node(term) {
            Node::App(a, b) => {
                let a = self.import_at(a, persist)?;
                let b = self.import_at(b, persist)?;
                self.heap.terms.app(a, b)?
            }
            Node::Lam(a, b) => {
                let a = self.import_at(a, persist)?;
                let b = self.import_at(b, persist)?;
                self.make(Node::Lam(a, b))?
            }
            Node::Pi(a, b) => {
                let a = self.import_at(a, persist)?;
                let b = self.import_at(b, persist)?;
                self.make(Node::Pi(a, b))?
            }
            Node::Let(a, b, c) => {
                let a = self.import_at(a, persist)?;
                let b = self.import_at(b, persist)?;
                let c = self.import_at(c, persist)?;
                self.make(Node::Let(a, b, c))?
            }
            Node::Proj { name, idx, value } => {
                let value = self.import_at(value, persist)?;
                self.make(Node::Proj { name, idx, value })?
            }
            node => self.make(node)?,
        };
        self.leave();
        if persist {
            self.import_cache.note(term, 1, result);
        } else {
            self.quote_map.note(term, 1, result);
        }
        Ok(result)
    }

    pub(super) fn declared_type(&mut self, term: TermId) -> Res<TermId> {
        let (head, args) = self.unwind(term);
        let Node::Const { name, levels } = self.node(head) else {
            return Err(Fail::Invalid.into());
        };
        let root = self.const_root(name, levels)?;
        let ty = self.constant(name).ok_or(Fail::Unknown(name))?.ty;
        let ty = self.imported(ty)?;
        self.quote_map.begin();
        let mut ty = self.instantiate_at(ty, None, root, 0)?;
        for arg in args {
            ty = self.reduce(ty)?;
            let Node::Pi(_, body) = self.node(ty) else {
                return Err(Fail::Invalid.into());
            };
            ty = self.instantiated(body, arg)?;
        }
        Ok(ty)
    }

    pub(super) fn sort_term(&mut self, term: TermId) -> Res<LevelId> {
        Ok(self.check_sort(term, &TOP, false)?.0)
    }

    pub(super) fn equal(&mut self, a: TermId, b: TermId) -> Res<bool> {
        let left = self.open_term(a)?;
        let right = self.open_term(b)?;
        self.conv(left, right)
    }

    pub(super) fn instantiated(&mut self, body: TermId, value: TermId) -> Res<TermId> {
        if !self.heap.terms.get(value).closed() {
            return Err(Fail::Loose.into());
        }
        self.quote_map.begin();
        self.instantiate_at(body, Some(value), 0, 0)
    }

    fn instantiate_at(
        &mut self,
        term: TermId,
        value: Option<TermId>,
        root: u32,
        depth: u32,
    ) -> Res<TermId> {
        let info = *self.heap.terms.get(term);
        if (value.is_none() || self.heap.terms.range(term, &info) <= depth)
            && (root == 0 || info.params() == 0)
        {
            return Ok(term);
        }
        let next = depth.checked_add(1).ok_or(Fail::Nodes)?;
        if let Some(known) = self.quote_map.find(term, next) {
            return Ok(known);
        }
        self.tick()?;
        self.enter()?;
        let result = self.instantiate_node(term, info.node, value, root, depth, next)?;
        self.leave();
        self.quote_map.note(term, next, result);
        Ok(result)
    }

    fn instantiate_node(
        &mut self,
        term: TermId,
        node: Node,
        value: Option<TermId>,
        root: u32,
        depth: u32,
        next: u32,
    ) -> Res<TermId> {
        let keep = !term.is_base();
        match node {
            Node::BVar(idx) if idx < depth => self.reuse_or_make(term, node, keep),
            Node::BVar(idx) if idx == depth => value.ok_or_else(|| Fail::Invalid.into()),
            Node::BVar(idx) => self.make(Node::BVar(idx.checked_sub(1).ok_or(Fail::Invalid)?)),
            Node::App(f, x) => {
                let f2 = self.instantiate_at(f, value, root, depth)?;
                let x2 = self.instantiate_at(x, value, root, depth)?;
                if keep && f2 == f && x2 == x {
                    Ok(term)
                } else {
                    self.heap.terms.app(f2, x2)
                }
            }
            Node::Proj {
                name,
                idx,
                value: inner,
            } => {
                let inner2 = self.instantiate_at(inner, value, root, depth)?;
                self.reuse_or_make(
                    term,
                    Node::Proj {
                        name,
                        idx,
                        value: inner2,
                    },
                    keep && inner2 == inner,
                )
            }
            Node::Lam(ty, body) => {
                let ty2 = self.instantiate_at(ty, value, root, depth)?;
                let body2 = self.instantiate_at(body, value, root, next)?;
                self.reuse_or_make(
                    term,
                    Node::Lam(ty2, body2),
                    keep && ty2 == ty && body2 == body,
                )
            }
            Node::Pi(ty, body) => {
                let ty2 = self.instantiate_at(ty, value, root, depth)?;
                let body2 = self.instantiate_at(body, value, root, next)?;
                self.reuse_or_make(
                    term,
                    Node::Pi(ty2, body2),
                    keep && ty2 == ty && body2 == body,
                )
            }
            Node::Let(ty, bound, body) => {
                let ty2 = self.instantiate_at(ty, value, root, depth)?;
                let bound2 = self.instantiate_at(bound, value, root, depth)?;
                let body2 = self.instantiate_at(body, value, root, next)?;
                self.reuse_or_make(
                    term,
                    Node::Let(ty2, bound2, body2),
                    keep && ty2 == ty && bound2 == bound && body2 == body,
                )
            }
            Node::Sort(level) => {
                let level2 = self.level_at(level, root)?;
                self.reuse_or_make(term, Node::Sort(level2), keep && level2 == level)
            }
            Node::Const { name, levels } => {
                let levels2 = self.list_at(levels, root)?;
                self.reuse_or_make(
                    term,
                    Node::Const {
                        name,
                        levels: levels2,
                    },
                    keep && levels2 == levels,
                )
            }
            node => self.reuse_or_make(term, node, keep),
        }
    }

    fn reuse_or_make(&mut self, term: TermId, node: Node, unchanged: bool) -> Res<TermId> {
        if unchanged { Ok(term) } else { self.make(node) }
    }

    pub(super) fn var(&mut self, ty: TermId) -> Res<TermId> {
        let written = ty;
        let ty = self.open_term(ty)?;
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
            let next_min = min_levels.last().copied().unwrap_or(level).min(level);
            ids.push(id);
            min_levels.push(next_min);
        }
        let mut lookup = LocalIndex::build(&ids)?;
        let mut body = match min_levels.last().copied() {
            Some(min_level) => self.abstracted_with(
                body,
                BinderView {
                    locals: &ids,
                    min_level,
                    lookup: lookup.as_ref(),
                },
            )?,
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
                Some(min_level) => self.abstracted_with(
                    ty,
                    BinderView {
                        locals: &ids,
                        min_level,
                        lookup: lookup.as_ref(),
                    },
                )?,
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
mod tests {
    use alloc::collections::BTreeMap;
    use alloc::vec::Vec;

    use super::{BinderView, LocalIndex, QuoteMap};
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
                    let view = BinderView {
                        locals: &locals,
                        min_level: 1,
                        lookup: lookup.as_ref(),
                    };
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
