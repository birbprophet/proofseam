use super::super::fail::{Code, Fail};
use super::super::table::{Val, hash_tagged_pair, hash_triple, index, same_words};
use super::super::tally::{Event, hit};
use super::super::term::{Term, TermId};
#[cfg(test)]
use super::heap_reserve_probe;
use super::{
    ANCHOR_CONTEXT_CAP, CTX_MOST_KEPT, Cell, Context, FLAT_APP_LIMIT, Frame, Heap, ID_LIMIT,
    KIND_APP_STEP, KIND_BYTES, KIND_CONST, KIND_ERASED, KIND_LOCAL, KIND_NAT, KIND_PI_OF,
    KIND_SORT, KIND_STR, LANE, LinkPlan, Reach, SLOTTED, Scope, UNKNOWN, UNOPENED, grow_vec,
    hash_app_n, make_slot, push_one, push_slot_and_one, push_slot_and_slice, reserve_vars,
    vars_push_need,
};

impl Heap<'_> {
    #[inline(never)]
    pub(super) fn new_app2(
        &mut self,
        at: usize,
        hash: u32,
        head: Val,
        a0: Val,
        a1: Val,
    ) -> Result<Val, Code> {
        hit(Event::AppNew);
        let level = self.level(head).max(self.level(a0)).max(self.level(a1));
        let start = u32::try_from(self.args.len()).map_err(|_| Fail::Nodes)?;
        if self.args.len().saturating_add(2) > self.max_nodes() {
            return Err(Fail::Nodes.into());
        }
        let id = self.can_push_slot(level)?;
        push_slot_and_slice(
            &mut self.slots,
            &mut self.args,
            make_slot(id, Cell::App { start, count: 2 }, level, head),
            &[a0, a1],
            #[cfg(test)]
            heap_reserve_probe::Target::Args,
        )?;
        self.known.put(at, hash, id);
        Ok(Val(id))
    }

    pub(super) fn intern_app_n(&mut self, head: Val, args: &[Val]) -> Result<Val, Code> {
        if args.len() > FLAT_APP_LIMIT {
            let split = args.len().saturating_sub(FLAT_APP_LIMIT);
            let (front, tail) = args.split_at(split);
            let base = self.intern_app_flat(head, tail)?;
            return self.apply_steps(base, front);
        }
        self.intern_app_flat(head, args)
    }

    pub(super) fn intern_app_flat(&mut self, head: Val, args: &[Val]) -> Result<Val, Code> {
        hit(Event::AppProbe);
        let hash = hash_app_n(head, args);
        let (slots, pool) = (&self.slots, &self.args);
        let count = u32::try_from(args.len()).map_err(|_| Fail::Nodes)?;
        let found = self.known.seek(hash, |id| {
            let Some(slot) = slots.get(index(id)) else {
                return false;
            };
            let Cell::App { start, count: own } = slot.cell else {
                return false;
            };
            let s = index(start);
            slot.head == head
                && own == count
                && pool
                    .get(s..s.wrapping_add(args.len()))
                    .is_some_and(|own| same_words(own, args))
        });
        match found {
            Ok(id) => Ok(Val(id)),
            Err(at) => self.new_app_n(at, hash, count, head, args),
        }
    }

    #[inline]
    pub(super) fn intern_app_step(&mut self, prev: Val, arg: Val) -> Result<Val, Code> {
        hit(Event::AppProbe);
        let hash = hash_tagged_pair(KIND_APP_STEP, prev.0, arg.0);
        let slots = &self.slots;
        let found = self.known.seek(hash, |id| {
            slots.get(index(id)).is_some_and(|s| {
                matches!(s.cell, Cell::AppStep { prev: p, arg: a, .. } if p == prev && a == arg)
            })
        });
        match found {
            Ok(id) => Ok(Val(id)),
            Err(at) => self.new_app_step(at, hash, prev, arg),
        }
    }

    #[inline(never)]
    pub(super) fn new_app_step(
        &mut self,
        at: usize,
        hash: u32,
        prev: Val,
        arg: Val,
    ) -> Result<Val, Code> {
        hit(Event::AppNew);
        let prev_slot = self.slot(prev);
        let (prev_count, head, prev_level) = match prev_slot.cell {
            Cell::App { count, .. } | Cell::AppStep { count, .. } => {
                (count, prev_slot.head, prev_slot.level)
            }
            _ => return Err(Fail::Invalid.into()),
        };
        let count = prev_count.checked_add(1).ok_or(Fail::Nodes)?;
        let level = prev_level.max(self.level(arg));
        let id = self.can_push_slot(level)?;
        let jump = self.leap(prev);
        push_slot_and_one(
            &mut self.slots,
            &mut self.skips,
            make_slot(id, Cell::AppStep { prev, arg, count }, level, head),
            (id, jump.0),
            #[cfg(test)]
            heap_reserve_probe::Target::Skips,
        )?;
        self.known.put(at, hash, id);
        Ok(Val(id))
    }

    #[inline(never)]
    pub(super) fn new_app_n(
        &mut self,
        at: usize,
        hash: u32,
        count: u32,
        head: Val,
        args: &[Val],
    ) -> Result<Val, Code> {
        hit(Event::AppNew);
        let mut level = self.level(head);
        for &arg in args {
            level = level.max(self.level(arg));
        }
        let start = u32::try_from(self.args.len()).map_err(|_| Fail::Nodes)?;
        if self.args.len().saturating_add(args.len()) > self.max_nodes() {
            return Err(Fail::Nodes.into());
        }
        let id = self.can_push_slot(level)?;
        push_slot_and_slice(
            &mut self.slots,
            &mut self.args,
            make_slot(id, Cell::App { start, count }, level, head),
            args,
            #[cfg(test)]
            heap_reserve_probe::Target::Args,
        )?;
        self.known.put(at, hash, id);
        Ok(Val(id))
    }

    pub fn make(&mut self, cell: Cell) -> Result<Val, Code> {
        let (kind, a, b, level) = match cell {
            Cell::Local { level, ty } => {
                self.held(ty)?;
                return self.local_at(level, ty, self.level(ty));
            }
            Cell::Proj { name, idx, value } => {
                let level = self.level(value);
                let hash = hash_triple(name.0, idx, value.0);
                let slots = &self.slots;
                let at = match self.known.seek(hash, |id| {
                    slots.get(index(id)).is_some_and(|s| s.cell == cell)
                }) {
                    Ok(id) => return Ok(Val(id)),
                    Err(at) => at,
                };
                let id = self.push_slot(cell, level, Val::NONE)?;
                self.known.put(at, hash, id);
                return Ok(Val(id));
            }
            Cell::Const { name, levels } => {
                if !self.terms.has_levels(levels) {
                    return Err(Fail::Invalid.into());
                }
                (KIND_CONST, name.0, levels, Reach::EMPTY)
            }
            Cell::Sort(level) => (KIND_SORT, level.0, 0, Reach::EMPTY),
            Cell::Nat(id) => {
                if self.terms.nat_value(id).is_none() {
                    return Err(Fail::Invalid.into());
                }
                (KIND_NAT, id, 0, Reach::EMPTY)
            }
            Cell::Str(id) => {
                if self.terms.text(id).is_none() {
                    return Err(Fail::Invalid.into());
                }
                (KIND_STR, id, 0, Reach::EMPTY)
            }
            Cell::Bytes(id) => {
                if self.terms.text(id).is_none() {
                    return Err(Fail::Invalid.into());
                }
                (KIND_BYTES, id, 0, Reach::EMPTY)
            }
            Cell::PiOf(value) => (KIND_PI_OF, value.0, 0, self.level(value)),
            Cell::Erased => (KIND_ERASED, 0, 0, Reach::EMPTY),
            Cell::Void
            | Cell::App { .. }
            | Cell::AppStep { .. }
            | Cell::Lam { .. }
            | Cell::Pi { .. }
            | Cell::Thunk { .. } => {
                return Err(Fail::Invalid.into());
            }
        };
        let hash = hash_tagged_pair(kind, a, b);
        if let Some(id) = self.cell_l1.get(hash, kind, a, b) {
            return Ok(Val(id));
        }
        let slots = &self.slots;
        let at = match self.known.seek(hash, |id| {
            slots.get(index(id)).is_some_and(|s| s.cell == cell)
        }) {
            Ok(id) => {
                self.cell_l1.set(hash, kind, a, b, id);
                return Ok(Val(id));
            }
            Err(at) => at,
        };
        let id = self.push_slot(cell, level, Val::NONE)?;
        self.known.put(at, hash, id);
        self.cell_l1.set(hash, kind, a, b, id);
        Ok(Val(id))
    }

    #[inline]
    pub fn erased(&mut self) -> Result<Val, Code> {
        self.make(Cell::Erased)
    }

    #[must_use]
    pub fn has_erased(&self) -> bool {
        let hash = hash_tagged_pair(KIND_ERASED, 0, 0);
        self.cell_l1.get(hash, KIND_ERASED, 0, 0).is_some()
            || self
                .known
                .seek(hash, |id| {
                    self.slots
                        .get(index(id))
                        .is_some_and(|s| s.cell == Cell::Erased)
                })
                .is_ok()
    }

    #[cfg(test)]
    pub fn local(&mut self, level: u32, ty: Val) -> Result<Val, Code> {
        self.held(ty)?;
        let own = if ty == Val::NONE {
            Reach::EMPTY
        } else {
            self.level(ty)
        };
        self.local_at(self.position(level), ty, own)
    }

    #[cfg(test)]
    pub(in crate::nbe) const fn position(&self, level: u32) -> u32 {
        if level >= Reach::APART || self.slotted() && level < Reach::SLOTS {
            level
        } else {
            Reach::APART.wrapping_add(level)
        }
    }

    pub const fn scatter(&mut self, on: bool) {
        self.epoch = if on {
            self.epoch | SLOTTED
        } else {
            self.epoch & !SLOTTED
        };
    }

    #[inline]
    pub(super) const fn slotted(&self) -> bool {
        self.epoch & SLOTTED != 0
    }

    #[inline]
    pub(super) const fn vacant(&self, used: Reach, ty: Val) -> u32 {
        if self.slotted() {
            used.vacant(ty)
        } else {
            used.max(Reach::UNIQUE).vacant(ty)
        }
    }

    #[inline]
    pub fn fresh(&mut self, used: Reach, ty: Val) -> Result<Val, Code> {
        let own = self.level(ty);
        if !own.within(used) {
            return Err(Fail::Invalid.into());
        }
        self.local_at(self.vacant(used, ty), ty, own)
    }

    #[must_use]
    #[inline]
    pub fn bound_level(&self, local: Val) -> Reach {
        if local == Val::NONE {
            Reach::EMPTY
        } else {
            self.level(local)
        }
    }

    #[must_use]
    pub fn sought(&self, vars: &[TermId]) -> Option<Reach> {
        let levels = vars.iter().map(|&var| self.terms.level(var));
        levels.reduce(Reach::either)
    }

    #[must_use]
    pub fn mark(&self, local: Val) -> Reach {
        match self.cell(local) {
            Cell::Local { level, .. } => Reach::at(level).unwrap_or(Reach::EMPTY),
            _ => Reach::EMPTY,
        }
    }

    pub(super) fn local_at(&mut self, level: u32, ty: Val, own: Reach) -> Result<Val, Code> {
        let cell = Cell::Local { level, ty };
        let next = own.max(Reach::at(level).ok_or(Fail::Nodes)?);
        if !self.share_locals() {
            let id = self.push_slot(cell, next, Val::NONE)?;
            return Ok(Val(id));
        }
        let hash = hash_tagged_pair(KIND_LOCAL, level, ty.0);
        if let Some(id) = self.cell_l1.get(hash, KIND_LOCAL, level, ty.0) {
            return Ok(Val(id));
        }
        let slots = &self.slots;
        let at = match self.known.seek(hash, |id| {
            slots.get(index(id)).is_some_and(|s| s.cell == cell)
        }) {
            Ok(id) => {
                self.cell_l1.set(hash, KIND_LOCAL, level, ty.0, id);
                return Ok(Val(id));
            }
            Err(at) => at,
        };
        let id = self.push_slot(cell, next, Val::NONE)?;
        self.known.put(at, hash, id);
        self.cell_l1.set(hash, KIND_LOCAL, level, ty.0, id);
        Ok(Val(id))
    }

    #[inline]
    pub(super) fn held(&self, value: Val) -> Result<(), Code> {
        if index(value.0) < self.slots.len() {
            Ok(())
        } else {
            Err(Fail::Invalid.into())
        }
    }

    #[inline]
    pub(super) fn usable(&self, term: TermId, scope: &Scope) -> Result<Term, Code> {
        self.live(scope)?;
        let info = self.terms.known(term).ok_or(Fail::Invalid)?;
        Ok(*info)
    }

    #[must_use]
    #[inline]
    pub const fn vars_len(&self) -> usize {
        self.vars.len().wrapping_sub(LANE)
    }

    #[inline]
    pub fn truncate_vars(&mut self, len: usize) {
        let len = len.wrapping_add(LANE);
        self.vars.truncate(len);
        if let Some((start, count, _)) = self.cached_chain
            && start.saturating_add(index(count)) > len
        {
            self.cached_chain = None;
        }
    }

    #[inline]
    pub(in crate::nbe) const fn current(&self, scope: &Scope) -> bool {
        scope.epoch == self.epoch || scope.epoch == UNOPENED && scope.root == 0 && scope.count == 0
    }

    #[inline]
    pub(in crate::nbe) const fn context_of(&self, scope: &Scope) -> Option<u32> {
        if scope.env != 0 || scope.context == UNKNOWN || !self.current(scope) {
            return None;
        }
        Some(scope.context)
    }

    #[inline]
    pub(super) fn live(&self, scope: &Scope) -> Result<(), Code> {
        let rooted = index(scope.root) < self.roots.len();
        let linked = index(scope.context.wrapping_add(1)) <= self.contexts.len();
        if self.current(scope) && rooted && linked {
            Ok(())
        } else {
            Err(Fail::Invalid.into())
        }
    }

    #[inline]
    pub(super) fn next_count(&self, scope: &Scope, value: Val) -> Result<u32, Code> {
        self.live(scope)?;
        self.held(value)?;
        let within = scope.top <= self.vars.len() && index(scope.count) <= scope.top;
        if scope.count != 0 && !within {
            return Err(Fail::Invalid.into());
        }
        scope.count.checked_add(1).ok_or_else(|| Fail::Nodes.into())
    }

    #[inline]
    pub(super) fn push_reserved(&mut self, scope: &mut Scope, count: u32, value: Val) {
        if scope.top != self.vars.len() && scope.count != 0 {
            let start = scope.top.wrapping_sub(index(scope.count));
            self.vars.extend_from_within(start..scope.top);
        }
        self.vars.push(value);
        scope.top = self.vars.len();
        scope.count = count;
        scope.context = UNKNOWN;
        scope.epoch = self.epoch;
    }

    #[inline]
    pub(super) fn push(&mut self, scope: &mut Scope, count: u32, value: Val) -> Result<(), Code> {
        if scope.top != self.vars.len() && scope.count != 0 {
            let need = index(scope.count).checked_add(1).ok_or(Fail::Nodes)?;
            reserve_vars(&mut self.vars, need)?;
            let start = scope.top.wrapping_sub(index(scope.count));
            self.vars.extend_from_within(start..scope.top);
            self.vars.push(value);
        } else {
            push_one(
                &mut self.vars,
                value,
                #[cfg(test)]
                heap_reserve_probe::Target::Vars,
            )?;
        }
        scope.top = self.vars.len();
        scope.count = count;
        scope.context = UNKNOWN;
        scope.epoch = self.epoch;
        Ok(())
    }

    #[inline]
    pub fn bind(&mut self, scope: &Scope, value: Val) -> Result<Scope, Code> {
        let mut inner = *scope;
        self.extend(&mut inner, value)?;
        Ok(inner)
    }

    #[inline(never)]
    pub fn extend(&mut self, scope: &mut Scope, value: Val) -> Result<(), Code> {
        let count = self.next_count(scope, value)?;
        self.push(scope, count, value)
    }

    #[inline]
    pub fn frame(&self, closure: Val) -> Result<Frame, Code> {
        self.opened(closure).map(Frame)
    }

    pub fn root_frame(&self, root: u32) -> Result<Frame, Code> {
        let scope = self.scope(root)?;
        let top = self.vars.len();
        Ok(Frame(Scope { top, ..scope }))
    }

    #[inline]
    pub fn grow(&mut self, frame: &mut Frame, value: Val) -> Result<(), Code> {
        let scope = &mut frame.0;
        if scope.epoch != self.epoch || scope.top != self.vars.len() {
            return self.extend(scope, value);
        }
        self.held(value)?;
        let count = scope.count.checked_add(1).ok_or(Fail::Nodes)?;
        push_one(
            &mut self.vars,
            value,
            #[cfg(test)]
            heap_reserve_probe::Target::Vars,
        )?;
        scope.count = count;
        scope.context = UNKNOWN;
        scope.top = self.vars.len();
        Ok(())
    }

    #[inline]
    pub(in crate::nbe) fn grow_all(
        &mut self,
        frame: &mut Frame,
        values: &[Val],
    ) -> Result<(), Code> {
        let scope = &mut frame.0;
        let added = u32::try_from(values.len()).map_err(|_| Fail::Nodes)?;
        let count = scope.count.checked_add(added).ok_or(Fail::Nodes)?;
        let held = values.iter().all(|value| index(value.0) < self.slots.len());
        if !held || scope.epoch != self.epoch || scope.top != self.vars.len() {
            return Err(Fail::Invalid.into());
        }
        if values.is_empty() {
            return Ok(());
        }
        reserve_vars(&mut self.vars, values.len())?;
        self.vars.extend(values.iter().rev());
        scope.count = count;
        scope.context = UNKNOWN;
        scope.top = self.vars.len();
        Ok(())
    }

    pub fn bind_pair(
        &mut self,
        scope: &mut Scope,
        other: &mut Scope,
        value: Val,
    ) -> Result<(), Code> {
        self.live(other)?;
        if scope.count != other.count || scope.count != 0 && scope.top != other.top {
            return Err(Fail::Invalid.into());
        }
        self.extend(scope, value)?;
        (other.top, other.count) = (scope.top, scope.count);
        other.context = UNKNOWN;
        Ok(())
    }

    pub fn deepen(&mut self, scope: &Scope, value: Val) -> Result<Scope, Code> {
        let count = self.next_count(scope, value)?;
        let need = vars_push_need(scope, self.vars.len())?;
        reserve_vars(&mut self.vars, need)?;
        let context = if scope.context == UNKNOWN {
            UNKNOWN
        } else {
            self.link(scope.context, value)?
        };
        let mut inner = *scope;
        self.push_reserved(&mut inner, count, value);
        Ok(Scope { context, ..inner })
    }

    pub fn deepen_pair(
        &mut self,
        scope: &Scope,
        frame: &mut Scope,
        value: Val,
    ) -> Result<Scope, Code> {
        self.live(frame)?;
        let frame_count = frame.count.checked_add(1).ok_or(Fail::Nodes)?;
        let count = self.next_count(scope, value)?;
        let need = vars_push_need(scope, self.vars.len())?;
        let (context, frame_context) = if frame.context == scope.context {
            reserve_vars(&mut self.vars, need)?;
            let context = if scope.context == UNKNOWN {
                UNKNOWN
            } else {
                self.link(scope.context, value)?
            };
            (context, context)
        } else if scope.context == UNKNOWN {
            reserve_vars(&mut self.vars, need)?;
            let frame_context = self.link(frame.context, value)?;
            (UNKNOWN, frame_context)
        } else if frame.context == UNKNOWN {
            reserve_vars(&mut self.vars, need)?;
            let context = self.link(scope.context, value)?;
            (context, UNKNOWN)
        } else {
            let first = self.prepare_link(scope.context, value)?;
            let second = self.prepare_link(frame.context, value)?;
            let first_is_new = matches!(first, LinkPlan::New { .. });
            let second_is_new = matches!(second, LinkPlan::New { .. });
            let new_slots = usize::from(first_is_new).saturating_add(usize::from(second_is_new));
            let promote = self
                .anchor_ancestors_pair(self.plan_anchor_root(first), self.plan_anchor_root(second));
            if self
                .mandatory_contexts()
                .saturating_add(promote)
                .saturating_add(new_slots)
                > self.max_nodes()
            {
                return Err(Fail::Nodes.into());
            }
            let (base_id, rehashed) = if new_slots > 0 {
                let total = self
                    .contexts
                    .len()
                    .checked_add(new_slots)
                    .ok_or(Fail::Nodes)?;
                if total > index(ID_LIMIT) {
                    return Err(Fail::Nodes.into());
                }
                let base_id = u32::try_from(self.contexts.len()).map_err(|_| Fail::Nodes)?;
                if new_slots > self.contexts.capacity().wrapping_sub(self.contexts.len()) {
                    #[cfg(test)]
                    if heap_reserve_probe::take(heap_reserve_probe::Target::Contexts) {
                        return Err(Fail::Nodes.into());
                    }
                    grow_vec(&mut self.contexts, new_slots)?;
                }
                #[cfg(test)]
                if heap_reserve_probe::take(heap_reserve_probe::Target::KnownContexts) {
                    return Err(Fail::Nodes.into());
                }
                let Some(rehashed) = self.known_contexts.try_reserve_for(new_slots) else {
                    return Err(Fail::Nodes.into());
                };
                (base_id, rehashed)
            } else {
                (0, false)
            };
            reserve_vars(&mut self.vars, need)?;
            let context = self.commit_link_plan(first, !rehashed, base_id)?;
            let second_id = base_id.wrapping_add(u32::from(first_is_new));
            let frame_context =
                self.commit_link_plan(second, !rehashed && !first_is_new, second_id)?;
            (context, frame_context)
        };
        let mut inner = *scope;
        self.push_reserved(&mut inner, count, value);
        frame.top = inner.top;
        frame.count = frame_count;
        frame.context = frame_context;
        Ok(Scope { context, ..inner })
    }

    #[inline]
    pub(super) fn mandatory_contexts(&self) -> usize {
        self.contexts
            .len()
            .saturating_sub(index(self.anchor_contexts))
    }

    #[inline]
    pub(super) fn anchor_cap(&self) -> usize {
        self.max_nodes()
            .clamp(CTX_MOST_KEPT, ANCHOR_CONTEXT_CAP)
            .min(index(ID_LIMIT).saturating_sub(self.max_nodes()))
    }

    #[cfg(test)]
    #[must_use]
    pub(in crate::nbe) fn anchor_cap_for_test(max_nodes: u32) -> usize {
        let clamped = index(max_nodes.min(ID_LIMIT));
        clamped
            .clamp(CTX_MOST_KEPT, ANCHOR_CONTEXT_CAP)
            .min(index(ID_LIMIT).saturating_sub(clamped))
    }

    #[cfg(test)]
    pub(in crate::nbe) const fn set_max_nodes_for_test(&mut self, max_nodes: u32) {
        self.max_nodes_and_share = Self::pack_config(max_nodes, self.share_locals());
    }

    #[cfg(test)]
    #[must_use]
    pub(in crate::nbe) const fn contexts_len(&self) -> usize {
        self.contexts.len()
    }

    #[cfg(test)]
    #[must_use]
    pub(in crate::nbe) const fn known_contexts_stats(&self) -> (usize, usize, u32) {
        (
            self.known_contexts.size(),
            self.known_contexts.len(),
            self.known_contexts.stamp,
        )
    }

    #[cfg(test)]
    pub(in crate::nbe) fn known_contexts_seek(
        &self,
        parent: u32,
        value: Val,
    ) -> Result<u32, usize> {
        self.known_contexts.seek(parent, value.0)
    }

    #[cfg(test)]
    #[must_use]
    pub(in crate::nbe) const fn anchor_contexts(&self) -> u32 {
        self.anchor_contexts
    }

    #[cfg(test)]
    #[must_use]
    pub(in crate::nbe) fn anchor_context_cap(&self) -> usize {
        self.anchor_cap()
    }

    pub(super) fn anchor_ancestors(&self, mut at: u32) -> usize {
        let mut count = 0_usize;
        while at != 0 {
            let Some(ctx) = self.contexts.get(index(at)) else {
                break;
            };
            if !ctx.is_anchor() {
                break;
            }
            count = count.saturating_add(1);
            at = ctx.parent;
        }
        count
    }

    pub(super) fn anchor_ancestors_pair(&self, mut a: u32, mut b: u32) -> usize {
        let mut count = 0_usize;
        while a != 0 || b != 0 {
            let ca = if a != 0 {
                self.contexts.get(index(a)).filter(|ctx| ctx.is_anchor())
            } else {
                None
            };
            let cb = if b != 0 {
                self.contexts.get(index(b)).filter(|ctx| ctx.is_anchor())
            } else {
                None
            };
            match (ca, cb) {
                (None, None) => break,
                (Some(xa), None) => {
                    count = count.saturating_add(1);
                    a = xa.parent;
                    b = 0;
                }
                (None, Some(xb)) => {
                    count = count.saturating_add(1);
                    a = 0;
                    b = xb.parent;
                }
                (Some(xa), Some(xb)) => {
                    count = count.saturating_add(1);
                    if a == b {
                        a = xa.parent;
                        b = 0;
                    } else if xa.depth >= xb.depth {
                        a = xa.parent;
                    } else {
                        b = xb.parent;
                    }
                }
            }
        }
        count
    }

    pub(super) fn plan_anchor_root(&self, plan: LinkPlan) -> u32 {
        match plan {
            LinkPlan::Existing(id) => {
                if self
                    .contexts
                    .get(index(id))
                    .is_some_and(|ctx| ctx.is_anchor())
                {
                    id
                } else {
                    0
                }
            }
            LinkPlan::New { ctx, .. } => ctx.parent,
        }
    }

    pub(super) fn prepare_link(&self, parent: u32, value: Val) -> Result<LinkPlan, Code> {
        match self.known_contexts.seek(parent, value.0) {
            Ok(id) => Ok(LinkPlan::Existing(id)),
            Err(at) => {
                let id = self.contexts.len();
                if id >= index(ID_LIMIT) {
                    return Err(Fail::Nodes.into());
                }
                let _ = u32::try_from(id).map_err(|_| Fail::Nodes)?;
                let parent_ctx = self
                    .contexts
                    .get(index(parent))
                    .copied()
                    .ok_or(Fail::Invalid)?;
                let depth = parent_ctx.depth.checked_add(1).ok_or(Fail::Nodes)?;
                let jump = self.context_jump(parent, parent_ctx)?;
                let own = self.bound_level(value);
                let level = parent_ctx.level().max(own).word();
                Ok(LinkPlan::New {
                    at,
                    ctx: Context {
                        parent,
                        jump,
                        depth,
                        value,
                        level,
                    },
                })
            }
        }
    }

    pub(super) fn commit_link_plan(
        &mut self,
        plan: LinkPlan,
        fresh_at: bool,
        id: u32,
    ) -> Result<u32, Code> {
        match plan {
            LinkPlan::Existing(existing) => {
                if self
                    .contexts
                    .get(index(existing))
                    .is_some_and(|ctx| ctx.is_anchor())
                {
                    self.mark_mandatory(existing);
                }
                Ok(existing)
            }
            LinkPlan::New { at, ctx } => {
                let at = if fresh_at {
                    at
                } else {
                    match self.known_contexts.seek(ctx.parent, ctx.value.0) {
                        Ok(existing) => return Ok(existing),
                        Err(slot) => slot,
                    }
                };
                if !self.known_contexts.try_put(at, ctx.parent, ctx.value.0, id) {
                    return Err(Fail::Nodes.into());
                }
                self.mark_mandatory(ctx.parent);
                self.contexts.push(ctx);
                Ok(id)
            }
        }
    }

    pub(super) fn mark_mandatory(&mut self, mut at: u32) {
        while at != 0 {
            let Some(ctx) = self.contexts.get_mut(index(at)) else {
                break;
            };
            if !ctx.is_anchor() {
                break;
            }
            ctx.clear_anchor();
            self.anchor_contexts = self.anchor_contexts.saturating_sub(1);
            at = ctx.parent;
        }
    }

    pub(super) fn promote_anchor(&mut self, at: u32) -> Result<(), Code> {
        if !self
            .contexts
            .get(index(at))
            .is_some_and(|ctx| ctx.is_anchor())
        {
            return Ok(());
        }
        let needed = self.anchor_ancestors(at);
        if self.mandatory_contexts().saturating_add(needed) > self.max_nodes() {
            return Err(Fail::Nodes.into());
        }
        self.mark_mandatory(at);
        Ok(())
    }

    pub(super) fn context_jump(&self, parent: u32, parent_ctx: Context) -> Result<u32, Code> {
        if parent == 0 {
            return Ok(0);
        }
        let j1 = self
            .contexts
            .get(index(parent_ctx.jump))
            .copied()
            .ok_or(Fail::Invalid)?;
        let j2 = self
            .contexts
            .get(index(j1.jump))
            .copied()
            .ok_or(Fail::Invalid)?;
        if parent_ctx.depth.wrapping_sub(j1.depth) == j1.depth.wrapping_sub(j2.depth) {
            Ok(j1.jump)
        } else {
            Ok(parent)
        }
    }

    pub(super) fn link(&mut self, parent: u32, value: Val) -> Result<u32, Code> {
        match self.known_contexts.seek(parent, value.0) {
            Ok(id) => {
                self.promote_anchor(id)?;
                Ok(id)
            }
            Err(at) => {
                let parent_needed = self.anchor_ancestors(parent);
                if self.mandatory_contexts().saturating_add(parent_needed) >= self.max_nodes()
                    || self.contexts.len() >= index(ID_LIMIT)
                {
                    return Err(Fail::Nodes.into());
                }
                let id = u32::try_from(self.contexts.len()).map_err(|_| Fail::Nodes)?;
                let parent_ctx = self
                    .contexts
                    .get(index(parent))
                    .copied()
                    .ok_or(Fail::Invalid)?;
                let depth = parent_ctx.depth.checked_add(1).ok_or(Fail::Nodes)?;
                let jump = self.context_jump(parent, parent_ctx)?;
                let own = self.bound_level(value);
                let level = parent_ctx.level().max(own).word();
                let next_ctx = Context {
                    parent,
                    jump,
                    depth,
                    value,
                    level,
                };
                if self.contexts.len() == self.contexts.capacity() {
                    #[cfg(test)]
                    if heap_reserve_probe::take(heap_reserve_probe::Target::Contexts) {
                        return Err(Fail::Nodes.into());
                    }
                    grow_vec(&mut self.contexts, 1)?;
                }
                #[cfg(test)]
                if heap_reserve_probe::take(heap_reserve_probe::Target::KnownContexts) {
                    return Err(Fail::Nodes.into());
                }
                if !self.known_contexts.try_put(at, parent, value.0, id) {
                    return Err(Fail::Nodes.into());
                }
                self.mark_mandatory(parent);
                self.contexts.push(next_ctx);
                Ok(id)
            }
        }
    }
}
