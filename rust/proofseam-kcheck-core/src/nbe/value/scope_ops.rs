use super::super::fail::{Code, Fail};
use super::super::recall::{Key, WIDE};
use super::super::table::{PairMap, Val, hash_tagged_pair, hash1, hash2, index, pair, same_words};
use super::super::term::{Term, TermId};
#[cfg(test)]
use super::heap_reserve_probe;
use super::spread::nearest;
use super::{
    ANCHOR_BIT, CTX_MOST_KEPT, Cell, Context, FAR, Heap, ID_LIMIT, LANE, NEAR, Reach, Scope, Shape,
    UNKNOWN, is_deep, lane_at, make_slot, push_slot_and_one, push_slot_and_slice, reserve_buffer,
    step,
};

impl Heap<'_> {
    pub(super) fn link_anchor(&mut self, parent: u32, value: Val) -> Result<Option<u32>, Code> {
        self.link_anchor_inner(parent, value, |map, at, parent, value, id| {
            map.try_put(at, parent, value, id)
        })
    }

    #[cfg(test)]
    pub(in crate::nbe) fn link_anchor_with(
        &mut self,
        parent: u32,
        value: Val,
        try_alloc: impl FnOnce(usize) -> bool,
    ) -> Result<Option<u32>, Code> {
        self.link_anchor_inner(parent, value, |map, at, parent, value, id| {
            map.try_put_with(at, parent, value, id, try_alloc)
        })
    }

    pub(super) fn link_anchor_inner(
        &mut self,
        parent: u32,
        value: Val,
        put: impl FnOnce(&mut PairMap<CTX_MOST_KEPT>, usize, u32, u32, u32) -> bool,
    ) -> Result<Option<u32>, Code> {
        match self.known_contexts.seek(parent, value.0) {
            Ok(id) => Ok(Some(id)),
            Err(at) => {
                let anchor_cap = self.anchor_cap();
                if index(self.anchor_contexts) >= anchor_cap
                    || self.contexts.len() >= index(ID_LIMIT)
                {
                    return Ok(None);
                }
                let Ok(id) = u32::try_from(self.contexts.len()) else {
                    return Ok(None);
                };
                let parent_ctx = self
                    .contexts
                    .get(index(parent))
                    .copied()
                    .ok_or(Fail::Invalid)?;
                let Some(depth) = parent_ctx.depth.checked_add(1) else {
                    return Ok(None);
                };
                let jump = self.context_jump(parent, parent_ctx)?;
                let own = self.bound_level(value);
                if own.word() >= ID_LIMIT {
                    return Ok(None);
                }
                let level = parent_ctx.level().max(own).word();
                if self.contexts.len() == self.contexts.capacity() {
                    let remaining = anchor_cap.saturating_sub(index(self.anchor_contexts));
                    let id_room = index(ID_LIMIT).saturating_sub(self.contexts.len());
                    let grow = self.contexts.len().max(64).min(remaining).min(id_room);
                    if grow == 0 || self.contexts.try_reserve_exact(grow).is_err() {
                        return Ok(None);
                    }
                }
                if !put(&mut self.known_contexts, at, parent, value.0, id) {
                    return Ok(None);
                }
                self.contexts.push(Context {
                    parent,
                    jump,
                    depth,
                    value,
                    level: level | ANCHOR_BIT,
                });
                self.anchor_contexts = self.anchor_contexts.saturating_add(1);
                Ok(Some(id))
            }
        }
    }

    pub fn extend_chain(&mut self, base: u32, values: &[Val]) -> Result<Option<u32>, Code> {
        if index(base) >= self.contexts.len() {
            return Err(Fail::Invalid.into());
        }
        if values.is_empty() {
            return Ok(Some(base));
        }
        for &value in values {
            self.held(value)?;
        }
        let mut at = base;
        for &value in values {
            let Some(next) = self.link_anchor(at, value)? else {
                return Ok(None);
            };
            at = next;
        }
        Ok(Some(at))
    }

    pub fn chain_scope(&self, root: u32, chain: u32, rewind: u32) -> Result<Scope, Code> {
        if index(root) >= self.roots.len() {
            return Err(Fail::Invalid.into());
        }
        let ctx = self.contexts.get(index(chain)).ok_or(Fail::Invalid)?;
        if rewind > ctx.depth {
            return Err(Fail::Invalid.into());
        }
        let rewound = if rewind == 0 {
            chain
        } else {
            self.walk_chain(chain, rewind)
        };
        let depth = self
            .contexts
            .get(index(rewound))
            .ok_or(Fail::Invalid)?
            .depth;
        let scope = if rewound == 0 {
            Scope {
                top: self.vars.len(),
                root,
                epoch: self.epoch,
                ..Scope::empty()
            }
        } else {
            Scope {
                top: self.vars.len(),
                count: 0,
                env: 0,
                mask: 0,
                extent: depth,
                root,
                context: UNKNOWN,
                chain: rewound,
                spread: 0,
                epoch: self.epoch,
            }
        };
        self.live(&scope)?;
        Ok(scope)
    }

    pub(super) fn chain(&mut self, range: u32, scope: &Scope) -> Result<u32, Code> {
        if scope.env == 0 && scope.context != UNKNOWN {
            return Ok(scope.context);
        }
        if scope.env == 0
            && range <= scope.count
            && scope.top <= self.vars.len()
            && index(scope.count) <= scope.top
        {
            let start = scope.top.wrapping_sub(index(scope.count));
            let (mut at, done) = match self.cached_chain {
                Some((cs, cc, cid)) if cs == start => {
                    if cc == scope.count {
                        return Ok(cid);
                    }
                    if cc > scope.count {
                        return Ok(self.walk_chain(cid, cc.wrapping_sub(scope.count)));
                    }
                    (cid, index(cc))
                }
                _ => (0, 0),
            };
            let total = index(scope.count);
            for offset in done..total {
                let value = self
                    .vars
                    .get(start.wrapping_add(offset))
                    .copied()
                    .unwrap_or(Val::NONE);
                at = self.link(at, value)?;
            }
            self.cached_chain = Some((start, scope.count, at));
            return Ok(at);
        }
        let visible = scope.count.saturating_add(scope.extent);
        let (mut at, count) = if scope.chain != 0 && range <= visible {
            self.promote_anchor(scope.chain)?;
            (scope.chain, scope.count)
        } else {
            (0, range)
        };
        for idx in (0..count).rev() {
            at = self.link(at, self.read(scope, idx))?;
        }
        Ok(at)
    }

    pub(super) fn context_level(&self, at: u32) -> Reach {
        self.contexts
            .get(index(at))
            .map_or(Reach::VOID, |context| context.level())
    }

    pub(super) fn closure(&self, at: Val) -> Option<(TermId, u32)> {
        match self.cell(at) {
            Cell::Lam { term, env } | Cell::Pi { term, env } | Cell::Thunk { term, env } => {
                Some((term, env))
            }
            _ => None,
        }
    }

    pub fn opened(&self, closure: Val) -> Result<Scope, Code> {
        let (term, env) = self.closure(closure).ok_or(Fail::Invalid)?;
        if self.pool.is_empty() {
            return Err(Fail::Nodes.into());
        }
        let root = *self.pool.get(index(env)).ok_or(Fail::Nodes)?;
        let info = self.terms.get(term);
        let range = self.terms.range(term, info);
        let deep = is_deep(range);
        let spread = self.terms.spread(term, info);
        let first = index(env).wrapping_add(1);
        Ok(Scope {
            top: self.vars.len(),
            count: 0,
            env,
            mask: match spread {
                Some(own) => nearest(own.mask) | FAR,
                None if deep => 0,
                None => info.mask,
            },
            spread: spread.map_or(0, |own| own.at),
            extent: range,
            root,
            context: if env == 0 { 0 } else { UNKNOWN },
            chain: if deep {
                self.pool.get(first).copied().unwrap_or(0)
            } else {
                0
            },
            epoch: self.epoch,
        })
    }

    #[must_use]
    #[inline]
    pub fn peek(&self, scope: &Scope, idx: u32) -> Val {
        if self.current(scope) {
            self.read(scope, idx)
        } else {
            Val::NONE
        }
    }

    #[inline]
    pub(super) const fn mix_far(state: u64, value: u64) -> u64 {
        (state.rotate_left(29) ^ value).wrapping_mul(0x9e37_79b9_7f4a_7c15)
    }

    pub(in crate::nbe) fn fill_far_words(
        &self,
        scope: &Scope,
        near: u32,
        far_end: u32,
        out: &mut [u32],
        mut state: u64,
    ) -> u64 {
        if !self.current(scope) {
            for slot in out.iter_mut() {
                *slot = 0;
                state = Self::mix_far(state, 0);
            }
            return state;
        }
        let mut used = 0_usize;
        let bound = if scope.count >= NEAR {
            u32::MAX
        } else {
            1_u32.wrapping_shl(scope.count).wrapping_sub(1)
        };
        let mut local = near & bound;
        let top = scope.top.wrapping_sub(1);
        while local != 0 {
            let at = top.wrapping_sub(index(local.trailing_zeros()));
            let value = self.vars.get(at).copied().unwrap_or(Val::NONE).0;
            if let Some(slot) = out.get_mut(used) {
                *slot = value;
            }
            used = used.wrapping_add(1);
            state = Self::mix_far(state, u64::from(value));
            local &= local.wrapping_sub(1);
        }
        let mut outer = near & !bound;
        while outer != 0 {
            let idx = outer.trailing_zeros();
            let value = self.peek_env(scope, idx.wrapping_sub(scope.count)).0;
            if let Some(slot) = out.get_mut(used) {
                *slot = value;
            }
            used = used.wrapping_add(1);
            state = Self::mix_far(state, u64::from(value));
            outer &= outer.wrapping_sub(1);
        }
        if far_end <= NEAR {
            return state;
        }
        let vars_end = far_end.min(scope.count);
        if NEAR < vars_end {
            let count = index(vars_end.wrapping_sub(NEAR));
            let hi = scope.top.wrapping_sub(index(NEAR));
            let slice_ok = hi <= self.vars.len() && count <= hi;
            if slice_ok && let Some(src) = self.vars.get(hi.wrapping_sub(count)..hi) {
                for (&Val(value), slot) in src.iter().rev().zip(out.iter_mut().skip(used)) {
                    *slot = value;
                    state = Self::mix_far(state, u64::from(value));
                }
                used = used.saturating_add(count);
            } else {
                for idx in NEAR..vars_end {
                    let at = scope.top.wrapping_sub(index(idx)).wrapping_sub(1);
                    let value = self.vars.get(at).copied().unwrap_or(Val::NONE).0;
                    if let Some(slot) = out.get_mut(used) {
                        *slot = value;
                    }
                    used = used.wrapping_add(1);
                    state = Self::mix_far(state, u64::from(value));
                }
            }
        }
        let rest_start = NEAR.max(scope.count);
        if far_end <= rest_start {
            return state;
        }
        let Some(tail) = out.get_mut(used..) else {
            return state;
        };
        self.fill_far_env(scope, rest_start, far_end, tail, state)
    }

    #[inline(never)]
    pub(super) fn fill_far_env(
        &self,
        scope: &Scope,
        rest_start: u32,
        far_end: u32,
        tail: &mut [u32],
        mut state: u64,
    ) -> u64 {
        let rest_count = index(far_end.wrapping_sub(rest_start));
        let offset = rest_start.wrapping_sub(scope.count);
        if scope.spread != 0 {
            for (idx, slot) in (offset..).zip(tail.iter_mut().take(rest_count)) {
                let value = self.peek_env(scope, idx).0;
                *slot = value;
                state = Self::mix_far(state, u64::from(value));
            }
            return state;
        }
        if scope.chain != 0 {
            let live_chain = index(scope.extent.saturating_sub(offset)).min(rest_count);
            let mut chain = if live_chain != 0 {
                self.walk_chain(scope.chain, offset)
            } else {
                0
            };
            let mut filled = 0_usize;
            for slot in tail.iter_mut().take(live_chain) {
                let Some(ctx) = (chain != 0)
                    .then(|| self.contexts.get(index(chain)))
                    .flatten()
                else {
                    break;
                };
                let value = ctx.value.0;
                *slot = value;
                state = Self::mix_far(state, u64::from(value));
                chain = ctx.parent;
                filled = filled.wrapping_add(1);
            }
            for slot in tail
                .iter_mut()
                .skip(filled)
                .take(rest_count.saturating_sub(filled))
            {
                *slot = 0;
                state = Self::mix_far(state, 0);
            }
            return state;
        }
        let mut idx = rest_start;
        if idx < NEAR.saturating_add(scope.count) {
            let env_near_end = far_end.min(NEAR.saturating_add(scope.count));
            while idx < env_near_end
                && let Some(slot) = tail.get_mut(index(idx.wrapping_sub(rest_start)))
            {
                let value = self.peek_env(scope, idx.wrapping_sub(scope.count)).0;
                *slot = value;
                state = Self::mix_far(state, u64::from(value));
                idx = idx.wrapping_add(1);
            }
        }
        if idx >= far_end {
            return state;
        }
        let done = index(idx.wrapping_sub(rest_start));
        let left = rest_count.saturating_sub(done);
        let Some(pool_tail) = tail.get_mut(done..) else {
            return state;
        };
        if scope.mask & FAR == 0 || offset.max(idx.wrapping_sub(scope.count)) >= scope.extent {
            for slot in pool_tail.iter_mut().take(left) {
                *slot = 0;
                state = Self::mix_far(state, 0);
            }
            return state;
        }
        let first_env = idx.wrapping_sub(scope.count);
        let live_env = index(scope.extent.saturating_sub(first_env)).min(left);
        let before = (scope.mask & !FAR)
            .count_ones()
            .wrapping_add(first_env.wrapping_sub(NEAR));
        let at = index(scope.env).wrapping_add(index(before)).wrapping_add(1);
        let avail = self.pool.len().saturating_sub(at).min(live_env);
        if let Some(src) = self.pool.get(at..at.saturating_add(avail)) {
            for (&value, slot) in src.iter().zip(pool_tail.iter_mut()) {
                *slot = value;
                state = Self::mix_far(state, u64::from(value));
            }
        }
        for slot in pool_tail
            .iter_mut()
            .skip(avail)
            .take(left.saturating_sub(avail))
        {
            *slot = 0;
            state = Self::mix_far(state, 0);
        }
        state
    }

    pub(in crate::nbe) fn peek_range(
        &self,
        scope: &Scope,
        start: u32,
        end: u32,
    ) -> impl Iterator<Item = Val> + '_ {
        let scope = *scope;
        let live = self.current(&scope);
        let mut idx = start;
        let mut chain = if live && scope.chain != 0 && end > start && end > scope.count {
            let first = start.max(scope.count);
            let offset = first.wrapping_sub(scope.count);
            if offset < scope.extent {
                self.walk_chain(scope.chain, offset)
            } else {
                0
            }
        } else {
            0
        };
        core::iter::from_fn(move || {
            if idx >= end {
                return None;
            }
            let cur = idx;
            idx = idx.wrapping_add(1);
            if !live {
                return Some(Val::NONE);
            }
            if cur < scope.count {
                let at = scope.top.wrapping_sub(index(cur)).wrapping_sub(1);
                return Some(self.vars.get(at).copied().unwrap_or(Val::NONE));
            }
            if scope.chain != 0 {
                let offset = cur.wrapping_sub(scope.count);
                if offset >= scope.extent || chain == 0 {
                    return Some(Val::NONE);
                }
                let Some(ctx) = self.contexts.get(index(chain)) else {
                    chain = 0;
                    return Some(Val::NONE);
                };
                chain = ctx.parent;
                return Some(ctx.value);
            }
            Some(self.peek_env(&scope, cur.wrapping_sub(scope.count)))
        })
    }

    #[inline]
    pub(in crate::nbe) fn read(&self, scope: &Scope, idx: u32) -> Val {
        if idx < scope.count {
            let at = scope.top.wrapping_sub(index(idx)).wrapping_sub(1);
            return self.vars.get(at).copied().unwrap_or(Val::NONE);
        }
        self.captured(scope, idx.wrapping_sub(scope.count))
    }

    #[inline(never)]
    pub(super) fn captured(&self, scope: &Scope, idx: u32) -> Val {
        self.peek_env(scope, idx)
    }

    pub(super) fn walk_chain(&self, chain: u32, steps: u32) -> u32 {
        let mut at = chain;
        let mut left = steps;
        while left != 0 && at != 0 {
            let Some(ctx) = self.contexts.get(index(at)) else {
                return 0;
            };
            let jump_depth = self.contexts.get(index(ctx.jump)).map_or(0, |j| j.depth);
            let span = ctx.depth.saturating_sub(jump_depth);
            if span != 0 && span <= left {
                at = ctx.jump;
                left = left.wrapping_sub(span);
            } else {
                at = ctx.parent;
                left = left.wrapping_sub(1);
            }
        }
        at
    }

    pub(in crate::nbe) fn eval_chain(
        &self,
        term: TermId,
        scope: &Scope,
        range: u32,
    ) -> Result<Option<u32>, Code> {
        if !term.is_base()
            || scope.count != 0 && (scope.top > self.vars.len() || index(scope.count) > scope.top)
        {
            return Ok(None);
        }
        let chain = self.capture_chain(scope, range);
        if chain.is_some() {
            self.usable(term, scope)?;
        }
        Ok(chain)
    }

    pub(in crate::nbe) fn capture_chain(&self, scope: &Scope, range: u32) -> Option<u32> {
        if scope.env != 0 || scope.context == UNKNOWN {
            return self.far_chain(scope, range);
        }
        if !self.current(scope)
            || range > scope.count
            || scope.top > self.vars.len()
            || index(scope.count) > scope.top
            || self.contexts.get(index(scope.context))?.depth != scope.count
        {
            return None;
        }
        let chain = self.walk_chain(scope.context, NEAR);
        (self.contexts.get(index(chain))?.depth >= range.checked_sub(NEAR)?).then_some(chain)
    }

    pub(in crate::nbe) fn far_chain(&self, scope: &Scope, range: u32) -> Option<u32> {
        let skip = NEAR.checked_sub(scope.count)?;
        if scope.chain == 0
            || !self.current(scope)
            || range > scope.count.saturating_add(scope.extent)
        {
            return None;
        }
        let chain = self.walk_chain(scope.chain, skip);
        let depth = self.contexts.get(index(chain))?.depth;
        (depth >= range.checked_sub(NEAR)?).then_some(chain)
    }

    pub(in crate::nbe) fn chain_values(&self, mut chain: u32) -> impl Iterator<Item = Val> + '_ {
        core::iter::from_fn(move || {
            if chain == 0 {
                return None;
            }
            let context = self.contexts.get(index(chain))?;
            chain = context.parent;
            Some(context.value)
        })
    }

    pub(super) fn peek_chain(&self, chain: u32, idx: u32) -> Val {
        let at = self.walk_chain(chain, idx);
        if at == 0 {
            return Val::NONE;
        }
        self.contexts
            .get(index(at))
            .map_or(Val::NONE, |context| context.value)
    }

    pub(super) fn peek_env(&self, scope: &Scope, idx: u32) -> Val {
        if idx >= scope.extent {
            return Val::NONE;
        }
        if scope.chain != 0 {
            return self.peek_chain(scope.chain, idx);
        }
        let before = if idx < NEAR {
            if scope.mask.wrapping_shr(idx) & 1 == 0 {
                return Val::NONE;
            }
            let below = 1_u32.wrapping_shl(idx).wrapping_sub(1);
            (scope.mask & below).count_ones()
        } else if scope.spread != 0 {
            let (own, bit) = (self.terms.spread_at(scope.spread), 1_u128.wrapping_shl(idx));
            if own & bit == 0 {
                return Val::NONE;
            }
            (own & bit.wrapping_sub(1)).count_ones()
        } else {
            if scope.mask & FAR == 0 {
                return Val::NONE;
            }
            (scope.mask & !FAR)
                .count_ones()
                .wrapping_add(idx.wrapping_sub(NEAR))
        };
        let at = index(scope.env).wrapping_add(index(before)).wrapping_add(1);
        self.pool.get(at).copied().map_or(Val::NONE, Val)
    }

    #[inline]
    pub fn lookup(&self, scope: &Scope, idx: u32) -> Result<Val, Code> {
        if !self.current(scope) {
            return Err(Fail::Invalid.into());
        }
        self.read(scope, idx)
            .some()
            .ok_or_else(|| Fail::Loose.into())
    }

    #[inline]
    pub(super) fn lane(&self, scope: &Scope) -> Option<&[Val; LANE]> {
        self.vars.get(..scope.top)?.last_chunk()
    }

    #[cold]
    #[inline(never)]
    pub(super) fn short_lane(&self, scope: &Scope) -> [Val; LANE] {
        let mut lane = [Val::NONE; LANE];
        let mut at = scope.top;
        for slot in lane.iter_mut().rev() {
            at = at.wrapping_sub(1);
            *slot = self.vars.get(at).copied().unwrap_or(Val::NONE);
        }
        lane
    }

    #[inline]
    pub(super) fn gather_near(
        &self,
        info: &Term,
        scope: &Scope,
        out: &mut [u32; 32],
    ) -> (usize, u64) {
        let root = if info.params() == 0 { 0 } else { scope.root };
        let mask = info.mask & !FAR;
        let mut state = u64::from(root);
        let bound = if scope.count >= NEAR {
            u32::MAX
        } else {
            1_u32.wrapping_shl(scope.count).wrapping_sub(1)
        };
        let [own, words @ ..] = out;
        *own = root;
        let mut local = mask & bound;
        let mut short = None;
        let lane = self
            .lane(scope)
            .unwrap_or_else(|| short.insert(self.short_lane(scope)));
        let mut words = words.iter_mut();
        while local != 0
            && let Some(word) = words.next()
        {
            let value = lane_at(lane, local);
            *word = value.0;
            state = step(state, value.0);
            local &= local.wrapping_sub(1);
        }
        let outer = mask & !bound;
        if outer != 0 {
            self.gather_outer(outer.wrapping_shr(scope.count), scope, words, &mut state);
        }
        (index(mask.count_ones()).wrapping_add(1), state)
    }

    #[inline]
    pub(super) fn gather_outer(
        &self,
        mut wanted: u32,
        scope: &Scope,
        words: core::slice::IterMut<'_, u32>,
        state: &mut u64,
    ) {
        let mut near = scope.mask & !FAR;
        let mut at = index(scope.env).wrapping_add(1);
        for word in words {
            if wanted == 0 {
                return;
            }
            let bit = wanted.isolate_lowest_one();
            let value = if scope.chain == 0 {
                let below = near & bit.wrapping_sub(1);
                at = at.wrapping_add(index(below.count_ones()));
                near ^= below;
                if near & bit == 0 {
                    0
                } else {
                    self.pool.get(at).copied().unwrap_or(0)
                }
            } else {
                self.peek_env(scope, wanted.trailing_zeros()).0
            };
            *word = value;
            *state = step(*state, value);
            wanted ^= bit;
        }
    }

    pub(super) fn gather_far(
        &mut self,
        info: &Term,
        range: u32,
        scope: &Scope,
    ) -> Result<(usize, u64), Code> {
        let mut stack = [0_u32; 32];
        let (used, mut state) = self.gather_near(info, scope, &mut stack);
        let far = index(range.saturating_sub(NEAR));
        let total = used.checked_add(far).ok_or(Fail::Nodes)?;
        let need = total.saturating_sub(self.buffer.len());
        reserve_buffer(&mut self.buffer, need)?;
        if self.buffer.len() < total {
            self.buffer.resize(total, 0);
        }
        if let (Some(dst), Some(src)) = (self.buffer.get_mut(..used), stack.get(..used)) {
            dst.copy_from_slice(src);
        }
        let mut cursor = used;
        for idx in NEAR..range {
            let value = self.read(scope, idx);
            if let Some(slot) = self.buffer.get_mut(cursor) {
                *slot = value.0;
            }
            cursor = cursor.wrapping_add(1);
            state = step(state, value.0);
        }
        Ok((cursor, state))
    }

    pub fn close(&mut self, shape: Shape, term: TermId, scope: &Scope) -> Result<Val, Code> {
        let info = self.usable(term, scope)?;
        let first = self.terms.first_copy(term, &info);
        self.close_with_info(shape, term, &info, first, scope)
    }

    #[inline]
    pub(in crate::nbe) fn close_of(
        &mut self,
        shape: Shape,
        term: TermId,
        info: &Term,
        scope: &Scope,
    ) -> Result<Val, Code> {
        self.live(scope)?;
        let first = self.terms.first_copy(term, info);
        self.close_with_info(shape, term, info, first, scope)
    }

    pub(super) fn close_with_info(
        &mut self,
        shape: Shape,
        term: TermId,
        info: &Term,
        first: TermId,
        scope: &Scope,
    ) -> Result<Val, Code> {
        if self.pool.is_empty() {
            return Err(Fail::Nodes.into());
        }
        let level = self.terms.level(term);
        if info.mask == 0 {
            let root = if info.params() == 0 { 0 } else { scope.root };
            return self.intern_close0(shape, first, root, level);
        }
        if !info.uses_far() {
            let mut stack = [0_u32; 32];
            let (used, state) = self.gather_near(info, scope, &mut stack);
            let wanted = stack.get(..used).ok_or(Fail::Invalid)?;
            return self.intern_close_span(shape, first, wanted, state, level, false);
        }
        if let Some(own) = self.terms.spread(term, info) {
            let root = if info.params() == 0 { 0 } else { scope.root };
            return self.close_spread((shape, first, level), own.mask, root, scope);
        }
        let range = self.terms.range(term, info);
        if is_deep(range) {
            let chain = self.chain(range, scope)?;
            let root = if info.params() == 0 { 0 } else { scope.root };
            let wanted = [root, chain];
            let state = pair(root, chain);
            return self.intern_close_span(shape, first, &wanted, state, level, true);
        }
        let (used, state) = self.gather_far(info, range, scope)?;
        let buffer = core::mem::take(&mut self.buffer);
        let result = (|| {
            let wanted = buffer.get(..used).ok_or(Fail::Invalid)?;
            self.intern_close_span(shape, first, wanted, state, level, false)
        })();
        self.buffer = buffer;
        result
    }

    #[inline]
    pub(super) fn intern_close0(
        &mut self,
        shape: Shape,
        term: TermId,
        root: u32,
        level: Reach,
    ) -> Result<Val, Code> {
        let kind = shape.close0_kind();
        let l1_hash = hash_tagged_pair(kind, term.0, root);
        if let Some(id) = self.cell_l1.get(l1_hash, kind, term.0, root) {
            return Ok(Val(id));
        }
        let hash = hash2(pair(shape.tag(), term.0), u64::from(root));
        let (slots, pool) = (&self.slots, &self.pool);
        let at = match self.known.seek(hash, |id| {
            let Some(slot) = slots.get(index(id)) else {
                return false;
            };
            let env = match (slot.cell, shape) {
                (Cell::Lam { term: own, env }, Shape::Lam)
                | (Cell::Pi { term: own, env }, Shape::Pi)
                | (Cell::Thunk { term: own, env }, Shape::Thunk)
                    if own == term =>
                {
                    index(env)
                }
                _ => return false,
            };
            pool.get(env) == Some(&root)
        }) {
            Ok(id) => {
                self.cell_l1.set(l1_hash, kind, term.0, root, id);
                return Ok(Val(id));
            }
            Err(at) => at,
        };
        let id = if root == 0 {
            let env = 0;
            self.push_slot(shape.cell(term, env), level, Val::NONE)?
        } else {
            if self.pool.is_empty() {
                return Err(Fail::Nodes.into());
            }
            let env = u32::try_from(self.pool.len()).map_err(|_| Fail::Nodes)?;
            if self.pool.len().saturating_add(1) > self.max_nodes() {
                return Err(Fail::Nodes.into());
            }
            let id = self.can_push_slot(level)?;
            push_slot_and_one(
                &mut self.slots,
                &mut self.pool,
                make_slot(id, shape.cell(term, env), level, Val::NONE),
                root,
                #[cfg(test)]
                heap_reserve_probe::Target::Pool,
            )?;
            id
        };
        self.known.put(at, hash, id);
        self.cell_l1.set(l1_hash, kind, term.0, root, id);
        Ok(Val(id))
    }

    #[inline]
    pub(super) fn intern_close_span(
        &mut self,
        shape: Shape,
        term: TermId,
        wanted: &[u32],
        state: u64,
        base_level: Reach,
        deep: bool,
    ) -> Result<Val, Code> {
        let hash = hash2(pair(shape.tag(), term.0), state);
        let (slots, pool) = (&self.slots, &self.pool);
        let at = match self.known.seek(hash, |id| {
            let Some(slot) = slots.get(index(id)) else {
                return false;
            };
            let env = match (slot.cell, shape) {
                (Cell::Lam { term: own, env }, Shape::Lam)
                | (Cell::Pi { term: own, env }, Shape::Pi)
                | (Cell::Thunk { term: own, env }, Shape::Thunk)
                    if own == term =>
                {
                    index(env)
                }
                _ => return false,
            };
            pool.get(env..env.wrapping_add(wanted.len()))
                .is_some_and(|own| same_words(own, wanted))
        }) {
            Ok(id) => return Ok(Val(id)),
            Err(at) => at,
        };
        let mut level = base_level;
        if deep {
            level = level.max(
                wanted
                    .get(1)
                    .map_or(Reach::VOID, |&at| self.context_level(at)),
            );
        } else {
            for &value in wanted.iter().skip(1) {
                if value != 0 {
                    level = level.max(self.level(Val(value)));
                }
            }
        }
        if self.pool.is_empty() {
            return Err(Fail::Nodes.into());
        }
        let env = u32::try_from(self.pool.len()).map_err(|_| Fail::Nodes)?;
        if self.pool.len().saturating_add(wanted.len()) > self.max_nodes() {
            return Err(Fail::Nodes.into());
        }
        let id = self.can_push_slot(level)?;
        push_slot_and_slice(
            &mut self.slots,
            &mut self.pool,
            make_slot(id, shape.cell(term, env), level, Val::NONE),
            wanted,
            #[cfg(test)]
            heap_reserve_probe::Target::Pool,
        )?;
        self.known.put(at, hash, id);
        Ok(Val(id))
    }

    pub(in crate::nbe) fn known_thunk(
        &self,
        term: TermId,
        first: TermId,
        scope: &Scope,
    ) -> Option<Val> {
        let info = self.usable(term, scope).ok()?;
        if let Some(own) = self.terms.spread(term, &info) {
            let root = if info.params() == 0 { 0 } else { scope.root };
            return self.known_spread(first, own.mask, root, scope);
        }
        let range = self.terms.range(term, &info);
        let mut words = [0; 32];
        let (used, state, end) = if is_deep(range) {
            let root = if info.params() == 0 { 0 } else { scope.root };
            let (mut chain, count) = if scope.env == 0 && scope.context != UNKNOWN {
                (scope.context, 0)
            } else if scope.env == 0 && range <= scope.count {
                (0, scope.count)
            } else if scope.chain != 0 && range <= scope.count.saturating_add(scope.extent) {
                (scope.chain, scope.count)
            } else {
                (0, range)
            };
            for idx in (0..count).rev() {
                chain = self
                    .known_contexts
                    .seek(chain, self.read(scope, idx).0)
                    .ok()?;
            }
            words[0] = root;
            words[1] = chain;
            (2, pair(root, chain), NEAR)
        } else {
            let (used, state) = self.gather_near(&info, scope, &mut words);
            (used, state, range)
        };
        let far = (NEAR..end).map(|idx| self.read(scope, idx).0);
        let state = far.clone().fold(state, step);
        let len = used.checked_add(far.len())?;
        let wanted = words.get(..used)?.iter().copied().chain(far);
        self.seek_thunk(first, state, len, &wanted)
    }

    pub(super) fn seek_thunk(
        &self,
        first: TermId,
        state: u64,
        len: usize,
        wanted: &(impl Iterator<Item = u32> + Clone),
    ) -> Option<Val> {
        let hash = hash2(pair(Shape::Thunk.tag(), first.0), state);
        self.known
            .seek(hash, |id| {
                let Cell::Thunk { term: own, env } = self.cell(Val(id)) else {
                    return false;
                };
                own == first
                    && self
                        .pool
                        .get(index(env)..index(env).saturating_add(len))
                        .is_some_and(|span| span.iter().copied().eq(wanted.clone()))
            })
            .ok()
            .map(Val)
    }

    #[inline]
    pub fn key(&mut self, term: TermId, scope: &Scope, key: &mut Key) -> Result<(), Code> {
        let info = self.usable(term, scope)?;
        self.key_of(term, &info, scope, key)
    }

    #[inline]
    pub(in crate::nbe) fn key_of(
        &mut self,
        term: TermId,
        info: &Term,
        scope: &Scope,
        key: &mut Key,
    ) -> Result<(), Code> {
        self.live(scope)?;
        let first = self.terms.first_copy(term, info);
        if !self.fill((term, first), info, scope, key) {
            key.used = 0;
            key.cell = self.close_with_info(Shape::Thunk, term, info, first, scope)?;
        }
        Ok(())
    }

    #[inline]
    pub(in crate::nbe) fn check_usable(&self, term: TermId, scope: &Scope) -> Result<(), Code> {
        self.usable(term, scope)?;
        Ok(())
    }

    #[inline]
    pub(in crate::nbe) fn key_near(
        &mut self,
        term: TermId,
        info: &Term,
        scope: &Scope,
        key: &mut Key,
    ) -> Result<bool, Code> {
        self.live(scope)?;
        let first = self.terms.first_copy(term, info);
        Ok(self.fill((term, first), info, scope, key))
    }

    #[inline]
    pub(super) fn fill(
        &self,
        (term, first): (TermId, TermId),
        info: &Term,
        scope: &Scope,
        key: &mut Key,
    ) -> bool {
        let mask = info.mask;
        let captures = index(mask.count_ones());
        if mask & FAR != 0 {
            return self.fill_spread((term, first), info, scope, key);
        }
        if captures > WIDE.saturating_sub(2) {
            return false;
        }
        let root = if info.params() == 0 { 0 } else { scope.root };
        let [own, base, words @ ..] = &mut key.words;
        *own = first.0.wrapping_add(1);
        *base = root;
        let mut state = pair(first.0, root);
        let bound = if scope.count >= NEAR {
            u32::MAX
        } else {
            1_u32.wrapping_shl(scope.count).wrapping_sub(1)
        };
        let mut local = mask & bound;
        let mut words = words.iter_mut();
        if local != 0 {
            let Some(lane) = self.lane(scope) else {
                return false;
            };
            while local != 0
                && let Some(word) = words.next()
            {
                let Val(value) = lane_at(lane, local);
                *word = value;
                state = step(state, value);
                local &= local.wrapping_sub(1);
            }
        }
        let outer = mask & !bound;
        if outer != 0 && !self.fill_outer(outer.wrapping_shr(scope.count), scope, words, &mut state)
        {
            return false;
        }
        key.used = captures.wrapping_add(2);
        key.hash = hash1(state);
        true
    }

    #[inline]
    pub(super) fn fill_outer(
        &self,
        mut wanted: u32,
        scope: &Scope,
        words: core::slice::IterMut<'_, u32>,
        state: &mut u64,
    ) -> bool {
        let mut near = scope.mask & !FAR;
        let mut at = index(scope.env).wrapping_add(1);
        for word in words {
            if wanted == 0 {
                return true;
            }
            let bit = wanted.isolate_lowest_one();
            let value = if scope.chain == 0 {
                let below = near & bit.wrapping_sub(1);
                at = at.wrapping_add(index(below.count_ones()));
                near ^= below;
                if near & bit == 0 {
                    0
                } else {
                    let Some(&value) = self.pool.get(at) else {
                        return false;
                    };
                    value
                }
            } else {
                self.peek_env(scope, wanted.trailing_zeros()).0
            };
            *word = value;
            *state = step(*state, value);
            wanted ^= bit;
        }
        wanted == 0
    }

    pub fn reach(&self, term: TermId, scope: &Scope) -> Result<Reach, Code> {
        let info = self.usable(term, scope)?;
        let mut level = self.terms.level(term);
        let range = self.terms.range(term, &info);
        if is_deep(range) {
            if scope.env == 0 && scope.context != UNKNOWN {
                return Ok(level.max(self.context_level(scope.context)));
            }
            if scope.chain != 0 && scope.count == 0 && range <= scope.extent {
                return Ok(level.max(self.context_level(scope.chain)));
            }
        }
        if let Some(own) = self.terms.spread(term, &info) {
            return Ok(self.spread_reach(own.mask, scope, level));
        }
        let mut mask = info.mask & !FAR;
        while mask != 0 {
            let value = self.read(scope, mask.trailing_zeros());
            if value != Val::NONE {
                level = level.max(self.level(value));
            }
            mask &= mask.wrapping_sub(1);
        }
        if info.uses_far() {
            for idx in NEAR..range {
                let value = self.read(scope, idx);
                if value != Val::NONE {
                    level = level.max(self.level(value));
                }
            }
        }
        Ok(level)
    }

    #[must_use]
    pub fn covers(&mut self, term: TermId, scope: &Scope, closure: Val) -> bool {
        let Some((own, env)) = self.closure(closure) else {
            return false;
        };
        let Ok(info) = self.usable(term, scope) else {
            return false;
        };
        let range = self.terms.range(term, &info);
        if own != self.terms.first_copy(term, &info) || is_deep(range) {
            return false;
        }
        let mut at = index(env);
        let root = if info.params() == 0 { 0 } else { scope.root };
        if self.pool.get(at) != Some(&root) {
            return false;
        }
        if let Some(own) = self.terms.spread(term, &info) {
            return self.covers_spread(own.mask, scope, at);
        }
        let mut mask = info.mask & !FAR;
        while mask != 0 {
            at = at.wrapping_add(1);
            if self.pool.get(at) != Some(&self.read(scope, mask.trailing_zeros()).0) {
                return false;
            }
            mask &= mask.wrapping_sub(1);
        }
        !info.uses_far()
            || (NEAR..range).all(|idx| {
                at = at.wrapping_add(1);
                self.pool.get(at) == Some(&self.read(scope, idx).0)
            })
    }
    pub(in crate::nbe) fn nats_equal(&self, left: u32, right: u32) -> Result<bool, Code> {
        let first = self.terms.nat_value(left).ok_or(Fail::Invalid)?;
        let second = self.terms.nat_value(right).ok_or(Fail::Invalid)?;
        Ok(left == right || first == second)
    }
}
