use alloc::vec::Vec;

use super::super::fail::{Code, Fail, Res};
use super::super::recall::{ChainEntry, ChainTable, Key, Recall, SoftFar, WIDE};
use super::super::state::Core;
#[cfg(feature = "verify-caches")]
use super::super::state::audit::{Claim, Site};
use super::super::table::{hash1, index, pair, split, try_shrink_to_fit};
use super::super::tally::{Event, hit};
use super::super::term::{Node, Term, TermId};
use super::super::value::{Cell, Heap, Scope, Val};
use crate::level::NameId;

pub(super) const ACTIVE_FRAME: u32 = 1 << 31;
const INVALIDATED: u32 = 1 << 30;
const LIVE_WORDS: u32 = !(ACTIVE_FRAME | INVALIDATED);
const LARGE: u32 = 8;
const FAR_BIT: u32 = 1 << 31;
const NEAR_VARS: u32 = 31;
const FAR_MAX_RANGE: u32 = 512;
const FAR_MAX_KEY: usize = 512;
const DEEP_MAX_RANGE: u32 = 1 << 14;
const DEEP_MAX_KEY: usize = (1 << 14) + 2;

#[inline]
pub(super) fn eligible(core: &Core<'_>, term: TermId) -> bool {
    eligible_as(core, term, core.heap.terms.get(term))
}

#[inline]
pub(super) fn eligible_as(core: &Core<'_>, term: TermId, info: &Term) -> bool {
    info.size() > LARGE
        && !info.closed()
        && core.caches.enabled(7)
        && core.heap.terms.shared(term, info)
}

#[inline]
pub(super) fn fits_inline(heap: &Heap<'_>, term: TermId, info: &Term) -> bool {
    if info.uses_far() {
        return heap.terms.narrow(term);
    }
    index(info.mask.count_ones()) <= WIDE.saturating_sub(2)
}

#[inline]
fn needed_far_key(info: &Term, range: u32) -> Option<usize> {
    let near_mask = info.mask & !FAR_BIT;
    let far_count = if info.uses_far() {
        range.saturating_sub(NEAR_VARS)
    } else {
        0
    };
    Some(
        2_usize
            .saturating_add(usize::try_from(near_mask.count_ones()).ok()?)
            .saturating_add(usize::try_from(far_count).ok()?),
    )
}

struct FarKey {
    first: TermId,
    root: u32,
    near: u32,
    far_end: u32,
    needed: usize,
}

impl FarKey {
    fn captures<'s>(&self, heap: &'s Heap<'_>, scope: &'s Scope) -> impl Iterator<Item = u32> + 's {
        let mut mask = self.near;
        core::iter::from_fn(move || {
            if mask == 0 {
                return None;
            }
            let idx = mask.trailing_zeros();
            mask &= mask.wrapping_sub(1);
            Some(idx)
        })
        .map(move |idx| heap.peek(scope, idx).0)
        .chain(heap.peek_range(scope, NEAR_VARS, self.far_end).map(|v| v.0))
    }

    fn fill_fallible(&self, heap: &Heap<'_>, scope: &Scope, buf: &mut Vec<u32>) -> Option<u32> {
        let base = buf.len();
        let end = base.checked_add(self.needed)?;
        buf.try_reserve_exact(self.needed).ok()?;
        buf.resize(end, 0);
        let out = buf.get_mut(base..end)?;
        let (prefix, tail) = out.split_at_mut_checked(2)?;
        let [first, root] = prefix else {
            buf.truncate(base);
            return None;
        };
        *first = self.first.0;
        *root = self.root;
        let state = pair(self.first.0, self.root);
        let state = if tail.is_empty() {
            state
        } else {
            heap.fill_far_words(scope, self.near, self.far_end, tail, state)
        };
        Some(hash1(state))
    }
}

pub(super) fn store_far(
    sf: &mut SoftFar,
    span: (usize, usize),
    hash: u32,
    value: Val,
    pending: bool,
) -> bool {
    sf.store(span, hash, value, pending)
}

enum FarProbe {
    Hit(Val),
    Miss(FarFrame),
    Skip,
}

struct FarFrame {
    parent: Option<u32>,
    prefix: Vec<u32>,
    spill: Option<SpillStamp>,
    saved_key: Option<(usize, u32)>,
}

#[derive(Clone, Copy)]
struct SpillStamp {
    live_words: u32,
    other_live_words: u32,
    evictions: u64,
}

const RUN_ENCODED: u32 = 1 << 31;
const SPILL_HEADER: usize = 5;
const ENTRY_HEADER: usize = 4;
const SPILL_WORDS: usize = 64 * (ENTRY_HEADER + 2);

fn capture_runs(captures: impl Iterator<Item = u32>) -> impl Iterator<Item = u32> {
    let mut captures = captures.peekable();
    core::iter::from_fn(move || {
        let first = captures.next()?;
        let mut last = first;
        while let Some(next) = captures.next_if(|v| v.checked_add(1) == Some(last)) {
            last = next;
        }
        Some([first, last])
    })
    .flatten()
}

fn active_live_words(sf: &SoftFar) -> (Option<u32>, usize) {
    let parent = sf
        .buf
        .first()
        .copied()
        .filter(|word| word & ACTIVE_FRAME != 0 && index(word & LIVE_WORDS) <= sf.buf_cap());
    let live = parent.map_or(sf.buf.len(), |word| index(word & LIVE_WORDS));
    (parent, live)
}

impl SpillStamp {
    fn new(live: usize, other: &SoftFar, evictions: u64) -> Option<Self> {
        let (_, other_live) = active_live_words(other);
        Some(Self {
            live_words: u32::try_from(live).ok()?,
            other_live_words: u32::try_from(other_live).ok()?,
            evictions,
        })
    }

    fn find(self, scratch: &[u32], key: &FarKey, heap: &Heap<'_>, scope: &Scope) -> Val {
        let [_, live, high, low, entries @ ..] = scratch else {
            return Val::NONE;
        };
        if self.live_words != live & !RUN_ENCODED || self.evictions != pair(*high, *low) {
            return Val::NONE;
        }
        if live & RUN_ENCODED == 0 {
            if let [value, first, root, saved @ ..] = entries
                && key.first.0 == *first
                && key.root == *root
                && key.captures(heap, scope).eq(saved.iter().copied())
            {
                return Val(*value);
            }
            return Val::NONE;
        }
        let Some((other_live, mut entries)) = entries.split_first() else {
            return Val::NONE;
        };
        while let [len, value, first, root, tail @ ..] = entries {
            let Some((saved, rest)) = tail.split_at_checked(index(*len)) else {
                break;
            };
            if (rest.is_empty() || self.other_live_words >= *other_live)
                && key.first.0 == *first
                && key.root == *root
                && capture_runs(key.captures(heap, scope)).eq(saved.iter().copied())
            {
                return Val(*value);
            }
            entries = rest;
        }
        Val::NONE
    }

    fn save(self, buf: &mut Vec<u32>, value: Val, key: &FarKey, heap: &Heap<'_>, scope: &Scope) {
        self.save_with(buf, value, key, heap, scope, |buf, n| {
            buf.try_reserve_exact(n).is_ok()
        });
    }

    #[cold]
    fn save_with(
        self,
        buf: &mut Vec<u32>,
        value: Val,
        key: &FarKey,
        heap: &Heap<'_>,
        scope: &Scope,
        mut reserve: impl FnMut(&mut Vec<u32>, usize) -> bool,
    ) {
        let (high, low) = split(self.evictions);
        let runs = || capture_runs(key.captures(heap, scope));
        let single_slot = key.needed.saturating_add(5);
        let limit = single_slot.saturating_sub(SPILL_HEADER).min(SPILL_WORDS);
        let len = runs().take(limit).count();
        let needed = len.saturating_add(ENTRY_HEADER);
        if needed > limit {
            let Some(target) = key.needed.checked_add(5) else {
                return;
            };
            if buf.capacity() < target
                && (!reserve(buf, target.saturating_sub(buf.len())) || buf.capacity() < target)
            {
                return;
            }
            buf.truncate(1);
            buf.extend_from_slice(&[self.live_words, high, low, value.0, key.first.0, key.root]);
            buf.extend(key.captures(heap, scope));
            return;
        }
        let stamp = [
            self.live_words | RUN_ENCODED,
            high,
            low,
            self.other_live_words,
        ];
        let retain_older = self.other_live_words == 0 && buf.get(1..SPILL_HEADER) == Some(&stamp);
        if !retain_older {
            let Some(extra_words) = needed.checked_add(stamp.len()) else {
                return;
            };
            let Some(target) = extra_words.checked_add(1) else {
                return;
            };
            if buf.capacity() < target
                && (!reserve(buf, target.saturating_sub(buf.len())) || buf.capacity() < target)
            {
                return;
            }
            buf.truncate(1);
            buf.extend_from_slice(&stamp);
        }
        let mut start = SPILL_HEADER;
        while buf.len().saturating_sub(start).saturating_add(needed) > limit {
            let Some(&old) = buf.get(start) else {
                return;
            };
            start = start
                .saturating_add(ENTRY_HEADER)
                .saturating_add(index(old));
        }
        let new_len = buf.len().saturating_sub(start.saturating_sub(SPILL_HEADER));
        let Some(final_len) = new_len.checked_add(needed) else {
            return;
        };
        if buf.capacity() < final_len {
            let extra = if start > SPILL_HEADER {
                final_len.saturating_sub(buf.len())
            } else {
                needed
            };
            if !reserve(buf, extra) || buf.capacity() < final_len {
                return;
            }
        }
        if start > SPILL_HEADER {
            buf.drain(SPILL_HEADER..start);
        }
        buf.extend_from_slice(&[
            u32::try_from(len).unwrap_or(u32::MAX),
            value.0,
            key.first.0,
            key.root,
        ]);
        buf.extend(runs());
    }
}

fn invalidate_spill(sf: &mut SoftFar) {
    if let Some(header) = sf.buf.first_mut()
        && *header & ACTIVE_FRAME != 0
    {
        *header |= INVALIDATED;
        sf.buf.truncate(1);
    }
}

impl FarFrame {
    fn probe(
        sf: &mut SoftFar,
        other: &SoftFar,
        key: &FarKey,
        heap: &Heap<'_>,
        scope: &Scope,
        evictions: u64,
    ) -> FarProbe {
        let (parent, live_words) = active_live_words(sf);
        let next = live_words.saturating_add(key.needed);
        let (depth, spill) = if next > sf.buf_cap() {
            let Some(stamp) = SpillStamp::new(live_words, other, evictions) else {
                return FarProbe::Skip;
            };
            (live_words, Some(stamp))
        } else {
            (next, None)
        };
        let Ok(depth) = u32::try_from(depth) else {
            return FarProbe::Skip;
        };
        let (known, saved_key) = if let Some(stamp) = spill {
            (stamp.find(&sf.buf, key, heap, scope), None)
        } else {
            if parent.is_some() {
                sf.buf.truncate(1);
            }
            let base = sf.buf.len();
            let Some(hash) = key.fill_fallible(heap, scope, &mut sf.buf) else {
                return FarProbe::Skip;
            };
            let found = sf
                .buf
                .get(base..)
                .map_or(Val::NONE, |words| sf.find(words, hash));
            if found != Val::NONE {
                sf.buf.truncate(base);
                return FarProbe::Hit(found);
            }
            if parent.is_none() && base > 0 {
                (Val::NONE, Some((base, hash)))
            } else {
                sf.buf.truncate(base);
                (Val::NONE, None)
            }
        };
        if known != Val::NONE {
            return FarProbe::Hit(known);
        }
        let prefix = if parent.is_none() && !sf.buf.is_empty() {
            core::mem::take(&mut sf.buf)
        } else {
            Vec::new()
        };
        if let Some(header) = sf.buf.first_mut() {
            *header = ACTIVE_FRAME | depth;
        } else if sf.buf.try_reserve_exact(1).is_ok() {
            sf.buf.push(ACTIVE_FRAME | depth);
        } else {
            if !prefix.is_empty() {
                sf.buf = prefix;
                if let Some((base, _)) = saved_key {
                    sf.buf.truncate(base);
                }
            }
            return FarProbe::Skip;
        }
        FarProbe::Miss(Self {
            parent,
            prefix,
            spill,
            saved_key,
        })
    }

    fn restore(self, sf: &mut SoftFar) -> (bool, Option<(usize, u32)>) {
        let clean = sf.buf.first().is_some_and(|word| word & INVALIDATED == 0);
        if let Some(parent) = self.parent
            && self.spill.is_some()
            && clean
            && let Some(header) = sf.buf.first_mut()
        {
            *header = parent;
            return (true, None);
        }
        sf.buf.clear();
        if let Some(parent) = self.parent {
            sf.buf
                .push(if clean { parent } else { parent | INVALIDATED });
            (clean, None)
        } else if !self.prefix.is_empty() {
            sf.buf = self.prefix;
            (clean, self.saved_key)
        } else {
            (clean, None)
        }
    }
}

const fn far_tables(recall: &mut Recall, deep: bool) -> (&mut SoftFar, &SoftFar) {
    if deep {
        (&mut recall.soft_deep, &recall.soft_far)
    } else {
        (&mut recall.soft_far, &recall.soft_deep)
    }
}

enum Memo {
    Skip,
    Closed(TermId, Option<u64>),
    Soft(Key),
    ChainRoot,
    Chain(TermId, u32),
    Far {
        deep: bool,
        frame: FarFrame,
        key: FarKey,
    },
}

enum Probe {
    Hit(Val),
    Miss(Memo),
}

const CHAIN_SLOTS: usize = 64;
const CHAIN_TAG: u32 = 1 << 31;

impl ChainEntry {
    fn new(heap: &Heap<'_>, term: TermId, scope: &Scope, chain: u32) -> Self {
        let info = heap.terms.get(term);
        let mut near = [0; 31];
        let mut mask = info.mask & !FAR_BIT;
        for word in &mut near {
            if mask == 0 {
                break;
            }
            *word = heap.peek(scope, mask.trailing_zeros()).0;
            mask &= mask.wrapping_sub(1);
        }
        Self {
            tagged: term.0 | CHAIN_TAG,
            root: if info.params() == 0 { 0 } else { scope.root() },
            near,
            chain,
            value: Val::NONE,
        }
    }

    fn matches(&self, key: &Self, heap: &Heap<'_>, range: u32) -> bool {
        let far = index(range.saturating_sub(NEAR_VARS));
        self.tagged == key.tagged
            && self.root == key.root
            && self.near == key.near
            && (self.chain == key.chain
                || heap
                    .chain_values(self.chain)
                    .take(far)
                    .eq(heap.chain_values(key.chain).take(far)))
    }
}

impl ChainTable {
    fn store(&mut self, entry: ChainEntry) {
        if self.entries.len() < self.entries.capacity().min(CHAIN_SLOTS) {
            self.entries.push(entry);
            return;
        }
        let at = index(hash1(pair(entry.tagged, entry.chain))) & CHAIN_SLOTS.wrapping_sub(1);
        if let Some(slot) = self.entries.get_mut(at) {
            *slot = entry;
        }
    }
}

fn probe_chain(
    heap: &Heap<'_>,
    recall: &mut Recall,
    term: TermId,
    scope: &Scope,
    range: u32,
) -> Res<Probe> {
    let Some(chain) = heap.eval_chain(term, scope, range)? else {
        return Ok(Probe::Miss(Memo::Skip));
    };
    let table = &mut recall.soft_chain;
    if table.tables_size() == 0 {
        return Ok(Probe::Miss(
            if table.entries.try_reserve_exact(CHAIN_SLOTS).is_ok() {
                Memo::ChainRoot
            } else {
                Memo::Skip
            },
        ));
    }
    let key = ChainEntry::new(heap, term, scope, chain);
    Ok(table
        .entries
        .iter()
        .rev()
        .find(|e| e.matches(&key, heap, range))
        .map_or(Probe::Miss(Memo::Chain(term, chain)), |entry| {
            Probe::Hit(entry.value)
        }))
}

#[inline(never)]
fn probe_far(core: &mut Core<'_>, term: TermId, scope: &Scope) -> Res<Probe> {
    let info = *core.heap.terms.get(term);
    let range = core.heap.terms.range(term, &info);
    if range > DEEP_MAX_RANGE {
        if core.meter_frames() {
            return Ok(Probe::Miss(Memo::Skip));
        }
        return probe_chain(&core.heap, &mut core.caches.recall, term, scope, range);
    }
    let (heap, recall) = (&mut core.heap, &mut core.caches.recall);
    heap.check_usable(term, scope)?;
    let Some(needed) = needed_far_key(&info, range) else {
        return Ok(Probe::Miss(Memo::Skip));
    };
    let deep = range > FAR_MAX_RANGE || needed > FAR_MAX_KEY;
    let evictions = recall.evictions;
    let (sf, other) = far_tables(recall, deep);
    let base = sf.buf.len();
    if needed > DEEP_MAX_KEY || base.saturating_add(needed) > sf.buf_cap() {
        return Ok(Probe::Miss(Memo::Skip));
    }
    let key = FarKey {
        first: if info.uses_far() {
            term
        } else {
            heap.terms.first_copy(term, &info)
        },
        root: if info.params() == 0 { 0 } else { scope.root() },
        near: info.mask & !FAR_BIT,
        far_end: if info.uses_far() { range } else { 0 },
        needed,
    };
    Ok(
        match FarFrame::probe(sf, other, &key, heap, scope, evictions) {
            FarProbe::Hit(value) => Probe::Hit(value),
            FarProbe::Skip => Probe::Miss(Memo::Skip),
            FarProbe::Miss(frame) => Probe::Miss(Memo::Far { deep, frame, key }),
        },
    )
}

fn finish_far(
    core: &mut Core<'_>,
    scope: &Scope,
    result: Res<Val>,
    deep: bool,
    frame: FarFrame,
    key: &FarKey,
) -> Res<Val> {
    let (on, pending) = (core.caches.enabled(7), core.caches.pending.is_some());
    let (heap, recall) = (&core.heap, &mut core.caches.recall);
    let evictions = recall.evictions;
    let (sf, _) = far_tables(recall, deep);
    let spill = frame.spill;
    let (clean, saved_key) = frame.restore(sf);
    if let Some(stamp) = spill {
        if clean
            && stamp.evictions == evictions
            && on
            && let Ok(value) = result
        {
            stamp.save(&mut sf.buf, value, key, heap, scope);
        } else {
            sf.buf.truncate(1);
        }
        return result;
    }
    let value = match result {
        Ok(v) => v,
        Err(err) => {
            if let Some((base, _)) = saved_key {
                sf.buf.truncate(base);
            }
            return Err(err);
        }
    };
    if !on {
        if let Some((base, _)) = saved_key {
            sf.buf.truncate(base);
        }
        return Ok(value);
    }
    let (base, hash) = if let Some((base, hash)) = saved_key {
        (base, hash)
    } else {
        let base = sf.buf.len();
        let Some(hash) = key.fill_fallible(heap, scope, &mut sf.buf) else {
            return Ok(value);
        };
        (base, hash)
    };
    let evicted = store_far(sf, (base, sf.buf.len()), hash, value, pending);
    let refused = pending
        && sf
            .buf
            .get(base..)
            .is_none_or(|key| sf.find(key, hash) != value);
    sf.buf.truncate(base);
    if (evicted && deep) || refused {
        invalidate_spill(&mut recall.soft_far);
        invalidate_spill(&mut recall.soft_deep);
    }
    if evicted && !deep {
        recall.evictions = recall.evictions.wrapping_add(1);
    }
    Ok(value)
}

pub(super) fn eval_far_app(
    core: &mut Core<'_>,
    term: TermId,
    f: TermId,
    x: TermId,
    scope: &Scope,
) -> Res<Val> {
    let memo = match probe_far(core, term, scope)? {
        Probe::Hit(value) => {
            hit(Event::EvalSharedHit);
            #[cfg(feature = "verify-caches")]
            core.audit(Site::RecallValue, &Claim::Value(term, scope, value));
            return Ok(value);
        }
        Probe::Miss(memo) => memo,
    };
    let result = core.eval_app(f, x, scope);
    memo.finish(core, scope, result)
}

fn probe(core: &mut Core<'_>, term: TermId, scope: &Scope) -> Res<Probe> {
    if !eligible(core, term) {
        return Ok(Probe::Miss(Memo::Skip));
    }
    hit(Event::EvalShared);
    if !fits_inline(&core.heap, term, core.heap.terms.get(term)) {
        return probe_far(core, term, scope);
    }
    let (heap, recall) = (&mut core.heap, &mut core.caches.recall);
    let mut key = Key::EMPTY;
    match heap.key(term, scope, &mut key) {
        Ok(()) => {}
        Err(err) if err == Code::from(Fail::Nodes) => return Ok(Probe::Miss(Memo::Skip)),
        Err(err) => return Err(err),
    }
    let known = recall.find_soft(&key);
    Ok(if known == Val::NONE {
        Probe::Miss(Memo::Soft(key))
    } else {
        Probe::Hit(known)
    })
}

impl Memo {
    fn finish(self, core: &mut Core<'_>, scope: &Scope, result: Res<Val>) -> Res<Val> {
        match self {
            Self::Far { deep, frame, key } => {
                return finish_far(core, scope, result, deep, frame, &key);
            }
            Self::ChainRoot => core.caches.recall.soft_chain.entries = Vec::new(),
            Self::Chain(term, chain) if core.caches.enabled(7) && !core.meter_frames() => {
                let value = result?;
                let mut entry = ChainEntry::new(&core.heap, term, scope, chain);
                entry.value = value;
                core.caches.recall.soft_chain.store(entry);
            }
            Self::Closed(term, key) => core.store_closed(term, key, result?),
            Self::Soft(key) if core.caches.enabled(7) => {
                core.caches
                    .recall
                    .store_soft(&key, result?, core.caches.pending.is_some());
            }
            _ => {}
        }
        result
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Entry {
    Charged,
    Codomain,
    Child,
}

enum Action {
    Bind(TermId, usize),
    Body(Scope, usize),
    Project(NameId, u32),
}

struct Frame {
    action: Action,
    memo: Memo,
    entry: Entry,
}

struct Work {
    frames: Vec<Frame>,
    limit: usize,
    meter_children: bool,
}

impl Work {
    const fn needs_depth(&self, entry: Entry) -> bool {
        self.meter_children || !matches!(entry, Entry::Child)
    }

    fn enter(&mut self, core: &mut Core<'_>, entry: Entry) -> Res<()> {
        if self.needs_depth(entry) {
            core.enter()?;
        }
        let remaining = self.limit.saturating_sub(self.frames.len());
        let grow = self.frames.len().max(1).min(remaining);
        if remaining == 0
            || (self.frames.len() == self.frames.capacity()
                && self.frames.try_reserve_exact(grow).is_err())
        {
            self.leave(core, entry);
            return Err(Fail::Nodes.into());
        }
        Ok(())
    }

    const fn leave(&self, core: &mut Core<'_>, entry: Entry) {
        if self.needs_depth(entry) {
            core.leave();
        }
    }

    fn eval_application(&mut self, core: &mut Core<'_>, term: TermId, scope: &Scope) -> Res<Val> {
        let outer = core.outer_eval_frames;
        let live = self.frames.len();
        if self.frames.capacity() > live.saturating_mul(2) {
            try_shrink_to_fit(&mut self.frames);
        }
        core.outer_eval_frames = outer.checked_add(live).ok_or(Fail::Nodes)?;
        let result = core.eval(term, scope);
        core.outer_eval_frames = outer;
        result
    }

    fn descend(
        &mut self,
        core: &mut Core<'_>,
        scope: &Scope,
        mut term: TermId,
        mut entry: Entry,
    ) -> Res<Val> {
        loop {
            let (action, child) = match core.node(term) {
                Node::Let(_, value, body) => (Action::Bind(body, core.heap.vars_len()), value),
                Node::Proj { name, idx, value } => (Action::Project(name, idx), value),
                Node::App(..) => return self.eval_application(core, term, scope),
                _ => return core.eval(term, scope),
            };
            let memo = if entry != Entry::Charged && core.heap.terms.get(term).closed() {
                let key = core.rooted_key(term, scope);
                let known = match key {
                    Some(k) => core
                        .caches
                        .rooted
                        .get(k)
                        .map_or(Val::NONE, |v| Val(split(v).1)),
                    None => core.fixed.get(term),
                };
                if known != Val::NONE {
                    return Ok(known);
                }
                core.charge_node(term)?;
                Memo::Closed(term, key)
            } else {
                if entry != Entry::Charged {
                    core.charge_node(term)?;
                }
                match probe(core, term, scope)? {
                    Probe::Hit(value) => {
                        hit(Event::EvalSharedHit);
                        #[cfg(feature = "verify-caches")]
                        core.audit(Site::RecallValue, &Claim::Value(term, scope, value));
                        return Ok(value);
                    }
                    Probe::Miss(memo) => memo,
                }
            };
            if let Err(err) = self.enter(core, entry) {
                return memo.finish(core, scope, Err(err));
            }
            self.frames.push(Frame {
                action,
                memo,
                entry,
            });
            term = child;
            entry = Entry::Child;
        }
    }
}

pub(super) fn spine(core: &mut Core<'_>, term: TermId, scope: &Scope, entry: Entry) -> Res<Val> {
    let mut work = Work {
        frames: Vec::new(),
        limit: index(core.limits.max_nodes).saturating_sub(core.outer_eval_frames),
        meter_children: core.meter_frames(),
    };
    let mut scope = *scope;
    let mut result = work.descend(core, &scope, term, entry);
    while let Some(Frame {
        action,
        memo,
        entry,
    }) = work.frames.pop()
    {
        match action {
            Action::Bind(body, base) => {
                match result.and_then(|value| core.heap.bind(&scope, value)) {
                    Ok(inner) => {
                        work.frames.push(Frame {
                            action: Action::Body(scope, base),
                            memo,
                            entry,
                        });
                        scope = inner;
                        let next = if entry == Entry::Codomain
                            && matches!(core.node(body), Node::Let(..))
                        {
                            Entry::Codomain
                        } else {
                            Entry::Child
                        };
                        result = work.descend(core, &scope, body, next);
                        continue;
                    }
                    Err(err) => {
                        core.heap.truncate_vars(base);
                        result = Err(err);
                    }
                }
            }
            Action::Body(outer, base) => {
                core.heap.truncate_vars(base);
                scope = outer;
            }
            Action::Project(name, idx) => {
                result = result.and_then(|value| core.heap.make(Cell::Proj { name, idx, value }));
            }
        }
        work.leave(core, entry);
        result = memo.finish(core, &scope, result);
    }
    result
}

#[cfg(test)]
mod tests {
    use alloc::vec::Vec;

    use super::{ACTIVE_FRAME, ENTRY_HEADER, FarKey, SPILL_HEADER, SPILL_WORDS, SpillStamp, Val};
    use crate::nbe::library::Library;
    use crate::nbe::model::script::LIMITS;
    use crate::nbe::state::Core;
    use crate::nbe::{Switches, Tables};

    fn exact_copy(src: &[u32]) -> Vec<u32> {
        let mut out = Vec::new();
        let _ = out.try_reserve_exact(src.len());
        out.extend_from_slice(src);
        out
    }

    const fn far_key(id: u32, root: u32, needed: usize) -> FarKey {
        FarKey {
            first: super::TermId(id),
            root,
            near: 0xfff,
            far_end: 0,
            needed,
        }
    }

    #[test]
    fn spill_stamp_save_preserves_state_on_reservation_failure() -> super::Res<()> {
        let tables = Tables::new(LIMITS, LIMITS.max_nodes);
        let library = Library::new(Vec::new());
        let mut core = Core::new(&tables, &library, LIMITS, Switches::ALL, true, None);
        let ty = core
            .heap
            .make(super::Cell::Sort(crate::level::LevelId(0)))?;
        let mut scope = super::Scope::empty();
        for level in 0_u32..12 {
            let local = core.heap.local(level, ty)?;
            scope = core.heap.bind(&scope, local)?;
        }
        let stamp = SpillStamp {
            live_words: 3,
            other_live_words: 0,
            evictions: 42,
        };
        let key_small = far_key(7, 11, 14);
        let mut buf = Vec::new();
        buf.push(ACTIVE_FRAME | 3);
        let before_empty = buf.clone();
        stamp.save_with(&mut buf, Val(99), &key_small, &core.heap, &scope, |_, _| {
            false
        });
        assert_eq!(buf, before_empty);
        assert_eq!(stamp.find(&buf, &key_small, &core.heap, &scope), Val::NONE);

        stamp.save(&mut buf, Val(99), &key_small, &core.heap, &scope);
        assert_eq!(stamp.find(&buf, &key_small, &core.heap, &scope), Val(99));

        let key_second = far_key(8, 12, 14);
        let mut buf_exact = exact_copy(&buf);
        assert_eq!(buf_exact.capacity(), buf.len());
        stamp.save_with(
            &mut buf_exact,
            Val(100),
            &key_second,
            &core.heap,
            &scope,
            |_, _| false,
        );
        assert_eq!(buf_exact, buf);
        assert_eq!(
            stamp.find(&buf_exact, &key_small, &core.heap, &scope),
            Val(99)
        );
        assert_eq!(
            stamp.find(&buf_exact, &key_second, &core.heap, &scope),
            Val::NONE
        );

        let stamp_fresh = SpillStamp {
            live_words: 4,
            other_live_words: 0,
            evictions: 43,
        };
        let mut key_split = far_key(8, 12, 13);
        key_split.near = 0xfff & !0b100;
        let mut buf_fresh = exact_copy(&buf);
        stamp_fresh.save_with(
            &mut buf_fresh,
            Val(101),
            &key_split,
            &core.heap,
            &scope,
            |_, _| false,
        );
        assert_eq!(buf_fresh, buf_exact);
        assert_eq!(
            stamp.find(&buf_fresh, &key_small, &core.heap, &scope),
            Val(99)
        );

        let key_overflow = far_key(
            9,
            13,
            SPILL_WORDS
                .saturating_add(SPILL_HEADER)
                .saturating_add(ENTRY_HEADER),
        );
        let mut buf_over_exact = exact_copy(&buf);
        stamp.save_with(
            &mut buf_over_exact,
            Val(102),
            &key_overflow,
            &core.heap,
            &scope,
            |_, _| false,
        );
        assert_eq!(buf_over_exact, buf);
        assert_eq!(
            stamp.find(&buf_over_exact, &key_small, &core.heap, &scope),
            Val(99)
        );
        Ok(())
    }
}
