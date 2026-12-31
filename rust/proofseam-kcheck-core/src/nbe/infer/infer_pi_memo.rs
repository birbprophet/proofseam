use alloc::boxed::Box;
use alloc::vec::Vec;
use core::sync::atomic::{AtomicU32, Ordering::Relaxed};

use super::super::fail::{Fail, Res};
use super::super::recall::{Key, Recall, WIDE};
use super::super::table::{hash1, index, pair, try_vec, try_vec_with};
use super::super::term::{Node, Term, TermId};
use super::super::value::{Cell, DEEP, Heap, Scope, Val};
use crate::level::{LevelArena, LevelId};

const CACHE_START: usize = 1 << 8;

fn try_boxed_slice_with(
    words: &[u32],
    reserve: impl FnOnce(&mut Vec<u32>, usize) -> bool,
) -> Option<Box<[u32]>> {
    let mut out = Vec::new();
    if !reserve(&mut out, words.len()) || out.capacity() != words.len() {
        return None;
    }
    out.extend_from_slice(words);
    Some(out.into_boxed_slice())
}

fn try_boxed_slice(words: &[u32]) -> Option<Box<[u32]>> {
    try_boxed_slice_with(words, |out, len| out.try_reserve_exact(len).is_ok())
}

#[cfg(test)]
fn try_filled_box_with(
    len: usize,
    fill: u32,
    reserve: impl FnOnce(&mut Vec<u32>, usize) -> bool,
) -> Option<Box<[u32]>> {
    let mut out = Vec::new();
    if !reserve(&mut out, len) || out.capacity() != len {
        return None;
    }
    out.resize(len, fill);
    Some(out.into_boxed_slice())
}
const CACHE_MOST: usize = 1 << 18;

#[derive(Clone, Copy, Debug)]
struct CacheEntry {
    epoch: u32,
    hash: u32,
    level: LevelId,
    used: u32,
    key: [u32; WIDE],
}

impl CacheEntry {
    const EMPTY: Self = Self {
        epoch: 0,
        hash: 0,
        level: LevelId(0),
        used: 0,
        key: [0; WIDE],
    };
}

const NEAR_VARS: u32 = 31;
const FAR_BIT: u32 = 1 << NEAR_VARS;
const FAR_MAX_RANGE: u32 = 4096;
const FAR_HEADER: usize = 3;
const CHUNK: usize = WIDE - 2;
const FAR_SLOTS: usize = 512;
const EMPTY_HINT: u16 = u16::MAX;
const FAR_PROBE: usize = 8;
const FAR_SCRATCH_WORDS: usize = 1 << 18;

#[derive(Clone, Debug)]
struct FarKey {
    target: Val,
    chain: u32,
    words: Box<[u32]>,
}

#[derive(Clone, Debug)]
struct FarEntry {
    key: FarKey,
    level: LevelId,
    pending: bool,
}

#[derive(Clone, Copy, Debug)]
struct Hints {
    by_val: u16,
    by_chain: u16,
}

impl Hints {
    const EMPTY: Self = Self {
        by_val: EMPTY_HINT,
        by_chain: EMPTY_HINT,
    };
}

#[derive(Clone, Copy, Debug)]
enum Stage {
    Empty,
    Parent(LevelId),
    Evicted,
}

#[derive(Clone, Debug)]
struct FarTable {
    slots: Vec<Option<FarEntry>>,
    hints: Vec<Hints>,
    words: usize,
    staged: Vec<u32>,
    stage: Stage,
}

impl FarTable {
    const fn new() -> Self {
        Self {
            slots: Vec::new(),
            hints: Vec::new(),
            words: 0,
            staged: Vec::new(),
            stage: Stage::Empty,
        }
    }

    fn stage_parent(&mut self, key: &FarKey, level: LevelId) {
        if matches!(self.stage, Stage::Evicted) {
            return;
        }
        let room = self.staged.capacity().saturating_sub(2);
        let words = if key.words.len() <= room {
            key.words.as_ref()
        } else if key.target != Val::NONE && room >= FAR_HEADER {
            let Some(header) = key.words.get(..FAR_HEADER) else {
                return;
            };
            header
        } else {
            return;
        };
        self.staged.clear();
        self.staged.extend_from_slice(words);
        self.staged.extend_from_slice(&[key.target.0, key.chain]);
        self.stage = Stage::Parent(level);
    }

    fn parent(&self) -> Option<(&[u32], Val, u32, LevelId)> {
        let Stage::Parent(level) = self.stage else {
            return None;
        };
        let (words, &[target, chain]) = self.staged.split_last_chunk()?;
        Some((words, Val(target), chain, level))
    }

    fn window(hash: u32) -> impl Iterator<Item = usize> {
        let home = index(hash);
        (0..FAR_PROBE).map(move |i| home.wrapping_add(i) & FAR_SLOTS.wrapping_sub(1))
    }

    #[inline]
    fn val_index(target: Val) -> usize {
        index(hash1(u64::from(target.0))) & FAR_SLOTS.wrapping_sub(1)
    }

    #[inline]
    fn find_by_val(&self, target: Val, term: TermId, root: u32, max_level: u32) -> Option<LevelId> {
        if target == Val::NONE {
            return None;
        }
        let raw = self.hints.get(Self::val_index(target))?.by_val;
        if raw == EMPTY_HINT {
            return None;
        }
        let entry = self.slots.get(usize::from(raw))?.as_ref()?;
        (entry.key.target == target
            && entry.key.words.first() == Some(&term.0)
            && entry.key.words.get(1) == Some(&root)
            && entry.key.words.get(2) == Some(&max_level))
        .then_some(entry.level)
    }

    fn find_chain(&self, chain: u32, prefix: &[u32], len: usize) -> Option<LevelId> {
        let hash = hash1(pair(chain, *prefix.first()?));
        Self::window(hash).find_map(|at| {
            let raw = self.hints.get(at)?.by_chain;
            let entry = self.slots.get(usize::from(raw))?.as_ref()?;
            (entry.key.chain == chain
                && entry.key.words.len() == len
                && entry.key.words.starts_with(prefix))
            .then_some(entry.level)
        })
    }

    fn find_slice(&self, hash: u32, words: &[u32]) -> Option<LevelId> {
        if self.slots.is_empty() {
            return None;
        }
        Self::window(hash).find_map(|at| {
            let entry = self.slots.get(at)?.as_ref()?;
            (entry.key.words.as_ref() == words).then_some(entry.level)
        })
    }

    fn note_hints(&mut self, target: Val, chain: u32, at: usize, pending: bool) {
        let Ok(raw) = u16::try_from(at) else {
            return;
        };
        if self.hints.is_empty() {
            if target == Val::NONE {
                return;
            }
            let Some(hints) = try_vec(FAR_SLOTS, Hints::EMPTY) else {
                return;
            };
            self.hints = hints;
        }
        let resident = |id: u16| self.slots.get(usize::from(id)).and_then(Option::as_ref);
        if target != Val::NONE
            && let Some(hint) = self.hints.get_mut(Self::val_index(target))
            && (!pending || resident(hint.by_val).is_none_or(|entry| entry.pending))
        {
            hint.by_val = raw;
        }
        if chain == 0 {
            return;
        }
        let Some(&term) = self.staged.first() else {
            return;
        };
        let mut victim = None;
        for pos in Self::window(hash1(pair(chain, term))) {
            let Some(hint) = self.hints.get_mut(pos) else {
                return;
            };
            let Some(entry) = resident(hint.by_chain) else {
                hint.by_chain = raw;
                return;
            };
            if hint.by_chain == raw {
                return;
            }
            if !pending || entry.pending {
                victim.get_or_insert(pos);
            }
        }
        if let Some(hint) = victim.and_then(|pos| self.hints.get_mut(pos)) {
            hint.by_chain = raw;
        }
    }

    fn publish(&mut self, key: &FarKey, hash: u32, level: LevelId, pending: bool) {
        if key.words.is_empty() || key.words.len() > index(FAR_MAX_RANGE).saturating_add(FAR_HEADER)
        {
            return;
        }
        if matches!(self.stage, Stage::Parent(_)) {
            self.stage = Stage::Empty;
        }
        self.staged.clear();
        for chunk in key.words.chunks(CHUNK) {
            if self.staged.try_reserve(chunk.len()).is_err() {
                self.staged.clear();
                return;
            }
            self.staged.extend_from_slice(chunk);
        }
        let (target, chain) = (key.target, key.chain);
        if self.find_slice(hash, &self.staged).is_some() {
            return;
        }
        if self.slots.is_empty() {
            let mut slots = Vec::new();
            if slots.try_reserve_exact(FAR_SLOTS).is_err() || slots.capacity() < FAR_SLOTS {
                return;
            }
            slots.resize(FAR_SLOTS, None);
            self.slots = slots;
        }
        let mut victim = None;
        let empty = Self::window(hash).find(|&at| {
            match self.slots.get(at) {
                Some(None) => return true,
                Some(Some(entry)) if !pending || entry.pending => {
                    victim.get_or_insert(at);
                }
                _ => {}
            }
            false
        });
        let Some(at) = empty.or(victim) else {
            return;
        };
        if let Some(slot) = self.slots.get_mut(at) {
            let Some(words) = try_boxed_slice(&self.staged) else {
                return;
            };
            let key = FarKey {
                target,
                chain,
                words,
            };
            self.words = self.words.saturating_add(key.words.len());
            if let Some(old) = slot.replace(FarEntry {
                key,
                level,
                pending,
            }) {
                self.stage = Stage::Evicted;
                self.words = self.words.saturating_sub(old.key.words.len());
            }
            self.note_hints(target, chain, at, pending);
        }
    }

    fn forget_noted(&mut self) {
        for slot in &mut self.slots {
            if slot.as_ref().is_some_and(|entry| entry.pending)
                && let Some(old) = slot.take()
            {
                self.words = self.words.saturating_sub(old.key.words.len());
            }
        }
    }

    const fn tables_size(&self) -> usize {
        self.slots
            .capacity()
            .saturating_add(self.hints.capacity().saturating_mul(2))
            .saturating_add(self.staged.capacity())
            .saturating_add(self.words)
    }

    fn clear(&mut self) {
        self.staged.clear();
        self.stage = Stage::Empty;
        if self.words != 0 {
            self.slots.fill(None);
            self.hints.fill(Hints::EMPTY);
            self.words = 0;
        }
    }
}

#[derive(Debug)]
struct Touches(AtomicU32);

impl Clone for Touches {
    fn clone(&self) -> Self {
        Self(AtomicU32::new(self.count()))
    }
}

impl Touches {
    fn count(&self) -> u32 {
        self.0.load(Relaxed)
    }

    fn note(&self) {
        self.0.store(self.count().saturating_add(1), Relaxed);
    }
}

#[derive(Clone, Debug)]
pub(in crate::nbe) struct InferPiCache {
    far: FarTable,
    inline_touches: Touches,
    far_domains: Touches,
    entries: Vec<CacheEntry>,
    stored: usize,
    noted: Vec<u32>,
    epoch: u32,
}

impl InferPiCache {
    pub(in crate::nbe) const fn new() -> Self {
        Self {
            far: FarTable::new(),
            inline_touches: Touches(AtomicU32::new(0)),
            far_domains: Touches(AtomicU32::new(0)),
            entries: Vec::new(),
            stored: 0,
            noted: Vec::new(),
            epoch: 1,
        }
    }

    pub(in crate::nbe) const fn size(&self) -> usize {
        self.entries
            .capacity()
            .saturating_add(self.far.tables_size())
    }

    #[cfg(test)]
    pub(in crate::nbe) fn held(&self) -> usize {
        self.entries
            .iter()
            .filter(|entry| entry.epoch == self.epoch)
            .count()
            .saturating_add(self.far.slots.iter().flatten().count())
            .saturating_add(usize::from(self.far.parent().is_some()))
    }

    #[inline]
    pub(in crate::nbe) fn find(&self, key: &Key) -> Option<LevelId> {
        let len = self.entries.len();
        if len == 0 || key.used == 0 || key.used > WIDE {
            return None;
        }
        let slot = index(key.hash) & len.wrapping_sub(1);
        let entry = self.entries.get(slot)?;
        let used = u32::try_from(key.used).ok()?;
        if entry.epoch != self.epoch || entry.hash != key.hash || entry.used != used {
            return None;
        }
        if entry.key.get(..key.used)? == key.words.get(..key.used)? {
            Some(entry.level)
        } else {
            None
        }
    }

    #[inline]
    pub(in crate::nbe) fn store(&mut self, key: &Key, level: LevelId, pending: bool) {
        let _ = self.store_with(
            key,
            level,
            pending,
            |buf, n| buf.try_reserve_exact(n).is_ok(),
            |buf, n| buf.try_reserve(n).is_ok(),
        );
    }

    #[inline]
    fn store_with(
        &mut self,
        key: &Key,
        level: LevelId,
        pending: bool,
        reserve_entries: impl FnOnce(&mut Vec<CacheEntry>, usize) -> bool,
        reserve_noted: impl FnOnce(&mut Vec<u32>, usize) -> bool,
    ) -> bool {
        if key.used == 0 || key.used > WIDE {
            return false;
        }
        let Ok(used) = u32::try_from(key.used) else {
            return false;
        };
        self.inline_touches.note();
        if self.stored >= self.entries.len() && self.entries.len() < CACHE_MOST {
            if pending
                && self.noted.capacity() == 0
                && (!reserve_noted(&mut self.noted, 1) || self.noted.capacity() == 0)
            {
                return false;
            }
            if !self.grow_with(reserve_entries) {
                return false;
            }
        } else if pending
            && self.noted.len() == self.noted.capacity()
            && (!reserve_noted(&mut self.noted, 1) || self.noted.len() == self.noted.capacity())
        {
            return false;
        }
        let len = self.entries.len();
        if len == 0 {
            return false;
        }
        let slot = index(key.hash) & len.wrapping_sub(1);
        let Some(entry) = self.entries.get_mut(slot) else {
            return false;
        };
        if entry.epoch != self.epoch {
            self.stored = self.stored.saturating_add(1);
        }
        *entry = CacheEntry {
            epoch: self.epoch,
            hash: key.hash,
            level,
            used,
            key: key.words,
        };
        if pending
            && self.noted.len() < self.noted.capacity()
            && let Ok(at) = u32::try_from(slot)
        {
            self.noted.push(at);
        }
        true
    }

    #[cold]
    fn grow_with(
        &mut self,
        reserve_entries: impl FnOnce(&mut Vec<CacheEntry>, usize) -> bool,
    ) -> bool {
        let next = self
            .entries
            .len()
            .wrapping_mul(2)
            .clamp(CACHE_START, CACHE_MOST);
        if next <= self.entries.len() {
            return false;
        }
        let Some(fresh) = try_vec_with(next, CacheEntry::EMPTY, reserve_entries) else {
            return false;
        };
        self.forget_inline();
        let old = core::mem::replace(&mut self.entries, fresh);
        let mask = next.wrapping_sub(1);
        let mut live = 0_usize;
        for entry in old {
            if entry.epoch != self.epoch {
                continue;
            }
            let slot = index(entry.hash) & mask;
            if let Some(dst) = self.entries.get_mut(slot) {
                if dst.epoch != self.epoch {
                    live = live.saturating_add(1);
                }
                *dst = entry;
            }
        }
        self.stored = live;
        true
    }

    pub(in crate::nbe) fn forget_noted(&mut self) {
        self.far.forget_noted();
        self.forget_inline();
    }

    fn forget_inline(&mut self) {
        for slot in self.noted.drain(..) {
            if let Some(entry) = self.entries.get_mut(index(slot)) {
                if entry.epoch == self.epoch {
                    self.stored = self.stored.saturating_sub(1);
                }
                entry.epoch = 0;
            }
        }
    }

    pub(in crate::nbe) fn clear(&mut self) {
        self.inline_touches.0.store(0, Relaxed);
        self.far_domains.0.store(0, Relaxed);
        self.far.clear();
        self.noted.clear();
        if self.stored == 0 {
            return;
        }
        self.stored = 0;
        if let Some(next) = self.epoch.checked_add(1) {
            self.epoch = next;
        } else {
            self.entries.fill(CacheEntry::EMPTY);
            self.epoch = 1;
        }
    }
}

pub(super) enum Step {
    Hit(LevelId),
    Tail(Val),
}

enum Target {
    Walk(Val, TermId, bool),
    Open,
}

enum PiKey {
    Inline(Key),
    Far(FarKey, u32, u32, u32),
}

enum Probe {
    Skip,
    Hit(LevelId),
    Miss(PiKey),
}

pub(super) struct Missed {
    keys: Vec<(usize, PiKey)>,
    words: usize,
    buf: Vec<u32>,
}

impl Missed {
    pub(super) const fn new() -> Self {
        Self {
            keys: Vec::new(),
            words: 0,
            buf: Vec::new(),
        }
    }
}

pub(super) trait Host<'a> {
    fn parts(&mut self) -> (&mut Heap<'a>, &Recall, &InferPiCache);
    fn tick(&mut self) -> Res<()>;
    fn eval(&mut self, term: TermId, scope: &Scope) -> Res<Val>;
    fn infer(&mut self, at: Val) -> Res<Val>;
    fn domain(&mut self, at: Val) -> Res<Val>;
    fn codomain(&mut self, at: Val, arg: Val) -> Res<Val>;
    fn open_with(&mut self, near: &[Val], ty: Val) -> Res<Val>;
    fn side_type(&self, at: Val) -> Val;
    fn side_body(&self, lam: Val) -> Val;
    fn sort(&mut self, level: LevelId) -> Res<Val>;
    fn sort_of(&mut self, at: Val) -> Res<LevelId>;
    fn levels_mut(&mut self) -> &mut LevelArena;
    fn cache_pi_level(&mut self, key: &Key, level: LevelId);
    fn memo_on(&self) -> bool;
}

fn captures(info: &Term) -> impl Iterator<Item = u32> {
    let mut mask = info.mask & !FAR_BIT;
    core::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let bit = mask.trailing_zeros();
        mask &= mask.wrapping_sub(1);
        Some(bit)
    })
}

#[inline]
pub(super) fn mix(state: u64, value: u32) -> u64 {
    (state.rotate_left(29) ^ u64::from(value)).wrapping_mul(0x9e37_79b9_7f4a_7c15)
}

fn inline(info: &Term) -> bool {
    !info.uses_far() && index(info.mask.count_ones()) <= WIDE.saturating_sub(2)
}

fn fill_far_buf(
    buf: &mut Vec<u32>,
    heap: &Heap<'_>,
    scope: &Scope,
    prefix: &[u32],
    (chain, range, len): (Option<u32>, u32, usize),
    mut state: u64,
) -> Option<u32> {
    buf.clear();
    if buf.capacity() < len && (buf.try_reserve_exact(len).is_err() || buf.capacity() < len) {
        return None;
    }
    buf.extend_from_slice(prefix);
    let count = len.saturating_sub(prefix.len());
    let mut push = |value: Val| {
        buf.push(value.0);
        state = mix(state, value.0);
    };
    if let Some(id) = chain {
        heap.chain_values(id).take(count).for_each(push);
    } else {
        for idx in NEAR_VARS..range {
            push(heap.peek(scope, idx));
        }
    }
    (buf.len() == len).then(|| hash1(state))
}

fn probe_far(
    (heap, pi_cache): (&Heap<'_>, &InferPiCache),
    target: Val,
    term: TermId,
    info: &Term,
    scope: &Scope,
    max_level: u32,
    missed: &mut Missed,
) -> Probe {
    let root = scope.root();
    let mut state = pair(term.0, root);
    let near = index((info.mask & !FAR_BIT).count_ones());
    let range = heap.terms.range(term, info);
    let len = near
        .saturating_add(index(range.saturating_sub(NEAR_VARS)))
        .saturating_add(FAR_HEADER);
    if range > FAR_MAX_RANGE || missed.words.saturating_add(len) > FAR_SCRATCH_WORDS {
        return Probe::Skip;
    }
    let parent = pi_cache
        .far
        .parent()
        .filter(|_| pi_cache.inline_touches.count() == 0);
    if let Some((words, cached, _, level)) = parent
        && target != Val::NONE
        && target == cached
        && words.starts_with(&[term.0, root, max_level])
    {
        pi_cache.far_domains.note();
        return Probe::Hit(level);
    }
    if let Some(level) = pi_cache.far.find_by_val(target, term, root, max_level) {
        return Probe::Hit(level);
    }
    let mut prefix = [0; FAR_HEADER + 31];
    let [id, env, level, rest @ ..] = &mut prefix;
    (*id, *env, *level) = (term.0, root, max_level);
    for (word, idx) in rest.iter_mut().zip(captures(info)) {
        *word = heap.peek(scope, idx).0;
        state = mix(state, *word);
    }
    let Some(prefix) = prefix.get(..FAR_HEADER.saturating_add(near)) else {
        return Probe::Skip;
    };
    let chain = if range > DEEP {
        heap.far_chain(scope, range)
    } else {
        None
    };
    if let Some((words, _, id, level)) = parent
        && chain == Some(id)
        && words.len() == len
        && words.starts_with(prefix)
    {
        pi_cache.far_domains.note();
        return Probe::Hit(level);
    }
    if let Some(id) = chain
        && let Some(level) = pi_cache.far.find_chain(id, prefix, len)
    {
        return Probe::Hit(level);
    }
    let buf = &mut missed.buf;
    let Some(hash) = fill_far_buf(buf, heap, scope, prefix, (chain, range, len), state) else {
        return Probe::Skip;
    };
    if let Some((words, _, _, level)) = parent
        && words == buf
    {
        pi_cache.far_domains.note();
        return Probe::Hit(level);
    }
    if let Some(level) = pi_cache.far.find_slice(hash, buf) {
        return Probe::Hit(level);
    }
    let touches = pi_cache.inline_touches.count();
    let domains = pi_cache.far_domains.count();
    if touches == u32::MAX || domains == u32::MAX {
        return Probe::Skip;
    }
    let Some(words) = try_boxed_slice(buf) else {
        return Probe::Skip;
    };
    missed.words = missed.words.saturating_add(len);
    Probe::Miss(PiKey::Far(
        FarKey {
            target,
            chain: chain.unwrap_or(0),
            words,
        },
        hash,
        touches,
        domains,
    ))
}

fn probe(
    (heap, recall, pi_cache): (&Heap<'_>, &Recall, &InferPiCache),
    target: Val,
    term: TermId,
    info: &Term,
    scope: &Scope,
    max_level: u32,
    missed: &mut Missed,
) -> Probe {
    if !inline(info) {
        return probe_far(
            (heap, pi_cache),
            target,
            term,
            info,
            scope,
            max_level,
            missed,
        );
    }
    let root = if info.params() == 0 { 0 } else { scope.root() };
    let mut state = pair(term.0, root);
    let near = index(info.mask.count_ones());
    pi_cache.inline_touches.note();
    let mut key = Key::EMPTY;
    let [first, env, rest @ ..] = &mut key.words;
    *first = term.0.wrapping_add(1);
    *env = root;
    for (word, idx) in rest.iter_mut().zip(captures(info)) {
        *word = heap.peek(scope, idx).0;
        state = mix(state, *word);
    }
    key.used = near.saturating_add(2);
    key.hash = hash1(state);
    if let Some(level) = pi_cache.find(&key) {
        return Probe::Hit(level);
    }
    let known = recall.find(&key).ty;
    if known != Val::NONE {
        return heap.cell_sort(known).map_or(Probe::Skip, Probe::Hit);
    }
    Probe::Miss(PiKey::Inline(key))
}

fn cache_far(host: &mut super::Core<'_>, key: &FarKey, hash: u32, level: LevelId) {
    if host.memo_on() {
        let pending = host.caches.pending.is_some();
        host.caches.infer_pi.far.publish(key, hash, level, pending);
    }
}

pub(super) fn run(host: &mut super::Core<'_>, at: Val) -> Res<Val> {
    let memo_on = host.memo_on();
    let (sort, folded) = infer_sort(host, at, memo_on)?;
    if !memo_on {
        return Ok(sort);
    }
    for (tail_level, key) in folded.ready {
        match key {
            PiKey::Inline(key) => host.cache_pi_level(&key, tail_level),
            PiKey::Far(key, hash, before, domains) => {
                let cache = &mut host.caches.infer_pi;
                if cache.inline_touches.count() != before || cache.far_domains.count() == u32::MAX {
                    continue;
                }
                if cache.far_domains.count() == domains {
                    cache_far(host, &key, hash, tail_level);
                } else if before == 0 && host.caches.pending.is_none() {
                    cache.far.stage_parent(&key, tail_level);
                }
            }
        }
    }
    Ok(sort)
}

fn infer_sort<'a>(host: &mut impl Host<'a>, at: Val, memo_on: bool) -> Res<(Val, Folded)> {
    let (mut at, mut domains, mut missed) = (at, Vec::new(), Missed::new());
    let mut tail = None;
    loop {
        let cell = host.parts().0.cell(at);
        let target = match cell {
            Cell::Pi { term, .. } => Target::Walk(at, term, true),
            Cell::PiOf(lam) => {
                if host.side_body(lam) == Val::NONE
                    && let Cell::Lam { term, .. } = host.parts().0.cell(lam)
                {
                    Target::Walk(lam, term, false)
                } else {
                    Target::Open
                }
            }
            _ => break,
        };
        if memo_on && !domains.is_empty() {
            let known = host.side_type(at);
            if let Some(level) = known.some().and_then(|v| host.parts().0.cell_sort(v)) {
                tail = Some(level);
                break;
            }
        }
        match target {
            Target::Open => {
                let domain = host.domain(at)?;
                domains.push(host.sort_of(domain)?);
                let local = host.open_with(&[at], domain)?;
                at = host.codomain(at, local)?;
            }
            Target::Walk(target, term, is_pi) => {
                match walk(
                    host,
                    target,
                    term,
                    is_pi,
                    memo_on,
                    &mut domains,
                    &mut missed,
                )? {
                    Step::Hit(level) => {
                        tail = Some(level);
                        break;
                    }
                    Step::Tail(next) => at = if is_pi { next } else { host.infer(next)? },
                }
            }
        }
    }
    let tail = match tail {
        Some(level) => level,
        None => host.sort_of(at)?,
    };
    let folded = fold(host.levels_mut(), &domains, tail, &mut missed)?;
    let sort = host.sort(folded.level)?;
    Ok((sort, folded))
}

pub(super) fn walk<'a>(
    host: &mut impl Host<'a>,
    target: Val,
    term: TermId,
    is_pi: bool,
    memo_on: bool,
    domains: &mut Vec<LevelId>,
    missed: &mut Missed,
) -> Res<Step> {
    let vars = host.parts().0.vars_len();
    let result = walk_inner(host, target, term, is_pi, memo_on, domains, missed);
    host.parts().0.truncate_vars(vars);
    result
}

fn walk_inner<'a>(
    host: &mut impl Host<'a>,
    target: Val,
    term: TermId,
    is_pi: bool,
    memo_on: bool,
    domains: &mut Vec<LevelId>,
    missed: &mut Missed,
) -> Res<Step> {
    let (mut frame, mut body, outer) = {
        let heap = host.parts().0;
        (heap.frame(target)?, term, heap.level(target))
    };
    let (mut max_level, mut first) = (outer, true);
    loop {
        let node = host.parts().0.terms.node(body);
        let (ty, inner) = match node {
            Node::Pi(ty, inner) if is_pi => (ty, inner),
            Node::Lam(ty, inner) if !is_pi => (ty, inner),
            _ => break,
        };
        if is_pi && memo_on {
            let (heap, recall, pi_cache) = host.parts();
            let info = *heap.terms.get(body);
            if heap.terms.shared(body, &info) {
                let first_term = if inline(&info) {
                    heap.terms.first_copy(body, &info)
                } else {
                    body
                };
                let probe_target = if first { target } else { Val::NONE };
                match probe(
                    (heap, recall, pi_cache),
                    probe_target,
                    first_term,
                    &info,
                    frame.scope(),
                    max_level,
                    missed,
                ) {
                    Probe::Hit(level) => return Ok(Step::Hit(level)),
                    Probe::Miss(key) => {
                        if missed.keys.len() < missed.keys.capacity()
                            || missed.keys.try_reserve(1).is_ok()
                        {
                            missed.keys.push((domains.len(), key));
                        }
                    }
                    Probe::Skip => {}
                }
            }
        }
        let domain = host.eval(ty, frame.scope())?;
        if memo_on {
            let (heap, _, cache) = host.parts();
            match heap.cell(domain) {
                Cell::Pi { term, .. } if !inline(heap.terms.get(term)) => cache.far_domains.note(),
                Cell::Pi { .. } | Cell::PiOf(_) => cache.inline_touches.note(),
                _ => {}
            }
        }
        domains.push(host.sort_of(domain)?);
        let heap = host.parts().0;
        let info = heap.terms.get(body);
        let range = heap.terms.range(body, info);
        let base = if first {
            outer
        } else if range > DEEP {
            max_level.max(heap.terms.level(body))
        } else {
            heap.reach(body, frame.scope())?
        };
        first = false;
        let fresh = base.max(heap.level(domain));
        let next_level = fresh.checked_add(1).ok_or(Fail::Nodes)?;
        let local = if heap.terms.get(inner).uses_bound() {
            heap.local(fresh, domain)?
        } else {
            Val::NONE
        };
        max_level = max_level.max(next_level);
        heap.grow(&mut frame, local)?;
        body = inner;
        let next_node = heap.terms.node(body);
        let more = matches!(
            (is_pi, next_node),
            (true, Node::Pi(..)) | (false, Node::Lam(..))
        );
        if more {
            host.tick()?;
            if !is_pi {
                host.tick()?;
            }
        }
    }
    host.eval(body, frame.scope()).map(Step::Tail)
}

pub(super) struct Folded {
    pub(super) level: LevelId,
    ready: Vec<(LevelId, PiKey)>,
}

pub(super) fn fold(
    levels: &mut LevelArena,
    domains: &[LevelId],
    tail: LevelId,
    missed: &mut Missed,
) -> Res<Folded> {
    let mut level = tail;
    let mut ready = Vec::new();
    let keep = !missed.keys.is_empty()
        && ready.try_reserve_exact(missed.keys.len()).is_ok()
        && ready.capacity() >= missed.keys.len();
    for (idx, &dom_level) in domains.iter().enumerate().rev() {
        level = levels.mk_imax(dom_level, level).ok_or(Fail::Nodes)?;
        if keep
            && missed.keys.last().is_some_and(|&(at, _)| at == idx)
            && let Some((_, key)) = missed.keys.pop()
        {
            ready.push((level, key));
        }
    }
    Ok(Folded { level, ready })
}

#[cfg(test)]
mod tests {
    use alloc::boxed::Box;
    use alloc::collections::BTreeMap;
    use alloc::vec::Vec;

    use super::{
        Fail, FarEntry, FarKey, Hints, InferPiCache, LevelId, Missed, NEAR_VARS, Node, Probe, Res,
        Val, cache_far, index, probe_far, try_filled_box_with,
    };
    use crate::nbe::library::Library;
    use crate::nbe::model::script::LIMITS;
    use crate::nbe::state::Core;
    use crate::nbe::value::Shape;
    use crate::nbe::{Switches, Tables};

    fn baseline_staging(words: &[u32]) -> usize {
        let mut staged = Vec::new();
        for chunk in words.chunks(14) {
            staged.extend_from_slice(chunk);
        }
        staged.capacity()
    }

    #[test]
    fn far_storage_fits_the_original_chunk_envelope() -> Res<()> {
        assert!(size_of::<Option<FarEntry>>() <= size_of::<(Box<[u32]>, [u32; 3], bool)>());
        assert_eq!(size_of::<Hints>(), size_of::<[u16; 2]>());
        let tables = Tables::new(LIMITS, LIMITS.max_nodes);
        let library = Library::new(Vec::new());
        let mut core = Core::new(&tables, &library, LIMITS, Switches::ALL, true, None);
        for range in 32_usize..=4096 {
            let len = range.saturating_sub(27);
            let words = try_filled_box_with(len, 1, |v, n| v.try_reserve_exact(n).is_ok())
                .ok_or(Fail::Nodes)?;
            let key = FarKey {
                target: Val(1),
                chain: u32::from(range > 128),
                words,
            };
            let baseline = 1536_usize
                .saturating_add(baseline_staging(&key.words))
                .saturating_add(len);
            core.caches.infer_pi = InferPiCache::new();
            cache_far(&mut core, &key, 0, LevelId(1));
            let cache = &core.caches.infer_pi;
            assert_eq!(cache.held(), 1);
            assert!(cache.size() <= baseline, "range {range}");
            if range == 135 {
                assert!(cache.size() <= 1756);
            }
            if range == 4096 {
                assert!(cache.size() <= 12773);
            }
        }
        Ok(())
    }

    #[test]
    fn colliding_hints_keep_exact_keys_and_fixed_storage() -> Res<()> {
        let tables = Tables::new(LIMITS, LIMITS.max_nodes);
        let library = Library::new(Vec::new());
        let mut core = Core::new(&tables, &library, LIMITS, Switches::ALL, true, None);
        for len in [108, 4069] {
            core.caches.infer_pi = InferPiCache::new();
            let words = try_filled_box_with(len, 1, |v, n| v.try_reserve_exact(n).is_ok())
                .ok_or(Fail::Nodes)?;
            let mut key = FarKey {
                target: Val::NONE,
                chain: 1,
                words,
            };
            let base = 512_usize.saturating_add(baseline_staging(&key.words));
            cache_far(&mut core, &key, 0, LevelId(0));
            assert_eq!(core.caches.infer_pi.size(), base.saturating_add(len));
            core.caches.infer_pi.clear();
            let fixed = base.saturating_add(1024);
            core.caches.begin_pending();
            key.target = Val(1);
            cache_far(&mut core, &key, 0, LevelId(1));
            assert_eq!(core.caches.infer_pi.size(), fixed.saturating_add(len));
            assert_eq!(
                core.caches.infer_pi.far.find_chain(1, &[1, 1, 1], len),
                Some(LevelId(1))
            );
            core.caches.end_pending();
            assert_eq!(core.caches.infer_pi.size(), fixed);
            assert_eq!(
                core.caches.infer_pi.far.find_chain(1, &[1, 1, 1], len),
                None
            );
            for pass in 0..=2_u32 {
                if pass == 1 {
                    core.caches.begin_pending();
                }
                for hash in 0..512_u32 {
                    let id = pass.wrapping_mul(512).wrapping_add(hash).wrapping_add(2);
                    key.target = Val(id);
                    *key.words.get_mut(2).ok_or(Fail::Invalid)? = id;
                    cache_far(&mut core, &key, hash, LevelId(id));
                    let cache = &core.caches.infer_pi;
                    let expected = if pass == 0 {
                        index(hash).saturating_add(1)
                    } else {
                        512
                    };
                    assert_eq!(cache.held(), expected);
                    assert_eq!(
                        cache.size(),
                        fixed.saturating_add(expected.saturating_mul(len))
                    );
                }
                if pass == 1 {
                    core.caches.end_pending();
                }
                let cache = &core.caches.infer_pi;
                let mut hits = 0_usize;
                for hash in 0..512_u32 {
                    let id = if pass == 2 { 1026 } else { 2_u32 }.wrapping_add(hash);
                    *key.words.get_mut(2).ok_or(Fail::Invalid)? = id;
                    let prefix = key.words.get(..4).ok_or(Fail::Invalid)?;
                    let hint = cache.far.find_chain(1, prefix, len);
                    hits = hits.saturating_add(usize::from(hint.is_some()));
                    assert_eq!(
                        hint.or_else(|| cache.far.find_slice(hash, &key.words)),
                        Some(LevelId(id))
                    );
                }
                assert!((1..=8).contains(&hits));
                if pass == 2 {
                    core.caches.infer_pi.far.stage_parent(&key, LevelId(1));
                    assert!(core.caches.infer_pi.far.parent().is_none());
                }
            }
            core.reset();
            assert_eq!(core.caches.infer_pi.held(), 0);
            assert_eq!(core.caches.infer_pi.size(), fixed);
            assert_eq!(
                core.caches.infer_pi.far.find_chain(1, &[1, 1, 1], len),
                None
            );
        }
        Ok(())
    }

    #[test]
    fn chain_probes_match_exact_capture_sequences() -> Res<()> {
        let tables = Tables::new(LIMITS, LIMITS.max_nodes);
        let library = Library::new(Vec::new());
        for range in [129_u32, 4096] {
            let mut core = Core::new(&tables, &library, LIMITS, Switches::ALL, true, None);
            let zero = core.levels.zero();
            let one = core.levels.succ(zero).ok_or(Fail::Nodes)?;
            let low = core.sort(zero)?;
            let high = core.sort(one)?;
            let domain = core.make(Node::BVar(0))?;
            let body = core.make(Node::BVar(range))?;
            let term = core.make(Node::Pi(domain, body))?;
            let _ = core.make(Node::Pi(term, term))?;
            let info = *core.heap.terms.get(term);
            let mut model = BTreeMap::new();
            for extra in [false, true] {
                for changed in [range, 1, 29, 30, 0, 31, 64, range.saturating_sub(1), 1] {
                    let mut scope = core.heap.scope(0)?;
                    if extra {
                        scope = core.heap.deepen(&scope, high)?;
                    }
                    for idx in (0..range).rev() {
                        scope = core
                            .heap
                            .deepen(&scope, if idx == changed { high } else { low })?;
                    }
                    let target = core.heap.close(Shape::Pi, term, &scope)?;
                    let frame = core.heap.opened(target)?;
                    let values: Vec<_> = [0, 30]
                        .into_iter()
                        .chain(NEAR_VARS..range)
                        .map(|idx| core.heap.peek(&frame, idx))
                        .collect();
                    let mut missed = Missed::new();
                    let result = probe_far(
                        (&core.heap, &core.caches.infer_pi),
                        target,
                        term,
                        &info,
                        &frame,
                        core.heap.level(target),
                        &mut missed,
                    );
                    match model.get(&values) {
                        Some(&level) => assert!(
                            matches!(result, Probe::Hit(got) if got == level),
                            "{range} {extra} {changed} {info:?}"
                        ),
                        None => assert!(matches!(result, Probe::Miss(_))),
                    }
                    if !extra && matches!(changed, 1 | 29) {
                        assert_eq!(missed.buf.capacity(), 0);
                    }
                    let sort = core.infer_pi(target)?;
                    let level = core.heap.cell_sort(sort).ok_or(Fail::Invalid)?;
                    assert_eq!(*model.entry(values).or_insert(level), level);
                    assert_eq!(core.caches.infer_pi.held(), model.len());
                    if changed == range {
                        let mut shadow = frame;
                        for count in 0..=32 {
                            let chain = core.heap.far_chain(&shadow, range);
                            assert_eq!(chain.is_some(), count <= NEAR_VARS);
                            if let Some(chain) = chain {
                                let expected =
                                    (NEAR_VARS..range).map(|idx| core.heap.peek(&shadow, idx));
                                assert!(
                                    core.heap
                                        .chain_values(chain)
                                        .take(expected.len())
                                        .eq(expected)
                                );
                            }
                            core.heap.extend(&mut shadow, high)?;
                        }
                    }
                }
            }
        }
        Ok(())
    }

    #[test]
    fn higher_order_publication_preserves_residents_and_observes_nested_inline_work() -> Res<()> {
        let tables = Tables::new(LIMITS, LIMITS.max_nodes);
        let library = Library::new(Vec::new());
        for warm in [false, true] {
            for mixed in [false, true] {
                let mut core = Core::new(&tables, &library, LIMITS, Switches::ALL, true, None);
                let zero = core.levels.zero();
                let prop = core.sort(zero)?;
                let s = core.make(Node::Sort(zero))?;
                let far = core.make(Node::BVar(134))?;
                let body = core.make(Node::BVar(135))?;
                let leaf = core.make(Node::Pi(far, body))?;
                let inline = core.make(Node::Pi(s, s))?;
                let nested = core.make(Node::Pi(inline, body))?;
                let domain = if mixed { nested } else { leaf };
                let parent = core.make(Node::Pi(domain, s))?;
                for term in [leaf, inline, nested, parent] {
                    let _ = core.make(Node::Pi(term, term))?;
                }
                let mut scope = core.heap.scope(0)?;
                for _ in 0..135 {
                    scope = core.heap.deepen(&scope, prop)?;
                }
                let seed = core.heap.close(Shape::Pi, leaf, &scope)?;
                let sort = core.infer_pi(seed)?;
                let size = core.caches.infer_pi.size();
                let pi = core.heap.close(Shape::Pi, parent, &scope)?;
                if warm {
                    let inner = core.heap.close(Shape::Pi, domain, &scope)?;
                    assert_eq!(core.infer(inner)?, sort);
                }
                core.caches.begin_pending();
                assert_eq!(core.infer_pi(pi)?, sort);
                assert!(core.caches.infer_pi.far.parent().is_none());
                core.caches.end_pending();
                assert_eq!(core.infer_pi(pi)?, sort);
                let cache = &core.caches.infer_pi;
                assert_eq!(cache.far.parent().is_some(), !mixed);
                assert_eq!(cache.far.slots.iter().flatten().count(), 1);
                if !mixed {
                    assert_eq!(cache.size(), size);
                    let before = core.steps;
                    assert_eq!(core.infer_pi(pi)?, sort);
                    assert_eq!(core.steps, before);
                }
                let before = core.steps;
                assert_eq!(core.infer_pi(seed)?, sort);
                assert_eq!(core.steps, before);
                core.reset();
                assert_eq!(core.caches.infer_pi.held(), 0);
            }
        }
        Ok(())
    }

    #[test]
    fn fallible_box_helpers_skip_on_oom_and_wrong_capacity() {
        let src = [3_u32, 1, 4, 1, 5];
        assert!(super::try_boxed_slice_with(&src, |_, _| false).is_none());
        assert!(
            super::try_boxed_slice_with(&src, |out, len| {
                out.try_reserve_exact(len.saturating_add(8)).is_ok()
            })
            .is_none()
        );
        let ok = super::try_boxed_slice_with(&src, |out, len| out.try_reserve_exact(len).is_ok());
        assert_eq!(ok.as_deref(), Some(src.as_slice()));

        assert!(super::try_filled_box_with(7, 1, |_, _| false).is_none());
        assert!(
            super::try_filled_box_with(7, 1, |out, len| {
                out.try_reserve_exact(len.saturating_add(5)).is_ok()
            })
            .is_none()
        );
        let filled =
            super::try_filled_box_with(7, 1, |out, len| out.try_reserve_exact(len).is_ok());
        assert_eq!(filled.as_deref(), Some([1_u32; 7].as_slice()));
    }

    #[test]
    fn infer_pi_grow_oom_preserves_pending_entries_and_noted() {
        use super::{CACHE_START, Key};

        let make_key = |id: u32| {
            let mut key = Key::EMPTY;
            key.used = 1;
            key.hash = id;
            key.words[0] = id;
            key
        };

        let mut empty = InferPiCache::new();
        let first = make_key(0);
        assert!(!empty.store_with(
            &first,
            LevelId(0),
            true,
            |buf, n| buf.try_reserve_exact(n).is_ok(),
            |_, _| false,
        ));
        assert_eq!(
            (empty.entries.len(), empty.stored, empty.noted.len()),
            (0, 0, 0)
        );

        let mut cache = InferPiCache::new();
        let cap = u32::try_from(CACHE_START).unwrap_or(0);
        for id in 0..cap {
            cache.store(&make_key(id), LevelId(id), true);
        }
        assert_eq!(cache.entries.len(), CACHE_START);
        assert_eq!(cache.stored, CACHE_START);
        assert_eq!(cache.noted.len(), CACHE_START);

        let extra = make_key(cap);
        assert!(!cache.store_with(
            &extra,
            LevelId(cap),
            true,
            |_, _| false,
            |buf, n| buf.try_reserve(n).is_ok(),
        ));
        assert_eq!(cache.entries.len(), CACHE_START);
        assert_eq!(cache.stored, CACHE_START);
        assert_eq!(cache.noted.len(), CACHE_START);
        assert_eq!(cache.find(&extra), None);
        for id in 0..cap {
            assert_eq!(cache.find(&make_key(id)), Some(LevelId(id)));
        }

        cache.store(&extra, LevelId(cap), true);
        assert_eq!(cache.entries.len(), CACHE_START.saturating_mul(2));
        assert_eq!(cache.stored, 1);
        assert_eq!(cache.noted.len(), 1);
        assert_eq!(cache.find(&extra), Some(LevelId(cap)));
    }
}
