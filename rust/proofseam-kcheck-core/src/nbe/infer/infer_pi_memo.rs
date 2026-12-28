use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;
use core::sync::atomic::{AtomicU64, Ordering::Relaxed};

use super::super::fail::{Fail, Res};
use super::super::recall::{Key, Recall, WIDE};
use super::super::table::{hash1, index, pair};
use super::super::term::{Node, Term, TermId};
use super::super::value::{Cell, DEEP, Heap, Scope, Val};
use crate::level::{LevelArena, LevelId};

const CACHE_START: usize = 1 << 8;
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
const FAR_VAL_SLOTS: usize = 1024;
const EMPTY_VAL_SLOT: u16 = u16::MAX;
const FAR_PROBE: usize = 8;
const FAR_SCRATCH_WORDS: usize = 1 << 18;

#[derive(Clone, Debug)]
struct FarKey {
    hash: u32,
    target: Val,
    words: Box<[u32]>,
}

#[derive(Clone, Debug)]
struct FarEntry {
    key: FarKey,
    level: LevelId,
    pending: bool,
}

#[derive(Clone, Debug)]
struct FarTable {
    slots: Vec<Option<FarEntry>>,
    val_slots: Vec<u16>,
    words: usize,
    staged: Vec<u32>,
    staged_target: Val,
}

impl FarTable {
    const fn new() -> Self {
        Self {
            slots: Vec::new(),
            val_slots: Vec::new(),
            words: 0,
            staged: Vec::new(),
            staged_target: Val::NONE,
        }
    }

    fn window(hash: u32) -> impl Iterator<Item = usize> {
        let home = index(hash);
        (0..FAR_PROBE).map(move |i| home.wrapping_add(i) & FAR_SLOTS.wrapping_sub(1))
    }

    #[inline]
    fn val_index(target: Val) -> usize {
        index(hash1(u64::from(target.0))) & FAR_VAL_SLOTS.wrapping_sub(1)
    }

    #[inline]
    fn find_by_val(&self, target: Val, term: TermId, root: u32, max_level: u32) -> Option<LevelId> {
        if target == Val::NONE {
            return None;
        }
        let raw = *self.val_slots.get(Self::val_index(target))?;
        if raw == EMPTY_VAL_SLOT {
            return None;
        }
        let entry = self.slots.get(usize::from(raw))?.as_ref()?;
        (entry.key.target == target
            && entry.key.words.first() == Some(&term.0)
            && entry.key.words.get(1) == Some(&root)
            && entry.key.words.get(2) == Some(&max_level))
        .then_some(entry.level)
    }

    fn find_slice(&self, hash: u32, words: &[u32]) -> Option<LevelId> {
        if self.slots.is_empty() {
            return None;
        }
        Self::window(hash).find_map(|at| {
            let entry = self.slots.get(at)?.as_ref()?;
            (entry.key.hash == hash && entry.key.words.as_ref() == words).then_some(entry.level)
        })
    }

    fn note_val(&mut self, target: Val, at: usize, pending: bool) {
        if target == Val::NONE {
            return;
        }
        let Ok(raw) = u16::try_from(at) else {
            return;
        };
        if raw == EMPTY_VAL_SLOT {
            return;
        }
        if self.val_slots.is_empty() {
            self.val_slots.resize(FAR_VAL_SLOTS, EMPTY_VAL_SLOT);
        }
        let vslot = Self::val_index(target);
        let Some(dst) = self.val_slots.get(vslot).copied() else {
            return;
        };
        if pending && dst != EMPTY_VAL_SLOT {
            let keeps_committed = self
                .slots
                .get(usize::from(dst))
                .and_then(Option::as_ref)
                .is_some_and(|entry| !entry.pending);
            if keeps_committed {
                return;
            }
        }
        if let Some(slot) = self.val_slots.get_mut(vslot) {
            *slot = raw;
        }
    }

    fn store_chunk(&mut self, chunk: &Key, level: LevelId, pending: bool) {
        let [len, start, data @ ..] = &chunk.words;
        let (len, start) = (index(*len), index(*start));
        if start == 0 {
            self.staged.clear();
            self.staged_target = chunk.cell;
        } else if chunk.cell != self.staged_target {
            return;
        }
        if start != self.staged.len()
            || start >= len
            || len > index(FAR_MAX_RANGE).saturating_add(FAR_HEADER)
        {
            return;
        }
        let count = len.saturating_sub(start).min(CHUNK);
        let Some(words) = data.get(..count) else {
            return;
        };
        self.staged.extend_from_slice(words);
        if self.staged.len() == len {
            let target = self.staged_target;
            self.publish(chunk.hash, target, level, pending);
            self.staged.clear();
            self.staged_target = Val::NONE;
        }
    }

    fn publish(&mut self, hash: u32, target: Val, level: LevelId, pending: bool) {
        if self.find_slice(hash, &self.staged).is_some() {
            return;
        }
        if self.slots.is_empty() {
            self.slots.resize(FAR_SLOTS, None);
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
            let key = FarKey {
                hash,
                target,
                words: self.staged.as_slice().into(),
            };
            self.words = self.words.saturating_add(key.words.len());
            if let Some(old) = slot.replace(FarEntry {
                key,
                level,
                pending,
            }) {
                self.words = self.words.saturating_sub(old.key.words.len());
            }
            self.note_val(target, at, pending);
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

    fn clear(&mut self) {
        self.staged.clear();
        self.staged_target = Val::NONE;
        if self.words != 0 {
            self.slots.fill(None);
            self.val_slots.fill(EMPTY_VAL_SLOT);
            self.words = 0;
        }
    }
}

#[derive(Debug)]
struct InlineTouches(AtomicU64);

impl Clone for InlineTouches {
    fn clone(&self) -> Self {
        Self(AtomicU64::new(self.count()))
    }
}

impl InlineTouches {
    fn count(&self) -> u64 {
        self.0.load(Relaxed)
    }

    fn note(&self) {
        self.0.store(self.count().saturating_add(1), Relaxed);
    }
}

#[derive(Clone, Debug)]
pub(in crate::nbe) struct InferPiCache {
    far: FarTable,
    inline_touches: InlineTouches,
    entries: Vec<CacheEntry>,
    stored: usize,
    noted: Vec<u32>,
    epoch: u32,
}

impl InferPiCache {
    pub(in crate::nbe) const fn new() -> Self {
        Self {
            far: FarTable::new(),
            inline_touches: InlineTouches(AtomicU64::new(0)),
            entries: Vec::new(),
            stored: 0,
            noted: Vec::new(),
            epoch: 1,
        }
    }

    pub(in crate::nbe) const fn size(&self) -> usize {
        self.entries
            .len()
            .saturating_add(self.far.slots.len())
            .saturating_add(self.far.val_slots.len())
            .saturating_add(self.far.staged.capacity())
            .saturating_add(self.far.words)
    }

    #[cfg(test)]
    pub(in crate::nbe) fn held(&self) -> usize {
        self.entries
            .iter()
            .filter(|entry| entry.epoch == self.epoch)
            .count()
            .saturating_add(self.far.slots.iter().flatten().count())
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
        if key.used == 0 {
            self.far.store_chunk(key, level, pending);
            return;
        }
        if key.used > WIDE {
            return;
        }
        let Ok(used) = u32::try_from(key.used) else {
            return;
        };
        self.inline_touches.note();
        if self.stored >= self.entries.len() && self.entries.len() < CACHE_MOST {
            self.grow();
        }
        let len = self.entries.len();
        if len == 0 {
            return;
        }
        let slot = index(key.hash) & len.wrapping_sub(1);
        let Some(entry) = self.entries.get_mut(slot) else {
            return;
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
        if pending && let Ok(at) = u32::try_from(slot) {
            self.noted.push(at);
        }
    }

    #[cold]
    fn grow(&mut self) {
        self.forget_inline();
        let next = self
            .entries
            .len()
            .wrapping_mul(2)
            .clamp(CACHE_START, CACHE_MOST);
        if next <= self.entries.len() {
            return;
        }
        let old = core::mem::replace(&mut self.entries, vec![CacheEntry::EMPTY; next]);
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
    Far(FarKey, u64),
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

fn captures(info: &Term, range: u32) -> impl Iterator<Item = u32> + Clone {
    let mut mask = info.mask & !FAR_BIT;
    core::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let bit = mask.trailing_zeros();
        mask &= mask.wrapping_sub(1);
        Some(bit)
    })
    .chain(NEAR_VARS..range)
}

#[inline]
pub(super) fn mix(state: u64, value: u32) -> u64 {
    (state.rotate_left(29) ^ u64::from(value)).wrapping_mul(0x9e37_79b9_7f4a_7c15)
}

fn inline(info: &Term) -> bool {
    !info.uses_far() && index(info.mask.count_ones()) <= WIDE.saturating_sub(2)
}

fn fill_far(
    (heap, scope): (&Heap<'_>, &Scope),
    info: &Term,
    (term, root, max_level, range): (TermId, u32, u32, u32),
    mut state: u64,
    buf: &mut Vec<u32>,
) -> u32 {
    buf.clear();
    buf.push(term.0);
    buf.push(root);
    buf.push(max_level);
    let mut mask = info.mask & !FAR_BIT;
    while mask != 0 {
        let value = heap.peek(scope, mask.trailing_zeros()).0;
        buf.push(value);
        state = mix(state, value);
        mask &= mask.wrapping_sub(1);
    }
    for idx in NEAR_VARS..range {
        let value = heap.peek(scope, idx).0;
        buf.push(value);
        state = mix(state, value);
    }
    hash1(state)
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
    let root = if inline(info) && info.params() == 0 {
        0
    } else {
        scope.root()
    };
    let mut state = pair(term.0, root);
    let near = index((info.mask & !FAR_BIT).count_ones());
    if !inline(info) {
        let range = heap.terms.range(term, info);
        let len = near
            .saturating_add(index(range.saturating_sub(NEAR_VARS)))
            .saturating_add(FAR_HEADER);
        if range > FAR_MAX_RANGE || missed.words.saturating_add(len) > FAR_SCRATCH_WORDS {
            return Probe::Skip;
        }
        if let Some(level) = pi_cache.far.find_by_val(target, term, root, max_level) {
            return Probe::Hit(level);
        }
        missed.buf.clear();
        if missed.buf.capacity() < len {
            missed.buf.reserve(len);
        }
        let hash = fill_far(
            (heap, scope),
            info,
            (term, root, max_level, range),
            state,
            &mut missed.buf,
        );
        if let Some(level) = pi_cache.far.find_slice(hash, &missed.buf) {
            return Probe::Hit(level);
        }
        let touches = pi_cache.inline_touches.count();
        if touches == u64::MAX {
            return Probe::Skip;
        }
        missed.words = missed.words.saturating_add(len);
        return Probe::Miss(PiKey::Far(
            FarKey {
                hash,
                target,
                words: missed.buf.as_slice().into(),
            },
            touches,
        ));
    }
    pi_cache.inline_touches.note();
    let mut key = Key::EMPTY;
    let [first, env, rest @ ..] = &mut key.words;
    *first = term.0.wrapping_add(1);
    *env = root;
    for (word, idx) in rest.iter_mut().zip(captures(info, 0)) {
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

fn cache_far<'a>(host: &mut impl Host<'a>, key: &FarKey, level: LevelId) {
    let Ok(len) = u32::try_from(key.words.len()) else {
        return;
    };
    let mut chunk = Key {
        hash: key.hash,
        cell: key.target,
        ..Key::EMPTY
    };
    for (at, words) in key.words.chunks(CHUNK).enumerate() {
        let [total, start, data @ ..] = &mut chunk.words;
        let (Ok(offset), Some(dst)) = (
            u32::try_from(at.saturating_mul(CHUNK)),
            data.get_mut(..words.len()),
        ) else {
            return;
        };
        *total = len;
        *start = offset;
        dst.copy_from_slice(words);
        host.cache_pi_level(&chunk, level);
    }
}

pub(super) fn run<'a>(host: &mut impl Host<'a>, at: Val) -> Res<Val> {
    let memo_on = host.memo_on();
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
    if memo_on {
        for (tail_level, key) in folded.ready {
            match key {
                PiKey::Inline(key) => host.cache_pi_level(&key, tail_level),
                PiKey::Far(key, before) => {
                    if host.parts().2.inline_touches.count() == before {
                        cache_far(host, &key, tail_level);
                    }
                }
            }
        }
    }
    Ok(sort)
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
                    Probe::Miss(key) => missed.keys.push((domains.len(), key)),
                    Probe::Skip => {}
                }
            }
        }
        let domain = host.eval(ty, frame.scope())?;
        if memo_on && host.parts().0.is_pi(domain) {
            host.parts().2.inline_touches.note();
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
    let mut ready = Vec::with_capacity(missed.keys.len());
    for (idx, &dom_level) in domains.iter().enumerate().rev() {
        level = levels.mk_imax(dom_level, level).ok_or(Fail::Nodes)?;
        if missed.keys.last().is_some_and(|&(at, _)| at == idx)
            && let Some((_, key)) = missed.keys.pop()
        {
            ready.push((level, key));
        }
    }
    Ok(Folded { level, ready })
}
