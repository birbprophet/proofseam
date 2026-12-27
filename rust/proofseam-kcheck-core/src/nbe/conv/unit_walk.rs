use alloc::vec;
use alloc::vec::Vec;

use super::super::fail::{Fail, Res};
use super::super::recall::{Fixed, Key, Recall, WIDE};
use super::super::table::{Memo, index, pair, split};
use super::super::term::{Node, Term, TermId};
use super::super::value::{Cell, EtaEnv, Heap, Scope, Val};

const MAX_MEMO: usize = 1 << 12;
const CACHE_START: usize = 1 << 8;
const CACHE_MOST: usize = 1 << 16;
const SHARED_LARGE: u32 = 8;

#[derive(Clone, Copy, Debug)]
struct CacheEntry {
    epoch: u32,
    hash: u32,
    used: u16,
    tag: u8,
    key: [u32; WIDE],
}

impl CacheEntry {
    const EMPTY: Self = Self {
        epoch: 0,
        hash: 0,
        used: 0,
        tag: 0,
        key: [0; WIDE],
    };
}

#[derive(Clone, Debug)]
pub(in crate::nbe) struct UnitPiCache {
    entries: Vec<CacheEntry>,
    stored: usize,
    noted: Vec<u32>,
    epoch: u32,
}

impl UnitPiCache {
    pub(in crate::nbe) const fn new() -> Self {
        Self {
            entries: Vec::new(),
            stored: 0,
            noted: Vec::new(),
            epoch: 1,
        }
    }

    pub(in crate::nbe) const fn size(&self) -> usize {
        self.entries.len()
    }

    #[cfg(test)]
    pub(in crate::nbe) fn held(&self) -> usize {
        self.entries
            .iter()
            .filter(|entry| entry.epoch == self.epoch)
            .count()
    }

    #[inline]
    pub(in crate::nbe) fn find(&self, key: &Key) -> Option<bool> {
        let len = self.entries.len();
        if len == 0 || key.used == 0 || key.used > WIDE {
            return None;
        }
        let slot = index(key.hash) & len.wrapping_sub(1);
        let entry = self.entries.get(slot)?;
        let used = u16::try_from(key.used).ok()?;
        if entry.epoch != self.epoch || entry.hash != key.hash || entry.used != used {
            return None;
        }
        if entry.key.get(..key.used)? == key.words.get(..key.used)? {
            Some(entry.tag == 2)
        } else {
            None
        }
    }

    #[inline]
    pub(in crate::nbe) fn store(&mut self, key: &Key, value: bool, pending: bool) {
        if key.used == 0 || key.used > WIDE {
            return;
        }
        let Ok(used) = u16::try_from(key.used) else {
            return;
        };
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
            used,
            tag: if value { 2 } else { 1 },
            key: key.words,
        };
        if pending && let Ok(at) = u32::try_from(slot) {
            self.noted.push(at);
        }
    }

    #[cold]
    fn grow(&mut self) {
        self.forget_noted();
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

pub(in crate::nbe) struct Stores<'b> {
    pub(in crate::nbe) fixed: &'b Fixed,
    pub(in crate::nbe) rooted: &'b Memo,
    pub(in crate::nbe) recall: &'b Recall,
    pub(in crate::nbe) unit_pi: &'b UnitPiCache,
}

pub(super) trait Host<'a>: EtaEnv<'a> {
    fn flags(&self) -> (bool, bool, bool);
    fn whnf_full(&mut self, at: Val) -> Res<Val>;
    fn stores(&mut self) -> (&mut Heap<'a>, Stores<'_>);
    fn tag(&self, at: Val) -> Val;
    fn mark(&mut self, seen: &[Val], keys: &[Key], value: bool);
    fn leaf(&mut self, at: Val) -> Res<bool>;
}

enum Peel {
    Known(bool),
    Next(Val),
}

enum Probe {
    Skip,
    Hit(bool),
    Miss(Key),
}

pub(super) fn decode(tag: Val) -> Option<bool> {
    (tag != Val::NONE).then_some(tag == Val(2))
}

pub(in crate::nbe) const fn encode(value: bool) -> Val {
    Val(if value { 2 } else { 1 })
}

fn closed_val(stores: &Stores<'_>, term: TermId, info: &Term, root: u32) -> Option<Val> {
    let val = if root == 0 || info.params() == 0 {
        stores.fixed.get(term)
    } else {
        Val(split(stores.rooted.get(pair(term.0, root))?).1)
    };
    val.some()
}

fn inline_key(heap: &mut Heap<'_>, term: TermId, scope: &Scope) -> Option<Key> {
    let mut key = Key::EMPTY;
    if !heap.inline_key(term, scope, &mut key) || key.used < 2 {
        return None;
    }
    if key.words.get(2..key.used)?.contains(&0) {
        return None;
    }
    Some(key)
}

fn probe_val<'a>(host: &mut impl Host<'a>, at: Val) -> Option<bool> {
    let (heap, stores) = host.stores();
    let Cell::Pi { term, .. } = heap.cell(at) else {
        return None;
    };
    let scope = heap.opened(at).ok()?;
    let key = inline_key(heap, term, &scope)?;
    stores.unit_pi.find(&key)
}

pub(super) fn cached<'a>(host: &mut impl Host<'a>, ty: Val) -> Option<bool> {
    if let Some(known) = decode(host.tag(ty)) {
        return Some(known);
    }
    let (v320, memo, _) = host.flags();
    if !v320 || !memo {
        return None;
    }
    let known = probe_val(host, ty)?;
    host.mark(&[ty], &[], known);
    Some(known)
}

fn cached_at<'a>(host: &mut impl Host<'a>, at: Val, v320: bool, memo: bool) -> Option<bool> {
    if let Some(known) = decode(host.tag(at)) {
        return Some(known);
    }
    if !v320 || !memo {
        return None;
    }
    let known = probe_val(host, at)?;
    host.mark(&[at], &[], known);
    Some(known)
}

fn probe_term<'a>(host: &mut impl Host<'a>, term: TermId, scope: &Scope, check_hit: bool) -> Probe {
    let (closed, found) = {
        let (heap, stores) = host.stores();
        let info = *heap.terms.get(term);
        let closed = if check_hit && info.closed() {
            closed_val(&stores, term, &info, scope.root())
        } else {
            None
        };
        let found = if info.closed() || heap.terms.shared(term, &info) {
            inline_key(heap, term, scope).map(|key| {
                let hit = if check_hit {
                    stores.unit_pi.find(&key)
                } else {
                    None
                };
                (key, hit)
            })
        } else {
            None
        };
        (closed, found)
    };
    if let Some(val) = closed
        && let Some(known) = decode(host.tag(val))
    {
        return Probe::Hit(known);
    }
    match found {
        Some((_, Some(known))) => Probe::Hit(known),
        Some((key, None)) => Probe::Miss(key),
        None => Probe::Skip,
    }
}

fn has_eval_cache<'a>(
    host: &mut impl Host<'a>,
    term: TermId,
    scope: &Scope,
    eval_memo: bool,
) -> bool {
    let (heap, stores) = host.stores();
    let info = *heap.terms.get(term);
    if info.closed() {
        return closed_val(&stores, term, &info, scope.root()).is_some();
    }
    if !eval_memo || info.size() <= SHARED_LARGE || !heap.terms.shared(term, &info) {
        return false;
    }
    inline_key(heap, term, scope).map_or(stores.recall.soft_far.len > 0, |key| {
        stores.recall.find_soft(&key) != Val::NONE
    })
}

fn open_local<'a>(host: &mut impl EtaEnv<'a>, near: Val, dom: Val) -> Res<Val> {
    let level = host.heap().level(near).max(host.heap().level(dom));
    host.heap_mut().local(level, dom)
}

fn peel<'a>(
    host: &mut impl Host<'a>,
    at: Val,
    term: TermId,
    memo: bool,
    eval_memo: bool,
    seen_keys: &mut Vec<Key>,
) -> Res<Peel> {
    let (start, mut frame, mut level) = {
        let heap = host.heap();
        (heap.vars_len(), heap.frame(at)?, heap.level(at))
    };
    let result = (|| {
        let mut body = term;
        let mut stepped = false;
        loop {
            match host.heap().terms.node(body) {
                Node::Pi(dom, inner) => {
                    if memo {
                        match probe_term(host, body, frame.scope(), stepped) {
                            Probe::Hit(known) => return Ok(Peel::Known(known)),
                            Probe::Miss(key) => {
                                if seen_keys.len() < MAX_MEMO {
                                    seen_keys.push(key);
                                }
                            }
                            Probe::Skip => {}
                        }
                    }
                    if stepped {
                        host.tick()?;
                    }
                    stepped = true;
                    let domain = host.eval(dom, frame.scope())?;
                    let heap = host.heap_mut();
                    let local = if heap.terms.get(inner).uses_bound() {
                        level = level.max(heap.level(domain));
                        let local = heap.local(level, domain)?;
                        level = level.checked_add(1).ok_or(Fail::Nodes)?;
                        local
                    } else {
                        Val::NONE
                    };
                    heap.grow(&mut frame, local)?;
                    body = inner;
                }
                Node::Let(_, val_term, inner) if stepped => {
                    if memo {
                        match probe_term(host, body, frame.scope(), true) {
                            Probe::Hit(known) => return Ok(Peel::Known(known)),
                            Probe::Miss(key) => {
                                if seen_keys.len() < MAX_MEMO {
                                    seen_keys.push(key);
                                }
                            }
                            Probe::Skip => {}
                        }
                    }
                    if has_eval_cache(host, body, frame.scope(), eval_memo) {
                        break;
                    }
                    host.tick()?;
                    let val = host.eval(val_term, frame.scope())?;
                    let heap = host.heap_mut();
                    level = level.max(heap.level(val));
                    heap.grow(&mut frame, val)?;
                    body = inner;
                }
                _ => break,
            }
        }
        if !stepped {
            return Err(Fail::Invalid.into());
        }
        host.eval(body, frame.scope()).map(Peel::Next)
    })();
    host.heap_mut().truncate_vars(start);
    result
}

pub(super) fn fields<'a, H: EtaEnv<'a>>(
    host: &mut H,
    mut tail: Val,
    count: usize,
    mut ok: impl FnMut(&mut H, Val) -> Res<bool>,
) -> Res<bool> {
    for _ in 0..count {
        tail = host.as_pi(tail)?.ok_or(Fail::Invalid)?;
        let domain = host.domain(tail)?;
        if !ok(host, domain)? {
            return Ok(false);
        }
        let local = open_local(host, tail, domain)?;
        tail = host.codomain(tail, local)?;
    }
    Ok(true)
}

pub(super) fn run<'a>(host: &mut impl Host<'a>, ty: Val) -> Res<bool> {
    let (v320, memo, eval_memo) = host.flags();
    let mut cur = ty;
    let mut seen = Vec::new();
    let mut seen_keys = Vec::new();
    let at = loop {
        if cur != ty
            && let Some(known) = cached_at(host, cur, v320, memo)
        {
            host.mark(&seen, &seen_keys, known);
            return Ok(known);
        }
        host.tick()?;
        if cur != ty && memo && seen.len() < MAX_MEMO {
            seen.push(cur);
        }
        let at = host.whnf_full(cur)?;
        if at != cur {
            if let Some(known) = cached_at(host, at, v320, memo) {
                host.mark(&seen, &seen_keys, known);
                return Ok(known);
            }
            if memo && seen.len() < MAX_MEMO {
                seen.push(at);
            }
        }
        if !v320 {
            break at;
        }
        match host.heap().cell(at) {
            Cell::Pi { term, .. } => match peel(host, at, term, memo, eval_memo, &mut seen_keys)? {
                Peel::Known(known) => {
                    host.mark(&seen, &seen_keys, known);
                    return Ok(known);
                }
                Peel::Next(next) => cur = next,
            },
            Cell::PiOf(_) => {
                let dom = host.domain(at)?;
                let local = open_local(host, at, dom)?;
                cur = host.codomain(at, local)?;
            }
            _ => break at,
        }
    };
    let value = host.leaf(at)?;
    host.mark(&seen, &seen_keys, value);
    Ok(value)
}
