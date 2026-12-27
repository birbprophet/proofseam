use alloc::vec;
use alloc::vec::Vec;

use super::super::fail::{Code, Fail, Res};
use super::super::recall::{Key, Recall, WIDE};
use super::super::table::index;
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

#[derive(Clone, Debug)]
pub(in crate::nbe) struct InferPiCache {
    entries: Vec<CacheEntry>,
    stored: usize,
    noted: Vec<u32>,
    epoch: u32,
}

impl InferPiCache {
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
        if key.used == 0 || key.used > WIDE {
            return;
        }
        let Ok(used) = u32::try_from(key.used) else {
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

pub(super) enum Step {
    Hit(LevelId),
    Tail(Val),
}

enum Target {
    Walk(Val, TermId, bool),
    Open,
}

enum Probe {
    Skip,
    Hit(LevelId),
    Miss(Key),
}

pub(super) struct Missed(Vec<(usize, Key)>);

impl Missed {
    pub(super) const fn new() -> Self {
        Self(Vec::new())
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

#[inline]
fn inline_key_eligible(info: &Term) -> bool {
    !info.uses_far() && usize::try_from(info.mask.count_ones()).is_ok_and(|n| n <= WIDE - 2)
}

#[inline]
fn probe(
    heap: &mut Heap<'_>,
    recall: &Recall,
    pi_cache: &InferPiCache,
    term: TermId,
    scope: &Scope,
) -> Res<Probe> {
    let info = heap.terms.get(term);
    if !heap.terms.shared(term, info) || !inline_key_eligible(info) {
        return Ok(Probe::Skip);
    }
    let mut key = Key::EMPTY;
    match heap.key(term, scope, &mut key) {
        Ok(()) => {}
        Err(code) if code == Code::from(Fail::Nodes) => return Ok(Probe::Skip),
        Err(err) => return Err(err),
    }
    if key.used == 0 {
        return Ok(Probe::Skip);
    }
    if let Some(level) = pi_cache.find(&key) {
        return Ok(Probe::Hit(level));
    }
    let known = recall.find(&key).ty;
    if known != Val::NONE {
        return Ok(heap.cell_sort(known).map_or(Probe::Skip, Probe::Hit));
    }
    Ok(Probe::Miss(key))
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
            host.cache_pi_level(&key, tail_level);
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
            match probe(heap, recall, pi_cache, body, frame.scope())? {
                Probe::Hit(level) => return Ok(Step::Hit(level)),
                Probe::Miss(key) => missed.0.push((domains.len(), key)),
                Probe::Skip => {}
            }
        }
        let domain = host.eval(ty, frame.scope())?;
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
    pub(super) ready: Vec<(LevelId, Key)>,
}

pub(super) fn fold(
    levels: &mut LevelArena,
    domains: &[LevelId],
    tail: LevelId,
    missed: &mut Missed,
) -> Res<Folded> {
    let mut level = tail;
    let mut ready = Vec::with_capacity(missed.0.len());
    for (idx, &dom_level) in domains.iter().enumerate().rev() {
        level = levels.mk_imax(dom_level, level).ok_or(Fail::Nodes)?;
        if missed.0.last().is_some_and(|&(at, _)| at == idx)
            && let Some((_, key)) = missed.0.pop()
        {
            ready.push((level, key));
        }
    }
    Ok(Folded { level, ready })
}
