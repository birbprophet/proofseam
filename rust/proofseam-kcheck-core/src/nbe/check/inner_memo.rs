mod far;

use alloc::vec::Vec;

pub(in crate::nbe) use self::far::Far;
pub(super) use self::far::MAX_KEY;
#[cfg(test)]
use self::far::{
    Capture, Entry, INITIAL_LOCAL_SLOTS, LocalCache, Lookup, MAX_BUFFER, MAX_LOCAL_SLOTS,
    MAX_WORDS, Slot, digest, ensure_slots,
};
use super::super::fail::{Code, Fail, Res};
use super::super::recall::{Key, WIDE};
#[cfg(feature = "verify-caches")]
use super::super::state::audit::{Claim, Site};
use super::super::table::{Memo, hash1, index, pair};
use super::super::tally::{Event, hit};
use super::super::term::{Node, TermId};
use super::super::value::{Cell, Heap, Reach, Scope, Val};
use crate::level::{LevelArena, LevelId};

const NEAR: u32 = 31;
const TAG: u32 = 1_u32 << NEAR;
const FIT_BODY_CLOSED: u64 = 1;
const FIT_CLOSED: u64 = 2;
pub(super) const FITS_INNER_LIMIT: usize = 1 << 18;

enum Inner {
    Skip,
    Hit(Val, Val),
    Miss,
}

pub(super) type Tables<'s, 'a> = (&'s Heap<'a>, &'s mut Memo, &'s mut Far);

enum FitKey {
    Near(u64, u64),
    Far {
        start: usize,
        end: usize,
        hash: u32,
        span: u16,
    },
    Extra {
        start: usize,
        end: usize,
        hash: u32,
        logical_overflow: bool,
    },
}

enum FitProbe {
    Skip,
    Hit,
    Miss(FitKey),
}

pub(super) enum Op<'s> {
    Tick,
    Sort(LevelId),
    AsSort(Val),
    AsPi(Val),
    Domain(Val),
    Codomain(Val, Val),
    Conv(Val, Val),
    Eval(TermId, &'s Scope),
    Expect(Val, TermId, &'s Scope),
    Check(TermId, &'s Scope, bool),
    Imax(LevelId, LevelId),
    CheckSort(TermId, &'s Scope, bool),
    CheckVal(TermId, &'s Scope, Val, bool),
    Recalled(&'s Key),
    Recall(&'s Key, Val, Val),
}

pub(super) trait Host<'a> {
    fn parts(&mut self) -> (&mut Heap<'a>, &mut LevelArena);
    fn memo(&mut self, bodies: bool) -> Option<Tables<'_, 'a>>;
    fn node(&self, term: TermId) -> Node;
    fn op(&mut self, op: Op<'_>) -> Res<(Val, Val)>;
    #[cfg(feature = "verify-caches")]
    fn audit(&self, site: Site, claim: &Claim<'_>);
}

const USES_LOCAL_LIMIT: usize = 1 << 16;
const VISITED_SLOTS: usize = 128;
const REHASH_BIT: u64 = 1 << 31;
const _: () = assert!(USES_LOCAL_LIMIT <= 1 << 31);

struct Visited {
    inline: [u64; VISITED_SLOTS],
    spill: Vec<u64>,
    len: usize,
}

impl Visited {
    const fn new() -> Self {
        Self {
            inline: [0; VISITED_SLOTS],
            spill: Vec::new(),
            len: 0,
        }
    }

    fn slots(&mut self) -> &mut [u64] {
        if self.spill.is_empty() {
            &mut self.inline
        } else {
            &mut self.spill
        }
    }

    fn slot(slots: &mut [u64], key: u64) -> Option<&mut u64> {
        let mut at = index(hash1(key));
        let mask = slots.len().checked_sub(1)?;
        for _ in 0..slots.len() {
            at &= mask;
            let found = *slots.get(at)?;
            if found == 0 || found == key || found & REHASH_BIT != 0 {
                return slots.get_mut(at);
            }
            at = at.wrapping_add(1);
        }
        None
    }

    fn grow(&mut self, reserve: &mut impl FnMut(&mut Vec<u64>, usize) -> Option<()>) -> Option<()> {
        let old = self.slots().len();
        let next = old.checked_mul(2)?;
        if next > USES_LOCAL_LIMIT.saturating_mul(2) {
            return None;
        }
        let additional = next.checked_sub(self.spill.len())?;
        reserve(&mut self.spill, additional)?;
        if self.spill.is_empty() {
            self.spill.extend_from_slice(&self.inline);
        }
        for key in &mut self.spill {
            if *key != 0 {
                *key |= REHASH_BIT;
            }
        }
        self.spill.resize(next, 0);
        for i in 0..old {
            let slot = self.spill.get_mut(i)?;
            if *slot & REHASH_BIT == 0 {
                continue;
            }
            let mut pending = core::mem::take(slot);
            while pending & REHASH_BIT != 0 {
                let key = pending & !REHASH_BIT;
                pending = core::mem::replace(Self::slot(&mut self.spill, key)?, key);
            }
            if pending != 0 {
                return None;
            }
        }
        Some(())
    }

    fn insert(
        &mut self,
        key: u64,
        reserve: &mut impl FnMut(&mut Vec<u64>, usize) -> Option<()>,
    ) -> Option<bool> {
        if key == 0 || key & REHASH_BIT != 0 {
            return None;
        }
        let len = self.len;
        let slots = self.slots();
        let full = len >= slots.len().wrapping_shr(1);
        let slot = Self::slot(slots, key)?;
        if *slot == key {
            return Some(false);
        }
        if full {
            self.grow(reserve)?;
            *Self::slot(&mut self.spill, key)? = key;
        } else {
            *slot = key;
        }
        self.len = len.saturating_add(1);
        Some(true)
    }
}

#[cfg(test)]
pub(super) fn uses_local(heap: &Heap<'_>, term: TermId) -> bool {
    uses_local_with(heap, term, |words, n| words.try_reserve_exact(n).ok())
}

#[cfg(test)]
#[inline(never)]
pub(super) fn uses_local_with(
    heap: &Heap<'_>,
    term: TermId,
    reserve: impl FnMut(&mut Vec<u64>, usize) -> Option<()>,
) -> bool {
    uses_local_cached(heap, term, None, reserve).0
}

#[inline(never)]
fn uses_local_cached(
    heap: &Heap<'_>,
    term: TermId,
    far: Option<&Far>,
    mut reserve: impl FnMut(&mut Vec<u64>, usize) -> Option<()>,
) -> (bool, bool) {
    if !heap.terms.get(term).uses_bound() {
        return (false, true);
    }
    let mut visited = Visited::new();
    let mut inline = [(term, 0_u32); 128];
    let mut len = 1_usize;
    let mut todo = Vec::new();
    for _ in 0..USES_LOCAL_LIMIT {
        let (id, depth) = if let Some(item) = todo.pop() {
            item
        } else {
            let Some(at) = len.checked_sub(1) else {
                return (false, true);
            };
            let Some(&item) = inline.get(at) else {
                return (true, false);
            };
            len = at;
            item
        };
        let info = heap.terms.get(id);
        if depth == 0
            && id != term
            && info.shared()
            && let Some(used) = far.and_then(|cache| cache.local_get(id))
        {
            if used {
                return (true, true);
            }
            continue;
        }
        if info.shared() {
            match visited.insert(pair(id.0.wrapping_add(1), depth), &mut reserve) {
                Some(false) => continue,
                Some(true) => {}
                None => return (true, false),
            }
        }
        let mut failed = false;
        let mut push = |child, depth: u32| {
            let info = heap.terms.get(child);
            if info.mask & 1_u32.wrapping_shl(depth.min(31)) != 0
                && (depth < 31 || depth < heap.terms.range(child, info))
            {
                if let Some(slot) = inline.get_mut(len) {
                    *slot = (child, depth);
                    len = len.saturating_add(1);
                } else if todo.try_reserve(1).is_ok() {
                    todo.push((child, depth));
                } else {
                    failed = true;
                }
            }
        };
        let inner = depth.saturating_add(1);
        match info.node() {
            Node::BVar(idx) if idx != depth => {}
            Node::Lam(t, b, _) | Node::Pi(t, b, _) => {
                push(b, inner);
                push(t, depth);
            }
            Node::Let(t, v, b) => {
                push(b, inner);
                push(v, depth);
                push(t, depth);
            }
            Node::App(f, x, _) => {
                push(x, depth);
                push(f, depth);
            }
            Node::Proj { value, .. } => push(value, depth),
            _ => return (true, true),
        }
        if failed {
            return (true, false);
        }
    }
    (true, false)
}

pub(super) fn bound<'a>(host: &mut impl Host<'a>, term: TermId, body: bool, _goal: bool) -> bool {
    let info = host.parts().0.terms.get(term);
    if !info.uses_bound() || info.mask & 2 == 0 || info.size() < 31 || !term.is_base() {
        return info.uses_bound();
    }
    let Some((heap, _, far)) = host.memo(body) else {
        return true;
    };
    if !heap.terms.shared(term, heap.terms.get(term)) {
        return true;
    }
    if let Some(used) = far.local_get(term) {
        return used;
    }
    let (used, complete) = uses_local_cached(heap, term, Some(far), |words, n| {
        words.try_reserve_exact(n).ok()
    });
    if complete {
        far.local_insert(term, used);
        used
    } else {
        true
    }
}

#[inline]
pub(super) fn pair_reach(
    heap: &Heap<'_>,
    (term, scope, own): (TermId, &Scope, Val),
    (goal, frame, other): (TermId, &Scope, Val),
) -> Res<Reach> {
    Ok(reach_from(heap, term, scope, own)?.max(reach_from(heap, goal, frame, other)?))
}

#[inline]
pub(super) fn reach_from(heap: &Heap<'_>, term: TermId, scope: &Scope, newest: Val) -> Res<Reach> {
    let level = heap.bound_level(newest);
    if level.is_unique() && near(heap, term) {
        Ok(level)
    } else {
        heap.reach(term, scope)
    }
}

#[inline]
fn near(heap: &Heap<'_>, term: TermId) -> bool {
    term.is_base() && !heap.terms.get(term).uses_far()
}

fn enter_binder<'a>(
    host: &mut impl Host<'a>,
    term: TermId,
    scope: &Scope,
    newest: &mut Val,
    ty: TermId,
    body: TermId,
) -> Res<(LevelId, Scope)> {
    let pi = matches!(host.node(term), Node::Pi(..));
    let used = bound(host, body, true, pi);
    let (level, domain) = host.op(Op::CheckSort(ty, scope, used))?;
    let (heap, _) = host.parts();
    let local = if used {
        let depth = reach_from(heap, term, scope, *newest)?.max(heap.level(domain));
        heap.fresh(depth, domain)?
    } else {
        Val::NONE
    };
    *newest = local;
    Ok((LevelId(level.0), heap.deepen(scope, local)?))
}

fn probe<'a>(host: &mut impl Host<'a>, term: TermId, scope: &Scope, key: &mut Key) -> Res<Inner> {
    if host.memo(false).is_none() {
        return Ok(Inner::Skip);
    }
    let (heap, _) = host.parts();
    let info = heap.terms.get(term);
    if !heap.terms.shared(term, info) {
        return Ok(Inner::Skip);
    }
    match heap.key(term, scope, key) {
        Ok(()) => {}
        Err(code) if code == Code::from(Fail::Nodes) => return Ok(Inner::Skip),
        Err(err) => return Err(err),
    }
    let (ty, value) = host.op(Op::Recalled(key))?;
    if ty != Val::NONE {
        hit(Event::CheckKnown);
        #[cfg(feature = "verify-caches")]
        host.audit(Site::RecallType, &Claim::Typed(term, scope, ty, value));
        return Ok(Inner::Hit(ty, value));
    }
    Ok(Inner::Miss)
}

#[cold]
#[inline(never)]
fn try_grow_push<T>(vec: &mut Vec<T>, item: T) -> bool {
    if vec.try_reserve(1).is_err() || vec.len() == vec.capacity() {
        return false;
    }
    vec.push(item);
    true
}

#[inline]
fn try_push<T>(vec: &mut Vec<T>, item: T) -> bool {
    if vec.len() < vec.capacity() {
        vec.push(item);
        true
    } else {
        try_grow_push(vec, item)
    }
}

#[inline]
fn try_push_res<T>(vec: &mut Vec<T>, item: T) -> Res<()> {
    if try_push(vec, item) {
        Ok(())
    } else {
        Err(Fail::Nodes.into())
    }
}

#[cfg(test)]
fn try_push_with<T>(
    vec: &mut Vec<T>,
    item: T,
    reserve: impl FnOnce(&mut Vec<T>, usize) -> bool,
) -> bool {
    if vec.len() < vec.capacity() || (reserve(vec, 1) && vec.len() < vec.capacity()) {
        vec.push(item);
        true
    } else {
        false
    }
}

const INLINE_DOMAINS: usize = 12;

struct Domains {
    inline: [LevelId; INLINE_DOMAINS],
    spill: Vec<LevelId>,
    len: usize,
}

impl Domains {
    const fn new() -> Self {
        Self {
            inline: [LevelId(0); INLINE_DOMAINS],
            spill: Vec::new(),
            len: 0,
        }
    }

    #[inline]
    fn push(&mut self, level: LevelId) -> Res<()> {
        if let Some(slot) = self.inline.get_mut(self.len) {
            *slot = level;
        } else {
            try_push_res(&mut self.spill, level)?;
        }
        self.len = self.len.saturating_add(1);
        Ok(())
    }

    fn rev(&self) -> impl Iterator<Item = (usize, LevelId)> + '_ {
        let inline = self.inline.iter().take(self.len);
        let all = inline.len().saturating_add(self.spill.len());
        let back = self.spill.iter().rev().chain(inline.rev());
        (0..all).rev().zip(back.copied())
    }
}

fn build_pi_ready_with(
    mut imax: impl FnMut(LevelId, LevelId) -> Res<LevelId>,
    domains: impl Iterator<Item = (usize, LevelId)>,
    mut level: LevelId,
    missed: &mut Vec<(usize, Key)>,
    reserve: impl FnOnce(&mut Vec<(LevelId, Key)>, usize) -> bool,
) -> Res<(LevelId, Vec<(LevelId, Key)>)> {
    let mut ready = Vec::new();
    let can_record = missed.is_empty()
        || (reserve(&mut ready, missed.len()) && ready.capacity() >= missed.len());
    if !can_record {
        missed.clear();
    }
    for (idx, domain) in domains {
        level = imax(domain, level)?;
        if can_record
            && missed.last().is_some_and(|&(at, _)| at == idx)
            && let Some((_, key)) = missed.pop()
            && ready.len() < ready.capacity()
        {
            ready.push((level, key));
        }
    }
    Ok((level, ready))
}

#[inline(never)]
pub(super) fn check_body<'a>(host: &mut impl Host<'a>, term: TermId, scope: &Scope) -> Res<Val> {
    memoized(host, true, |host, missed| {
        check_body_inner(host, term, scope, missed)
    })
}

fn probe_body<'a>(
    host: &mut impl Host<'a>,
    term: TermId,
    scope: &Scope,
    missed: &mut Vec<FitKey>,
) -> Res<bool> {
    let Some((heap, _, _)) = host.memo(true) else {
        return Ok(false);
    };
    let info = heap.terms.get(term);
    if !heap.terms.shared(term, info) {
        return Ok(false);
    }
    let wide = if info.uses_far() {
        !heap.terms.narrow(term)
    } else {
        index(info.mask.count_ones()) > WIDE.saturating_sub(2)
    };
    if wide {
        let info = *info;
        let (heap, _) = host.parts();
        let first = heap.terms.first_copy(term, &info);
        if let Some(cell) = heap.known_thunk(term, first, scope)
            && host.op(Op::Recalled(&Key { cell, ..Key::EMPTY }))?.0 != Val::NONE
        {
            hit(Event::CheckKnown);
            #[cfg(feature = "verify-caches")]
            host.audit(Site::InnerBody, &Claim::Body(term, scope));
            return Ok(true);
        }
    }
    match probe_memo(host, term, scope, None) {
        FitProbe::Hit => {
            hit(Event::CheckKnown);
            #[cfg(feature = "verify-caches")]
            host.audit(Site::InnerBody, &Claim::Body(term, scope));
            return Ok(true);
        }
        FitProbe::Miss(entry) => {
            let _ = try_push(missed, entry);
        }
        FitProbe::Skip => {}
    }
    let mut key = Key::EMPTY;
    Ok(!wide && matches!(probe(host, term, scope, &mut key)?, Inner::Hit(..)))
}

fn check_body_inner<'a>(
    host: &mut impl Host<'a>,
    term: TermId,
    scope: &Scope,
    missed: &mut Vec<FitKey>,
) -> Res<Val> {
    let (mut term, mut scope) = (term, *scope);
    let mut binders = 0_usize;
    let mut newest = Val::NONE;
    let mut hit_tail = false;
    while let Node::Lam(ty, body, _) = host.node(term) {
        if binders > 0 && probe_body(host, term, &scope, missed)? {
            hit_tail = true;
            break;
        }
        let _ = host.op(Op::Tick)?;
        (_, scope) = enter_binder(host, term, &scope, &mut newest, ty, body)?;
        term = body;
        binders = binders.saturating_add(1);
    }
    let fixed = if hit_tail {
        Val::NONE
    } else {
        host.op(Op::Check(term, &scope, false))?.0
    };
    Ok(if binders == 1 { fixed } else { Val::NONE })
}

#[inline(never)]
pub(super) fn check_pi<'a>(
    host: &mut impl Host<'a>,
    term: TermId,
    scope: &Scope,
) -> Res<(LevelId, Vec<(LevelId, Key)>)> {
    let (mut term, mut scope) = (term, *scope);
    let mut domains = Domains::new();
    let mut missed = Vec::new();
    let mut newest = Val::NONE;
    let mut tail_level = None;
    while let Node::Pi(ty, body, _) = host.node(term) {
        if domains.len != 0 {
            let mut key = Key::EMPTY;
            match probe(host, term, &scope, &mut key)? {
                Inner::Hit(known_ty, _) => {
                    let (found, _) = host.op(Op::AsSort(known_ty))?;
                    tail_level = Some(LevelId(found.0));
                    break;
                }
                Inner::Miss => {
                    let _ = try_push(&mut missed, (domains.len, key));
                }
                Inner::Skip => {}
            }
        }
        let _ = host.op(Op::Tick)?;
        let level;
        (level, scope) = enter_binder(host, term, &scope, &mut newest, ty, body)?;
        domains.push(level)?;
        term = body;
    }
    let level = match tail_level {
        Some(level) => level,
        None => LevelId(host.op(Op::CheckSort(term, &scope, false))?.0.0),
    };
    let imax = |domain, level| {
        let (found, _) = host.op(Op::Imax(domain, level))?;
        Ok(LevelId(found.0))
    };
    build_pi_ready_with(imax, domains.rev(), level, &mut missed, |ready, need| {
        ready.try_reserve_exact(need).is_ok()
    })
}

pub(super) fn store_pi<'a>(host: &mut impl Host<'a>, ready: Vec<(LevelId, Key)>) -> Res<()> {
    for (level, key) in ready {
        match host.op(Op::Sort(level)) {
            Ok((ty, _)) => {
                let _ = host.op(Op::Recall(&key, Val::NONE, ty))?;
            }
            Err(code) if code == Code::from(Fail::Nodes) => break,
            Err(err) => return Err(err),
        }
    }
    Ok(())
}

#[inline(never)]
pub(super) fn check_let<'a>(
    host: &mut impl Host<'a>,
    term: TermId,
    scope: &Scope,
    want: bool,
) -> Res<(Val, Val)> {
    let (mut term, mut scope) = (term, *scope);
    let mut missed = Vec::new();
    let mut first = true;
    let mut reused = None;
    while let Node::Let(ty, value, body) = host.node(term) {
        if !first {
            let mut key = Key::EMPTY;
            match probe(host, term, &scope, &mut key)? {
                Inner::Hit(found_ty, found_val) => {
                    if !want || found_val != Val::NONE {
                        reused = Some((found_ty, found_val));
                        break;
                    }
                    let _ = try_push(&mut missed, key);
                }
                Inner::Miss => {
                    let _ = try_push(&mut missed, key);
                }
                Inner::Skip => {}
            }
        }
        first = false;
        let _ = host.op(Op::Tick)?;
        let (_, expected) = host.op(Op::CheckSort(ty, &scope, true))?;
        let (value, _) = host.op(Op::CheckVal(value, &scope, expected, true))?;
        let (heap, _) = host.parts();
        scope = heap.deepen(&scope, value)?;
        term = body;
    }
    let (found_ty, found_val) = match reused {
        Some(found) => found,
        None => host.op(Op::Check(term, &scope, want))?,
    };
    for key in missed {
        let _ = host.op(Op::Recall(&key, found_val, found_ty))?;
    }
    Ok((found_ty, found_val))
}

fn probe_memo<'a>(
    host: &mut impl Host<'a>,
    term: TermId,
    scope: &Scope,
    goal: Option<(TermId, &Scope)>,
) -> FitProbe {
    let Some((heap, memo, far)) = host.memo(goal.is_none()) else {
        return FitProbe::Skip;
    };
    let info = heap.terms.get(term);
    let shared = heap.terms.shared(term, info);
    let (key, val) = if let Some((id, frame)) = goal {
        let other = heap.terms.get(id);
        if !term.is_base() || !id.is_base() || !(shared || heap.terms.shared(id, other)) {
            return FitProbe::Skip;
        }
        let count = info
            .mask
            .count_ones()
            .saturating_add(other.mask.count_ones())
            .saturating_add(u32::from(info.params() != 0))
            .saturating_add(u32::from(other.params() != 0));
        if info.uses_far() || other.uses_far() || count > 2 {
            return far.probe(heap, term, scope, goal);
        }
        if info.closed()
            && other.closed()
            && (info.params() == 0 || scope.root() == 0)
            && (other.params() == 0 || frame.root() == 0)
        {
            (pair(term.0 | TAG, id.0), FIT_CLOSED)
        } else {
            let mut words = [0; 2];
            let mut slots = words.iter_mut();
            for (t, s) in [(info, scope), (other, frame)] {
                if t.params() != 0
                    && let Some(slot) = slots.next()
                {
                    *slot = s.root();
                }
            }
            for (t, s) in [(info, scope), (other, frame)] {
                let mut mask = t.mask;
                while mask != 0 {
                    let Some(slot) = slots.next() else {
                        return FitProbe::Skip;
                    };
                    *slot = heap.peek(s, mask.trailing_zeros()).0;
                    mask &= mask.wrapping_sub(1);
                }
            }
            let [a, b] = words;
            (pair(term.0, id.0 | TAG), pair(a, b))
        }
    } else {
        if !shared || !term.is_base() {
            return FitProbe::Skip;
        }
        let root = if info.params() == 0 { 0 } else { scope.root() };
        if info.uses_far() || info.mask.count_ones() > 2 || root >= TAG {
            return far.probe(heap, term, scope, None);
        }
        let key = pair(term.0 | TAG, root | TAG);
        if info.closed() {
            (key, FIT_BODY_CLOSED)
        } else {
            let mut words = [0; 2];
            let mut mask = info.mask;
            for slot in &mut words {
                if mask == 0 {
                    break;
                }
                let Some(value) = heap.peek(scope, mask.trailing_zeros()).some() else {
                    return FitProbe::Skip;
                };
                *slot = value.0;
                mask &= mask.wrapping_sub(1);
            }
            let [a, b] = words;
            (key, pair(a, b))
        }
    };
    if memo.get(key) == Some(val) {
        FitProbe::Hit
    } else if memo.size() < FITS_INNER_LIMIT {
        FitProbe::Miss(FitKey::Near(key, val))
    } else {
        FitProbe::Skip
    }
}

fn memoized<'a, H: Host<'a>, T>(
    host: &mut H,
    bodies: bool,
    run: impl FnOnce(&mut H, &mut Vec<FitKey>) -> Res<T>,
) -> Res<T> {
    let (regular, deep, regular_live, deep_live) =
        host.memo(bodies).map_or((0, 0, 0, 0), |(_, _, far)| {
            (
                far.regular.buf.len(),
                far.deep.buf.len(),
                far.regular.live,
                far.deep.live,
            )
        });
    let mut missed = Vec::new();
    let result = run(host, &mut missed);
    if let Some((heap, memo, far)) = host.memo(bodies) {
        if result.is_ok() {
            for entry in missed {
                match entry {
                    FitKey::Far {
                        start,
                        end,
                        hash,
                        span,
                    } => {
                        let len = usize::from(span).saturating_add(1);
                        far.arena(len > MAX_KEY).insert(heap, start, end, hash, len);
                    }
                    FitKey::Extra {
                        start,
                        end,
                        hash,
                        logical_overflow,
                    } => {
                        far.deep
                            .insert_extra(heap, start, end, hash, logical_overflow);
                    }
                    FitKey::Near(key, val) if memo.size() < FITS_INNER_LIMIT => memo.set(key, val),
                    FitKey::Near(..) => {}
                }
            }
        }
        far.regular.live = far.regular.live.min(regular_live);
        far.deep.live = far.deep.live.min(deep_live);
        far.regular.buf.truncate(regular);
        far.deep.buf.truncate(deep);
    }
    result
}

pub(super) fn check_against<'a>(
    host: &mut impl Host<'a>,
    (term, closed): (TermId, Val),
    scope: &Scope,
    expected: Val,
) -> Res<()> {
    let start = host.parts().0.vars_len();
    let result = memoized(host, false, |host, missed| {
        check_against_inner(host, (term, closed), scope, expected, missed)
    });
    host.parts().0.truncate_vars(start);
    result
}

fn check_against_inner<'a>(
    host: &mut impl Host<'a>,
    (term, mut closed): (TermId, Val),
    scope: &Scope,
    expected: Val,
    missed: &mut Vec<FitKey>,
) -> Res<()> {
    let (mut term, mut scope, mut expected) = (term, *scope, expected);
    let mut binders = 0_usize;
    while let Node::Lam(..) = host.node(term) {
        expected = host.op(Op::AsPi(expected))?.0;
        let cell = host.parts().0.cell(expected);
        let Cell::Pi { term: goal, .. } = cell else {
            let Node::Lam(ty, body, _) = host.node(term) else {
                return Err(Fail::Invalid.into());
            };
            let _ = host.op(Op::Tick)?;
            closed = Val::NONE;
            let (_, own) = host.op(Op::CheckSort(ty, &scope, true))?;
            let domain = host.op(Op::Domain(expected))?.0;
            if host.op(Op::Conv(own, domain))?.0 == Val::NONE {
                return Err(Fail::Mismatch(own.0).into());
            }
            let (heap, _) = host.parts();
            let level = heap.reach(term, &scope)?.max(heap.level(own));
            let local = heap.fresh(level.max(heap.level(expected)), own)?;
            expected = host.op(Op::Codomain(expected, local))?.0;
            scope = host.parts().0.deepen(&scope, local)?;
            term = body;
            binders = binders.saturating_add(1);
            continue;
        };
        let mut goal = goal;
        let mut frame = host.parts().0.opened(expected)?;
        let (mut own_top, mut goal_top) = (closed, expected);
        closed = Val::NONE;
        while let Node::Lam(ty, body, _) = host.node(term)
            && let Node::Pi(domain, codomain, _) = host.node(goal)
        {
            if binders > 0 {
                match probe_memo(host, term, &scope, Some((goal, &frame))) {
                    FitProbe::Hit => {
                        hit(Event::ExpectFits);
                        #[cfg(feature = "verify-caches")]
                        host.audit(Site::InnerFit, &Claim::Fit((term, &scope), (goal, &frame)));
                        return Ok(());
                    }
                    FitProbe::Miss(entry) => {
                        let _ = try_push(missed, entry);
                    }
                    FitProbe::Skip => {}
                }
            }
            let _ = host.op(Op::Tick)?;
            let used = bound(host, body, false, false) || bound(host, codomain, false, true);
            let (_, own) = host.op(Op::CheckSort(ty, &scope, true))?;
            let _ = host.op(Op::Expect(own, domain, &frame))?;
            let (heap, _) = host.parts();
            let local = if used {
                let level = pair_reach(heap, (term, &scope, own_top), (goal, &frame, goal_top))?;
                heap.fresh(level.max(heap.level(own)), own)?
            } else {
                Val::NONE
            };
            (own_top, goal_top) = (local, local);
            scope = heap.deepen_pair(&scope, &mut frame, local)?;
            term = body;
            goal = codomain;
            binders = binders.saturating_add(1);
        }
        if !matches!(host.node(term), Node::Lam(..) | Node::Let(..)) {
            let found_ty = host.op(Op::Check(term, &scope, false))?.0;
            let _ = host.op(Op::Expect(found_ty, goal, &frame))?;
            return Ok(());
        }
        expected = host.op(Op::Eval(goal, &frame))?.0;
    }
    let _ = host.op(Op::CheckVal(term, &scope, expected, false))?;
    Ok(())
}

#[cfg(test)]
#[path = "inner_memo_test.rs"]
mod inner_memo_test;

#[cfg(test)]
mod alloc_refusal_tests {
    use alloc::vec::Vec;

    use super::{Domains, INLINE_DOMAINS, build_pi_ready_with, try_push_with};
    use crate::level::{LevelArena, LevelId};
    use crate::nbe::fail::{Code, Fail};
    use crate::nbe::recall::Key;
    use crate::nbe::value::Val;

    #[test]
    fn try_push_with_refuses_without_mutating_vec() {
        let mut items: Vec<u32> = Vec::new();
        assert!(!try_push_with(&mut items, 7, |_, _| false));
        assert_eq!(items.len(), 0);
        assert_eq!(items.capacity(), 0);
        assert!(try_push_with(&mut items, 7, |buf, n| buf
            .try_reserve_exact(n)
            .is_ok()));
        assert_eq!(items.as_slice(), &[7]);
        assert!(!try_push_with(&mut items, 8, |_, _| false));
        assert_eq!(items.as_slice(), &[7]);
        assert!(!try_push_with(&mut items, 9, |_, _| true));
        assert_eq!(items.as_slice(), &[7]);
    }

    #[test]
    fn domains_read_back_in_reverse_past_the_inline_buffer() -> Result<(), Code> {
        for len in 0..=INLINE_DOMAINS * 3 {
            let (mut domains, mut model) = (Domains::new(), Vec::new());
            for at in 0..len {
                let level = LevelId(u32::try_from(at).map_err(|_| Fail::Nodes)?);
                domains.push(level)?;
                model.push((at, level));
            }
            model.reverse();
            assert_eq!(domains.len, len);
            assert_eq!(domains.rev().collect::<Vec<_>>(), model);
            assert_eq!(domains.spill.is_empty(), len <= INLINE_DOMAINS);
        }
        Ok(())
    }

    #[test]
    fn check_pi_ready_refusal_preserves_level_and_clears_optional_memo() -> Result<(), Code> {
        let mut levels = LevelArena::new();
        let zero = levels.zero();
        let one = levels.succ(zero).ok_or(Fail::Nodes)?;
        let two = levels.succ(one).ok_or(Fail::Nodes)?;
        let domains = [one, two, zero];
        let k0 = Key {
            cell: Val(11),
            ..Key::EMPTY
        };
        let k2 = Key {
            cell: Val(22),
            ..Key::EMPTY
        };
        let mut missed_refused = alloc::vec![(0_usize, k0), (2_usize, k2)];
        let (lvl_refused, ready_refused) = build_pi_ready_with(
            |a, b| levels.mk_imax(a, b).ok_or_else(|| Fail::Nodes.into()),
            domains.iter().copied().enumerate().rev(),
            one,
            &mut missed_refused,
            |_, _| false,
        )?;
        assert!(ready_refused.is_empty());
        assert!(missed_refused.is_empty());

        let mut missed_short = alloc::vec![(0_usize, k0), (2_usize, k2)];
        let (lvl_short, ready_short) = build_pi_ready_with(
            |a, b| levels.mk_imax(a, b).ok_or_else(|| Fail::Nodes.into()),
            domains.iter().copied().enumerate().rev(),
            one,
            &mut missed_short,
            |buf, _| buf.try_reserve_exact(1).is_ok(),
        )?;
        assert_eq!(lvl_short, lvl_refused);
        assert!(ready_short.is_empty());

        let mut missed_ok = alloc::vec![(0_usize, k0), (2_usize, k2)];
        let (lvl_ok, ready_ok) = build_pi_ready_with(
            |a, b| levels.mk_imax(a, b).ok_or_else(|| Fail::Nodes.into()),
            domains.iter().copied().enumerate().rev(),
            one,
            &mut missed_ok,
            |buf, n| buf.try_reserve_exact(n).is_ok(),
        )?;
        assert_eq!(lvl_ok, lvl_refused);
        assert_eq!(ready_ok.len(), 2);
        assert_eq!(ready_ok.first().map(|(_, k)| k.cell), Some(Val(22)));
        assert_eq!(ready_ok.get(1).map(|(_, k)| k.cell), Some(Val(11)));
        assert!(missed_ok.is_empty());
        let inner = levels.mk_imax(two, one).ok_or(Fail::Nodes)?;
        let expected = LevelId(levels.mk_imax(one, inner).ok_or(Fail::Nodes)?.0);
        assert_eq!(lvl_ok, expected);
        Ok(())
    }

    #[test]
    fn optional_missed_refusal_keeps_indices_strictly_increasing() {
        let mut missed: Vec<(usize, Key)> = Vec::new();
        for idx in 0..8_usize {
            let allow = idx % 2 == 0;
            let key = Key {
                cell: Val(u32::try_from(idx).unwrap_or(0)),
                ..Key::EMPTY
            };
            let _ = try_push_with(&mut missed, (idx, key), |buf, n| {
                allow && buf.try_reserve_exact(n).is_ok()
            });
        }
        for pair in missed.windows(2) {
            if let [a, b] = pair {
                assert!(a.0 < b.0);
            }
        }
        assert!(missed.iter().all(|&(idx, _)| idx < 8));
    }
}
