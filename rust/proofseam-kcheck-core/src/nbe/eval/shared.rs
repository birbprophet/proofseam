use alloc::vec::Vec;

use super::super::fail::{Code, Fail, Res};
use super::super::recall::{Found, Key, Recall, SoftFar, WIDE};
use super::super::table::{hash1, index, pair, split};
use super::super::tally::{Event, hit};
use super::super::term::{Term, TermId};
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

#[derive(Clone, Copy)]
pub(super) enum Op {
    App(TermId, TermId),
    Let(TermId, TermId),
    Proj(NameId, u32, TermId),
}

pub(super) enum Req<'s> {
    Eval(TermId, &'s Scope),
    EvalApp(TermId, TermId, &'s Scope),
    Enter,
    Leave,
}

pub(super) trait Host<'a> {
    fn parts(&mut self) -> (&mut Heap<'a>, &mut Recall, bool, bool);
    fn req(&mut self, req: Req<'_>) -> Res<Val>;
}

#[inline]
pub(super) const fn eligible(enabled: bool, info: &Term, shared: bool) -> bool {
    enabled && info.size() > LARGE && !info.closed() && shared
}

#[inline]
fn fits_inline(info: &Term) -> bool {
    !info.uses_far()
        && usize::try_from(info.mask.count_ones()).is_ok_and(|n| n <= WIDE.saturating_sub(2))
}

#[inline]
const fn mix(state: u64, value: u64) -> u64 {
    (state.rotate_left(29) ^ value).wrapping_mul(0x9e37_79b9_7f4a_7c15)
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
        .chain(NEAR_VARS..self.far_end)
        .map(move |idx| heap.peek(scope, idx).0)
    }

    fn fill(&self, heap: &Heap<'_>, scope: &Scope, buf: &mut Vec<u32>) -> u32 {
        buf.push(self.first.0);
        buf.push(self.root);
        let mut state = pair(self.first.0, self.root);
        for value in self.captures(heap, scope) {
            buf.push(value);
            state = mix(state, u64::from(value));
        }
        hash1(state)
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
}

#[derive(Clone, Copy)]
struct SpillStamp {
    live_words: u32,
    evictions: u64,
}

impl SpillStamp {
    fn find(self, scratch: &[u32], key: &FarKey, heap: &Heap<'_>, scope: &Scope) -> Val {
        if let [_, live, high, low, value, first, root, saved @ ..] = scratch
            && self.live_words == *live
            && self.evictions == pair(*high, *low)
            && key.first.0 == *first
            && key.root == *root
            && key.captures(heap, scope).eq(saved.iter().copied())
        {
            return Val(*value);
        }
        Val::NONE
    }

    fn save(self, buf: &mut Vec<u32>, value: Val, key: &FarKey, heap: &Heap<'_>, scope: &Scope) {
        let (high, low) = split(self.evictions);
        buf.reserve_exact(key.needed.saturating_add(4));
        buf.extend_from_slice(&[self.live_words, high, low, value.0, key.first.0, key.root]);
        buf.extend(key.captures(heap, scope));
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
        key: &FarKey,
        heap: &Heap<'_>,
        scope: &Scope,
        evictions: u64,
    ) -> FarProbe {
        let parent =
            sf.buf.first().copied().filter(|word| {
                word & ACTIVE_FRAME != 0 && index(word & LIVE_WORDS) <= sf.buf_cap()
            });
        let live_words = parent.map_or(sf.buf.len(), |word| index(word & LIVE_WORDS));
        let next = live_words.saturating_add(key.needed);
        let spill = next > sf.buf_cap();
        let Ok(depth) = u32::try_from(if spill { live_words } else { next }) else {
            return FarProbe::Skip;
        };
        let spill = spill.then_some(SpillStamp {
            live_words: depth,
            evictions,
        });
        let known = if let Some(stamp) = spill {
            stamp.find(&sf.buf, key, heap, scope)
        } else {
            if parent.is_some() {
                sf.buf.truncate(1);
            }
            let base = sf.buf.len();
            sf.buf.reserve_exact(key.needed);
            let hash = key.fill(heap, scope, &mut sf.buf);
            let found = sf
                .buf
                .get(base..)
                .map_or(Val::NONE, |words| sf.find(words, hash));
            sf.buf.truncate(base);
            found
        };
        if known != Val::NONE {
            return FarProbe::Hit(known);
        }
        let prefix = if parent.is_none() && !sf.buf.is_empty() {
            core::mem::take(&mut sf.buf)
        } else {
            Vec::new()
        };
        sf.buf.clear();
        sf.buf.push(ACTIVE_FRAME | depth);
        FarProbe::Miss(Self {
            parent,
            prefix,
            spill,
        })
    }

    fn restore(self, sf: &mut SoftFar) -> bool {
        let clean = sf.buf.first().is_some_and(|word| word & INVALIDATED == 0);
        sf.buf.clear();
        if let Some(parent) = self.parent {
            sf.buf
                .push(if clean { parent } else { parent | INVALIDATED });
        } else if !self.prefix.is_empty() {
            sf.buf = self.prefix;
        }
        clean
    }
}

const fn far_table(recall: &mut Recall, deep: bool) -> &mut SoftFar {
    if deep {
        &mut recall.soft_deep
    } else {
        &mut recall.soft_far
    }
}

fn dispatch_far<'a>(host: &mut impl Host<'a>, term: TermId, scope: &Scope, op: Op) -> Res<Val> {
    hit(Event::EvalShared);
    let (deep, frame, key) = {
        let (heap, recall, _, _) = host.parts();
        let info = *heap.terms.get(term);
        let range = heap.terms.range(term, &info);
        if range > DEEP_MAX_RANGE {
            return run(host, scope, op);
        }
        heap.reach(term, scope)?;
        let Some(needed) = needed_far_key(&info, range) else {
            return run(host, scope, op);
        };
        let deep = range > FAR_MAX_RANGE || needed > FAR_MAX_KEY;
        let evictions = recall.evictions;
        let sf = far_table(recall, deep);
        let base = sf.buf.len();
        if needed > DEEP_MAX_KEY || base.saturating_add(needed) > sf.buf_cap() {
            return run(host, scope, op);
        }
        let key = FarKey {
            first: heap.terms.first_copy(term, &info),
            root: if info.params() == 0 { 0 } else { scope.root() },
            near: info.mask & !FAR_BIT,
            far_end: if info.uses_far() { range } else { 0 },
            needed,
        };
        let frame = match FarFrame::probe(sf, &key, heap, scope, evictions) {
            FarProbe::Hit(value) => {
                hit(Event::EvalSharedHit);
                return Ok(value);
            }
            FarProbe::Skip => return run(host, scope, op),
            FarProbe::Miss(frame) => frame,
        };
        (deep, frame, key)
    };
    let result = run(host, scope, op);
    let (heap, recall, on, pending) = host.parts();
    let evictions = recall.evictions;
    let sf = far_table(recall, deep);
    let spill = frame.spill;
    let clean = frame.restore(sf);
    let value = result?;
    if !on {
        return Ok(value);
    }
    if let Some(stamp) = spill {
        if clean && stamp.evictions == evictions {
            stamp.save(&mut sf.buf, value, &key, heap, scope);
        }
        return Ok(value);
    }
    let base = sf.buf.len();
    let hash = key.fill(heap, scope, &mut sf.buf);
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

#[inline]
pub(super) fn dispatch<'a>(
    host: &mut impl Host<'a>,
    term: TermId,
    scope: &Scope,
    op: Op,
    inline_only: bool,
) -> Res<Val> {
    let (heap, _, enabled, _) = host.parts();
    let info = heap.terms.get(term);
    let shared = heap.terms.shared(term, info);
    if !eligible(enabled, info, shared) {
        return run(host, scope, op);
    }
    if inline_only && !fits_inline(info) {
        return dispatch_far(host, term, scope, op);
    }
    hit(Event::EvalShared);
    let mut key = Key::EMPTY;
    let (heap, _, _, _) = host.parts();
    match heap.key(term, scope, &mut key) {
        Ok(()) => {}
        Err(err) if inline_only && err == Code::from(Fail::Nodes) => return run(host, scope, op),
        Err(err) => return Err(err),
    }
    let (_, recall, _, _) = host.parts();
    let known = if inline_only {
        recall.find_soft(&key)
    } else {
        recall.find(&key).value
    };
    if known != Val::NONE {
        hit(Event::EvalSharedHit);
        return Ok(known);
    }
    let value = run(host, scope, op)?;
    let (_, recall, on, pending) = host.parts();
    if on && inline_only {
        recall.store_soft(&key, value, pending);
    } else if on {
        let found = Found {
            value,
            ty: Val::NONE,
        };
        recall.store(&key, found, pending);
    }
    Ok(value)
}

#[inline]
fn run<'a>(host: &mut impl Host<'a>, scope: &Scope, op: Op) -> Res<Val> {
    match op {
        Op::App(f, x) => host.req(Req::EvalApp(f, x, scope)),
        Op::Let(value, body) => {
            let base = host.parts().0.vars_len();
            let _ = host.req(Req::Enter)?;
            let result = (|| {
                let value = host.req(Req::Eval(value, scope))?;
                let inner = host.parts().0.bind(scope, value)?;
                host.req(Req::Eval(body, &inner))
            })();
            let _ = host.req(Req::Leave);
            host.parts().0.truncate_vars(base);
            result
        }
        Op::Proj(name, idx, value) => {
            let _ = host.req(Req::Enter)?;
            let value = host.req(Req::Eval(value, scope));
            let _ = host.req(Req::Leave);
            let value = value?;
            host.parts().0.make(Cell::Proj { name, idx, value })
        }
    }
}
