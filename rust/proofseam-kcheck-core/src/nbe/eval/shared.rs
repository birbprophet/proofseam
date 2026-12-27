use alloc::vec;
use alloc::vec::Vec;

use super::super::fail::{Code, Fail, Res};
use super::super::recall::{Found, Key, Recall, SoftFar, WIDE};
use super::super::table::{hash1, index, pair};
use super::super::tally::{Event, hit};
use super::super::term::{Term, TermId};
use super::super::value::{Cell, Heap, Scope, Val};
use crate::level::NameId;

const LARGE: u32 = 8;
const FAR_BIT: u32 = 1 << 31;
const NEAR_VARS: u32 = 31;
const FAR_START: usize = 1 << 8;
const FAR_CAP: usize = 1 << 12;
const FAR_WORDS_CAP: usize = 1 << 18;
const FAR_MAX_RANGE: u32 = 512;
const FAR_MAX_KEY: usize = 512;
const FAR_BUF_CAP: usize = 1 << 16;
const FAR_PROBE: usize = 8;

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

fn fill_far_key(
    heap: &Heap<'_>,
    first: TermId,
    info: &Term,
    range: u32,
    scope: &Scope,
    buf: &mut Vec<u32>,
) -> Option<u32> {
    let near_mask = info.mask & !FAR_BIT;
    let far_count = if info.uses_far() {
        range.saturating_sub(NEAR_VARS)
    } else {
        0
    };
    let needed = 2_usize
        .saturating_add(usize::try_from(near_mask.count_ones()).ok()?)
        .saturating_add(usize::try_from(far_count).ok()?);
    if needed > FAR_MAX_KEY || buf.len().saturating_add(needed) > FAR_BUF_CAP {
        return None;
    }
    let root = if info.params() == 0 { 0 } else { scope.root() };
    buf.reserve(needed);
    buf.push(first.0);
    buf.push(root);
    let mut state = pair(first.0, root);
    let mut mask = near_mask;
    while mask != 0 {
        let value = heap.peek(scope, mask.trailing_zeros()).0;
        buf.push(value);
        state = mix(state, u64::from(value));
        mask &= mask.wrapping_sub(1);
    }
    if info.uses_far() {
        for idx in NEAR_VARS..range {
            let value = heap.peek(scope, idx).0;
            buf.push(value);
            state = mix(state, u64::from(value));
        }
    }
    Some(hash1(state))
}

fn find_far(sf: &SoftFar, key: &[u32], hash: u32) -> Val {
    let cap = sf.slots.len();
    if sf.len == 0 || cap == 0 {
        return Val::NONE;
    }
    let mask = cap.wrapping_sub(1);
    let home = index(hash) & mask;
    for offset in 0..cap.min(FAR_PROBE) {
        let Some(&[slot_hash, off, len, val]) = sf.slots.get(home.wrapping_add(offset) & mask)
        else {
            break;
        };
        if len == 0 || slot_hash != hash {
            continue;
        }
        let start = index(off);
        let end = start.saturating_add(index(len));
        if sf.words.get(start..end) == Some(key) {
            return Val(val);
        }
    }
    Val::NONE
}

#[cold]
fn grow_far_slots(slots: &mut Vec<[u32; 4]>, noted: &mut Vec<u32>, len: &mut usize) {
    for slot in noted.drain(..) {
        if let Some(entry) = slots.get_mut(index(slot))
            && entry[2] != 0
        {
            entry[2] = 0;
            *len = len.saturating_sub(1);
        }
    }
    let next = if slots.is_empty() {
        FAR_START
    } else {
        let Some(doubled) = slots.len().checked_mul(2) else {
            return;
        };
        if doubled > FAR_CAP {
            return;
        }
        doubled
    };
    let old = core::mem::replace(slots, vec![[0; 4]; next]);
    let mask = next.wrapping_sub(1);
    let window = next.min(FAR_PROBE);
    let mut live = 0_usize;
    for slot in old {
        if slot[2] == 0 {
            continue;
        }
        let home = index(slot[0]) & mask;
        let mut placed = false;
        for offset in 0..window {
            if let Some(dst) = slots.get_mut(home.wrapping_add(offset) & mask)
                && dst[2] == 0
            {
                *dst = slot;
                live = live.saturating_add(1);
                placed = true;
                break;
            }
        }
        if !placed && let Some(dst) = slots.get_mut(home) {
            *dst = slot;
        }
    }
    *len = live;
}

pub(super) fn store_far(
    sf: &mut SoftFar,
    span: (usize, usize),
    hash: u32,
    value: Val,
    pending: bool,
) {
    if value == Val::NONE {
        return;
    }
    let Some(key) = sf.buf.get(span.0..span.1) else {
        return;
    };
    let Ok(key_len) = u32::try_from(key.len()) else {
        return;
    };
    if sf.words.len().saturating_add(key.len()) > FAR_WORDS_CAP {
        sf.slots.fill([0; 4]);
        sf.words.clear();
        sf.noted.clear();
        sf.len = 0;
    }
    if sf.slots.is_empty()
        || (sf.slots.len() < FAR_CAP
            && sf.len.saturating_mul(4) >= sf.slots.len().saturating_mul(3))
    {
        grow_far_slots(&mut sf.slots, &mut sf.noted, &mut sf.len);
    }
    let cap = sf.slots.len();
    if cap == 0 {
        return;
    }
    let mask = cap.wrapping_sub(1);
    let home = index(hash) & mask;
    let mut free = None;
    for offset in 0..cap.min(FAR_PROBE) {
        let at = home.wrapping_add(offset) & mask;
        let Some(entry) = sf.slots.get_mut(at) else {
            break;
        };
        if entry[2] == 0 {
            if free.is_none() {
                free = Some(at);
            }
            continue;
        }
        if entry[0] == hash && entry[2] == key_len {
            let start = index(entry[1]);
            let end = start.saturating_add(index(entry[2]));
            if sf.words.get(start..end) == Some(key) {
                entry[3] = value.0;
                if pending && let Ok(slot) = u32::try_from(at) {
                    sf.noted.push(slot);
                }
                return;
            }
        }
    }
    let Ok(off) = u32::try_from(sf.words.len()) else {
        return;
    };
    let (target, fresh) = free.map_or((home, false), |at| (at, true));
    let Some(dst) = sf.slots.get_mut(target) else {
        return;
    };
    sf.words.extend_from_slice(key);
    *dst = [hash, off, key_len, value.0];
    if fresh {
        sf.len = sf.len.saturating_add(1);
    }
    if pending && let Ok(slot) = u32::try_from(target) {
        sf.noted.push(slot);
    }
}

fn dispatch_far<'a>(host: &mut impl Host<'a>, term: TermId, scope: &Scope, op: Op) -> Res<Val> {
    hit(Event::EvalShared);
    let (base, end, hash) = {
        let (heap, recall, _, _) = host.parts();
        let info = *heap.terms.get(term);
        let range = heap.terms.range(term, &info);
        if range > FAR_MAX_RANGE {
            return run(host, scope, op);
        }
        heap.reach(term, scope)?;
        let first = heap.terms.first_copy(term, &info);
        let base = recall.soft_far.buf.len();
        let Some(hash) = fill_far_key(heap, first, &info, range, scope, &mut recall.soft_far.buf)
        else {
            recall.soft_far.buf.truncate(base);
            return run(host, scope, op);
        };
        let end = recall.soft_far.buf.len();
        let known = recall
            .soft_far
            .buf
            .get(base..end)
            .map_or(Val::NONE, |key| find_far(&recall.soft_far, key, hash));
        if known != Val::NONE {
            recall.soft_far.buf.truncate(base);
            hit(Event::EvalSharedHit);
            return Ok(known);
        }
        (base, end, hash)
    };
    let result = run(host, scope, op);
    let (_, recall, on, pending) = host.parts();
    if on && let Ok(value) = result {
        let live = recall.soft_far.len;
        store_far(&mut recall.soft_far, (base, end), hash, value, pending);
        if live != 0 && recall.soft_far.len <= live {
            recall.evictions = recall.evictions.wrapping_add(1);
        }
    }
    recall.soft_far.buf.truncate(base);
    result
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
