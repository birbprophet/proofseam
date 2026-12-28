use alloc::vec::Vec;

use super::super::fail::{Code, Fail, Res};
use super::super::recall::{Found, Key, Recall, SoftFar, WIDE};
use super::super::table::{hash1, pair};
use super::super::tally::{Event, hit};
use super::super::term::{Term, TermId};
use super::super::value::{Cell, Heap, Scope, Val};
use crate::level::NameId;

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

fn fill_far_key(
    heap: &Heap<'_>,
    first: TermId,
    info: &Term,
    range: u32,
    scope: &Scope,
    buf: &mut Vec<u32>,
) -> u32 {
    let near_mask = info.mask & !FAR_BIT;
    let root = if info.params() == 0 { 0 } else { scope.root() };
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
    hash1(state)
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

fn dispatch_far<'a>(host: &mut impl Host<'a>, term: TermId, scope: &Scope, op: Op) -> Res<Val> {
    hit(Event::EvalShared);
    let (deep, base, first, info, range) = {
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
        let (sf, max_key) = if deep {
            (&mut recall.soft_deep, DEEP_MAX_KEY)
        } else {
            (&mut recall.soft_far, FAR_MAX_KEY)
        };
        if needed > max_key || sf.buf.len().saturating_add(needed) > sf.buf_cap() {
            return run(host, scope, op);
        }
        let first = heap.terms.first_copy(term, &info);
        let base = sf.buf.len();
        sf.buf.reserve(needed);
        let hash = fill_far_key(heap, first, &info, range, scope, &mut sf.buf);
        let known = sf
            .buf
            .get(base..)
            .map_or(Val::NONE, |key| sf.find(key, hash));
        sf.buf.truncate(base);
        if known != Val::NONE {
            hit(Event::EvalSharedHit);
            return Ok(known);
        }
        (deep, base, first, info, range)
    };
    let value = run(host, scope, op)?;
    let (heap, recall, on, pending) = host.parts();
    if !on {
        return Ok(value);
    }
    let sf = if deep {
        &mut recall.soft_deep
    } else {
        &mut recall.soft_far
    };
    let hash = fill_far_key(heap, first, &info, range, scope, &mut sf.buf);
    let evicted = store_far(sf, (base, sf.buf.len()), hash, value, pending);
    sf.buf.truncate(base);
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
