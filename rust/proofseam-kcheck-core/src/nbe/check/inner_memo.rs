use alloc::vec::Vec;

use super::super::fail::{Code, Fail, Res};
use super::super::recall::Key;
use super::super::table::{Memo, pair};
use super::super::tally::{Event, hit};
use super::super::term::{Node, TermId};
use super::super::value::{Cell, Heap, Scope, Val};
use crate::level::{LevelArena, LevelId};

const TAG: u32 = 1_u32 << 31;
const FIT_BODY_CLOSED: u64 = 1;
const FIT_CLOSED: u64 = 2;
pub(super) const FITS_INNER_LIMIT: usize = 1 << 18;

enum Inner {
    Skip,
    Hit(Val, Val),
    Miss,
}

#[derive(Clone, Copy)]
pub(super) struct FitKey {
    pub(super) key: u64,
    pub(super) val: u64,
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
    CheckSort(TermId, &'s Scope, bool),
    CheckVal(TermId, &'s Scope, Val, bool),
    Recalled(&'s Key),
    Recall(&'s Key, Val, Val),
}

pub(super) trait Host<'a> {
    fn parts(&mut self) -> (&mut Heap<'a>, &mut LevelArena);
    fn memo(&mut self, bodies: bool) -> (&mut Memo, bool);
    fn node(&self, term: TermId) -> Node;
    fn op(&mut self, op: Op<'_>) -> Res<(Val, Val)>;
}

fn enter_binder<'a>(
    host: &mut impl Host<'a>,
    term: TermId,
    scope: &Scope,
    ty: TermId,
    body: TermId,
) -> Res<(LevelId, Scope)> {
    let used = host.parts().0.terms.get(body).uses_bound();
    let (level, domain) = host.op(Op::CheckSort(ty, scope, used))?;
    let (heap, _) = host.parts();
    let local = if heap.terms.get(body).uses_bound() {
        let depth = heap.reach(term, scope)?.max(heap.level(domain));
        heap.local(depth, domain)?
    } else {
        Val::NONE
    };
    Ok((LevelId(level.0), heap.deepen(scope, local)?))
}

fn probe<'a>(host: &mut impl Host<'a>, term: TermId, scope: &Scope, key: &mut Key) -> Res<Inner> {
    if !host.memo(false).1 {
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
        return Ok(Inner::Hit(ty, value));
    }
    Ok(Inner::Miss)
}

pub(super) fn check_body<'a>(host: &mut impl Host<'a>, term: TermId, scope: &Scope) -> Res<Val> {
    let (mut term, mut scope) = (term, *scope);
    let mut binders = 0_usize;
    let mut hit_tail = false;
    let mut missed = Vec::new();
    while let Node::Lam(ty, body) = host.node(term) {
        if binders > 0 {
            match probe_memo(host, true, Event::CheckKnown, |heap| {
                build_body_key(heap, term, &scope)
            }) {
                FitProbe::Hit => {
                    hit_tail = true;
                    break;
                }
                FitProbe::Miss(entry) => missed.push(entry),
                FitProbe::Skip => {}
            }
            let mut key = Key::EMPTY;
            if matches!(probe(host, term, &scope, &mut key)?, Inner::Hit(..)) {
                hit_tail = true;
                break;
            }
        }
        let _ = host.op(Op::Tick)?;
        (_, scope) = enter_binder(host, term, &scope, ty, body)?;
        term = body;
        binders = binders.saturating_add(1);
    }
    let fixed = if hit_tail {
        Val::NONE
    } else {
        host.op(Op::Check(term, &scope, false))?.0
    };
    commit_fits(host, true, &mut missed);
    Ok(if binders == 1 { fixed } else { Val::NONE })
}

pub(super) fn check_pi<'a>(
    host: &mut impl Host<'a>,
    term: TermId,
    scope: &Scope,
) -> Res<(LevelId, Vec<(LevelId, Key)>)> {
    let (mut term, mut scope) = (term, *scope);
    let mut domains = Vec::new();
    let mut missed = Vec::new();
    let mut tail_level = None;
    while let Node::Pi(ty, body) = host.node(term) {
        if !domains.is_empty() {
            let mut key = Key::EMPTY;
            match probe(host, term, &scope, &mut key)? {
                Inner::Hit(known_ty, _) => {
                    let (found, _) = host.op(Op::AsSort(known_ty))?;
                    tail_level = Some(LevelId(found.0));
                    break;
                }
                Inner::Miss => missed.push((domains.len(), key)),
                Inner::Skip => {}
            }
        }
        let _ = host.op(Op::Tick)?;
        let level;
        (level, scope) = enter_binder(host, term, &scope, ty, body)?;
        domains.push(level);
        term = body;
    }
    let mut level = match tail_level {
        Some(level) => level,
        None => LevelId(host.op(Op::CheckSort(term, &scope, false))?.0.0),
    };
    let mut ready = Vec::with_capacity(missed.len());
    for (idx, &domain) in domains.iter().enumerate().rev() {
        let (_, levels) = host.parts();
        level = levels.mk_imax(domain, level).ok_or(Fail::Nodes)?;
        if missed.last().is_some_and(|&(at, _)| at == idx)
            && let Some((_, key)) = missed.pop()
        {
            ready.push((level, key));
        }
    }
    Ok((level, ready))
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
                    missed.push(key);
                }
                Inner::Miss => missed.push(key),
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

fn build_fit_key(
    heap: &Heap<'_>,
    term: TermId,
    scope: &Scope,
    goal: TermId,
    frame: &Scope,
) -> Option<FitKey> {
    let tinfo = heap.terms.get(term);
    let ginfo = heap.terms.get(goal);
    if !(heap.terms.shared(term, tinfo) || heap.terms.shared(goal, ginfo)) {
        return None;
    }
    if term.0 >= TAG || goal.0 >= TAG {
        return None;
    }
    let root_l = if tinfo.params() == 0 { 0 } else { scope.root() };
    let root_r = if ginfo.params() == 0 { 0 } else { frame.root() };
    if tinfo.closed() && ginfo.closed() && root_l == 0 && root_r == 0 {
        return Some(FitKey {
            key: pair(term.0 | TAG, goal.0),
            val: FIT_CLOSED,
        });
    }
    if tinfo.uses_far() || ginfo.uses_far() {
        return None;
    }
    let mut words = [0_u32; 2];
    let mut used = 0_usize;
    let mut push = |word: u32| -> Option<()> {
        *words.get_mut(used)? = word;
        used = used.saturating_add(1);
        Some(())
    };
    if tinfo.params() != 0 {
        push(root_l)?;
    }
    if ginfo.params() != 0 {
        push(root_r)?;
    }
    let mut mask = tinfo.mask;
    while mask != 0 {
        push(heap.peek(scope, mask.trailing_zeros()).0)?;
        mask &= mask.wrapping_sub(1);
    }
    let mut gmask = ginfo.mask;
    while gmask != 0 {
        push(heap.peek(frame, gmask.trailing_zeros()).0)?;
        gmask &= gmask.wrapping_sub(1);
    }
    let [w0, w1] = words;
    Some(FitKey {
        key: pair(term.0, goal.0 | TAG),
        val: pair(w0, w1),
    })
}

fn build_body_key(heap: &Heap<'_>, term: TermId, scope: &Scope) -> Option<FitKey> {
    let tinfo = heap.terms.get(term);
    if !heap.terms.shared(term, tinfo) || term.0 >= TAG || tinfo.uses_far() {
        return None;
    }
    let root = if tinfo.params() == 0 { 0 } else { scope.root() };
    if root >= TAG {
        return None;
    }
    let key = pair(term.0 | TAG, root | TAG);
    if tinfo.closed() {
        return Some(FitKey {
            key,
            val: FIT_BODY_CLOSED,
        });
    }
    let mut words = [0_u32; 2];
    let mut used = 0_usize;
    let mut mask = tinfo.mask;
    while mask != 0 {
        let slot = words.get_mut(used)?;
        let value = heap.peek(scope, mask.trailing_zeros());
        if value == Val::NONE {
            return None;
        }
        *slot = value.0;
        used = used.saturating_add(1);
        mask &= mask.wrapping_sub(1);
    }
    let [w0, w1] = words;
    Some(FitKey {
        key,
        val: pair(w0, w1),
    })
}

fn probe_memo<'a>(
    host: &mut impl Host<'a>,
    bodies: bool,
    event: Event,
    make: impl FnOnce(&Heap<'_>) -> Option<FitKey>,
) -> FitProbe {
    let (memo, enabled) = host.memo(bodies);
    if !enabled {
        return FitProbe::Skip;
    }
    let can_write = memo.size() < FITS_INNER_LIMIT;
    let Some(entry) = make(host.parts().0) else {
        return FitProbe::Skip;
    };
    if host.memo(bodies).0.get(entry.key) == Some(entry.val) {
        hit(event);
        return FitProbe::Hit;
    }
    if can_write {
        FitProbe::Miss(entry)
    } else {
        FitProbe::Skip
    }
}

fn probe_fit<'a>(
    host: &mut impl Host<'a>,
    term: TermId,
    scope: &Scope,
    goal: TermId,
    frame: &Scope,
) -> FitProbe {
    probe_memo(host, false, Event::ExpectFits, |heap| {
        build_fit_key(heap, term, scope, goal, frame)
    })
}

fn commit_fits<'a>(host: &mut impl Host<'a>, bodies: bool, missed: &mut Vec<FitKey>) {
    if missed.is_empty() {
        return;
    }
    let (memo, enabled) = host.memo(bodies);
    if !enabled {
        missed.clear();
        return;
    }
    for entry in missed.drain(..) {
        if memo.size() >= FITS_INNER_LIMIT {
            break;
        }
        memo.set(entry.key, entry.val);
    }
}

pub(super) fn check_against<'a>(
    host: &mut impl Host<'a>,
    term: TermId,
    scope: &Scope,
    expected: Val,
) -> Res<()> {
    let start = host.parts().0.vars_len();
    let mut missed = Vec::new();
    let result = check_against_inner(host, term, scope, expected, &mut missed);
    host.parts().0.truncate_vars(start);
    result?;
    commit_fits(host, false, &mut missed);
    Ok(())
}

fn check_against_inner<'a>(
    host: &mut impl Host<'a>,
    term: TermId,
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
            let Node::Lam(ty, body) = host.node(term) else {
                return Err(Fail::Invalid.into());
            };
            let _ = host.op(Op::Tick)?;
            let (_, own) = host.op(Op::CheckSort(ty, &scope, true))?;
            let domain = host.op(Op::Domain(expected))?.0;
            if host.op(Op::Conv(own, domain))?.0 == Val::NONE {
                return Err(Fail::Mismatch(own.0).into());
            }
            let (heap, _) = host.parts();
            let level = heap.reach(term, &scope)?.max(heap.level(own));
            let local = heap.local(level.max(heap.level(expected)), own)?;
            expected = host.op(Op::Codomain(expected, local))?.0;
            scope = host.parts().0.deepen(&scope, local)?;
            term = body;
            binders = binders.saturating_add(1);
            continue;
        };
        let mut goal = goal;
        let mut frame = host.parts().0.opened(expected)?;
        while let Node::Lam(ty, body) = host.node(term)
            && let Node::Pi(domain, codomain) = host.node(goal)
        {
            if binders > 0 {
                match probe_fit(host, term, &scope, goal, &frame) {
                    FitProbe::Hit => return Ok(()),
                    FitProbe::Miss(entry) => missed.push(entry),
                    FitProbe::Skip => {}
                }
            }
            let _ = host.op(Op::Tick)?;
            let used = {
                let (heap, _) = host.parts();
                heap.terms.get(body).uses_bound() || heap.terms.get(codomain).uses_bound()
            };
            let (_, own) = host.op(Op::CheckSort(ty, &scope, true))?;
            let _ = host.op(Op::Expect(own, domain, &frame))?;
            let (heap, _) = host.parts();
            let local = if used {
                let level = heap
                    .reach(term, &scope)?
                    .max(heap.reach(goal, &frame)?)
                    .max(heap.level(own));
                heap.local(level, own)?
            } else {
                Val::NONE
            };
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
