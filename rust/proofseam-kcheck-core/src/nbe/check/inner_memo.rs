use alloc::vec::Vec;

use super::super::fail::{Code, Fail, Res};
use super::super::recall::Key;
use super::super::table::pair;
use super::super::tally::{Event, hit};
use super::super::term::{Node, TermId};
use super::super::value::{Cell, Heap, Scope, Shape, Val};
use crate::level::{LevelArena, LevelId};

const LARGE: u32 = 8;
const TAG: u32 = 1_u32 << 31;
const FIT_VAL: u32 = 1;
const FIT_CLOSED: u32 = 2;
const FIT_SEEN: u32 = 3;
pub(super) const FITS_INNER_LIMIT: usize = 1 << 18;

enum Inner {
    Skip,
    Hit(Val, Val),
    Miss,
}

enum FitWrite {
    Closed(u64),
    Val(u64),
    Seen(u64),
}

enum FitProbe {
    Skip,
    Hit,
    Miss(FitWrite),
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
    CacheOn,
    Recalled(&'s Key),
    Recall(&'s Key, Val, Val),
    FitGet(u64),
    FitSet(u64, u32),
}

pub(super) trait Host<'a> {
    fn parts(&mut self) -> (&mut Heap<'a>, &mut LevelArena);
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
    if host.op(Op::CacheOn)?.0 == Val::NONE {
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
    while let Node::Lam(ty, body) = host.node(term) {
        if binders > 0 {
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

fn fit_get<'a>(host: &mut impl Host<'a>, key: u64) -> Res<u32> {
    Ok(host.op(Op::FitGet(key))?.0.0)
}

fn probe_fit<'a>(
    host: &mut impl Host<'a>,
    term: TermId,
    scope: &Scope,
    goal: TermId,
    frame: &Scope,
    known_pi: Option<Val>,
) -> Res<FitProbe> {
    let (enabled, can_write) = host.op(Op::CacheOn)?;
    if enabled == Val::NONE {
        return Ok(FitProbe::Skip);
    }
    let (closed_zero, shared_any, large, in_range) = {
        let (heap, _) = host.parts();
        let tinfo = heap.terms.get(term);
        let ginfo = heap.terms.get(goal);
        let shared_any = heap.terms.shared(term, tinfo) || heap.terms.shared(goal, ginfo);
        let closed_zero = tinfo.closed()
            && ginfo.closed()
            && (tinfo.params() == 0 || scope.root() == 0)
            && (ginfo.params() == 0 || frame.root() == 0);
        let large = tinfo.size() > LARGE && ginfo.size() > LARGE;
        let in_range = term.0 < TAG && goal.0 < TAG;
        (closed_zero, shared_any, large, in_range)
    };
    if !shared_any || !in_range {
        return Ok(FitProbe::Skip);
    }
    if closed_zero {
        let key = pair(term.0 | TAG, goal.0);
        if fit_get(host, key)? == FIT_CLOSED {
            hit(Event::ExpectFits);
            return Ok(FitProbe::Hit);
        }
        return Ok(if can_write == Val::NONE {
            FitProbe::Skip
        } else {
            FitProbe::Miss(FitWrite::Closed(key))
        });
    }
    if !large {
        return Ok(FitProbe::Skip);
    }
    let seen_key = pair(term.0, goal.0 | TAG);
    if fit_get(host, seen_key)? != FIT_SEEN {
        return Ok(if can_write == Val::NONE {
            FitProbe::Skip
        } else {
            FitProbe::Miss(FitWrite::Seen(seen_key))
        });
    }
    let lam = match host.parts().0.close(Shape::Lam, term, scope) {
        Ok(val) => val,
        Err(code) if code == Code::from(Fail::Nodes) => return Ok(FitProbe::Skip),
        Err(err) => return Err(err),
    };
    let pi = match known_pi {
        Some(val) => val,
        None => match host.parts().0.close(Shape::Pi, goal, frame) {
            Ok(val) => val,
            Err(code) if code == Code::from(Fail::Nodes) => return Ok(FitProbe::Skip),
            Err(err) => return Err(err),
        },
    };
    if lam.0 >= TAG || pi.0 >= TAG {
        return Ok(FitProbe::Skip);
    }
    let key = pair(lam.0, pi.0);
    if fit_get(host, key)? == FIT_VAL {
        hit(Event::ExpectFits);
        return Ok(FitProbe::Hit);
    }
    Ok(if can_write == Val::NONE {
        FitProbe::Skip
    } else {
        FitProbe::Miss(FitWrite::Val(key))
    })
}

fn commit_fits<'a>(host: &mut impl Host<'a>, missed: &mut Vec<FitWrite>) -> Res<()> {
    if missed.is_empty() {
        return Ok(());
    }
    if host.op(Op::CacheOn)?.0 == Val::NONE {
        missed.clear();
        return Ok(());
    }
    for write in missed.drain(..) {
        let (key, val) = match write {
            FitWrite::Closed(key) => (key, FIT_CLOSED),
            FitWrite::Val(key) => (key, FIT_VAL),
            FitWrite::Seen(key) => (key, FIT_SEEN),
        };
        let _ = host.op(Op::FitSet(key, val))?;
    }
    Ok(())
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
    commit_fits(host, &mut missed)
}

fn check_against_inner<'a>(
    host: &mut impl Host<'a>,
    term: TermId,
    scope: &Scope,
    expected: Val,
    missed: &mut Vec<FitWrite>,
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
        let mut first_inner = true;
        while let Node::Lam(ty, body) = host.node(term)
            && let Node::Pi(domain, codomain) = host.node(goal)
        {
            if binders > 0 {
                let known_pi = first_inner.then_some(expected);
                match probe_fit(host, term, &scope, goal, &frame, known_pi)? {
                    FitProbe::Hit => return Ok(()),
                    FitProbe::Miss(write) => missed.push(write),
                    FitProbe::Skip => {}
                }
            }
            first_inner = false;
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
