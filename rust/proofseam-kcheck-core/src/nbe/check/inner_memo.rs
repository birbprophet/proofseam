use alloc::vec::Vec;

use super::super::fail::{Code, Fail, Res};
use super::super::recall::Key;
use super::super::tally::{Event, hit};
use super::super::term::{Node, TermId};
use super::super::value::{Heap, Scope, Val};
use crate::level::{LevelArena, LevelId};

enum Inner {
    Skip,
    Hit(Val, Val),
    Miss,
}

pub(super) enum Op<'s> {
    Tick,
    Sort(LevelId),
    AsSort(Val),
    Check(TermId, &'s Scope, bool),
    CheckSort(TermId, &'s Scope, bool),
    CheckVal(TermId, &'s Scope, Val),
    CacheOn,
    Recalled(&'s Key),
    Recall(&'s Key, Val, Val),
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
        let (value, _) = host.op(Op::CheckVal(value, &scope, expected))?;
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
