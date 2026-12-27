use alloc::vec::Vec;

use super::super::fail::{Fail, Res};
use super::super::recall::{Found, Key};
use super::super::state::Caches;
use super::super::tally::{Event, hit};
use super::super::term::{Node, TermId};
use super::super::value::{Cell, Heap, Scope, Shape, Val};
use crate::level::{LevelArena, LevelId};

enum Inner {
    Skip,
    Hit(Found),
    Miss,
}

pub(super) enum Op<'s> {
    Tick,
    Sort(LevelId),
    AsSort(Val),
    Check(TermId, &'s Scope, bool),
    CheckSort(TermId, &'s Scope, bool),
    CheckVal(TermId, &'s Scope, Val),
    Eval(TermId, &'s Scope),
}

pub(super) trait Host<'a> {
    fn parts(&mut self) -> (&mut Heap<'a>, &mut Caches, &mut LevelArena);
    fn node(&self, term: TermId) -> Node;
    fn enter_binder(
        &mut self,
        term: TermId,
        scope: &Scope,
        ty: TermId,
        body: TermId,
    ) -> Res<(LevelId, Scope)>;
    fn op(&mut self, op: Op<'_>) -> Res<(Val, Val)>;
}

fn probe<'a>(host: &mut impl Host<'a>, term: TermId, scope: &Scope, key: &mut Key) -> Res<Inner> {
    let (heap, caches, _) = host.parts();
    if !caches.enabled(0) {
        return Ok(Inner::Skip);
    }
    let info = heap.terms.get(term);
    if !heap.terms.shared(term, info) {
        return Ok(Inner::Skip);
    }
    heap.key(term, scope, key)?;
    let known = caches.recalled(key);
    if known.ty != Val::NONE {
        hit(Event::CheckKnown);
        return Ok(Inner::Hit(known));
    }
    Ok(Inner::Miss)
}

pub(super) fn check_body<'a>(host: &mut impl Host<'a>, term: TermId, scope: &Scope) -> Res<Val> {
    let (mut term, mut scope) = (term, *scope);
    let mut binders = 0_usize;
    let mut missed = Vec::new();
    let mut hit_tail = false;
    while let Node::Lam(ty, body) = host.node(term) {
        if binders > 0 {
            let mut key = Key::EMPTY;
            match probe(host, term, &scope, &mut key)? {
                Inner::Hit(_) => {
                    hit_tail = true;
                    break;
                }
                Inner::Miss => missed.push((term, scope, key)),
                Inner::Skip => {}
            }
        }
        let _ = host.op(Op::Tick)?;
        (_, scope) = host.enter_binder(term, &scope, ty, body)?;
        term = body;
        binders = binders.saturating_add(1);
    }
    let fixed = if hit_tail {
        Val::NONE
    } else {
        host.op(Op::Check(term, &scope, false))?.0
    };
    let (heap, caches, _) = host.parts();
    for (inner, inner_scope, key) in missed {
        let value = heap.close(Shape::Lam, inner, &inner_scope)?;
        let ty = heap.make(Cell::PiOf(value))?;
        caches.recall(&key, value, ty);
    }
    Ok(if binders == 1 { fixed } else { Val::NONE })
}

pub(super) fn check_pi<'a>(host: &mut impl Host<'a>, term: TermId, scope: &Scope) -> Res<LevelId> {
    let (mut term, mut scope) = (term, *scope);
    let mut domains = Vec::new();
    let mut missed = Vec::new();
    let mut tail_level = None;
    while let Node::Pi(ty, body) = host.node(term) {
        if !domains.is_empty() {
            let mut key = Key::EMPTY;
            match probe(host, term, &scope, &mut key)? {
                Inner::Hit(known) => {
                    let (found, _) = host.op(Op::AsSort(known.ty))?;
                    tail_level = Some(LevelId(found.0));
                    break;
                }
                Inner::Miss => missed.push((domains.len(), key)),
                Inner::Skip => {}
            }
        }
        let _ = host.op(Op::Tick)?;
        let level;
        (level, scope) = host.enter_binder(term, &scope, ty, body)?;
        domains.push(level);
        term = body;
    }
    let mut level = match tail_level {
        Some(level) => level,
        None => LevelId(host.op(Op::CheckSort(term, &scope, false))?.0.0),
    };
    for (idx, &domain) in domains.iter().enumerate().rev() {
        let (_, _, levels) = host.parts();
        level = levels.mk_imax(domain, level).ok_or(Fail::Nodes)?;
        if missed.last().is_some_and(|&(at, _)| at == idx)
            && let Some((_, key)) = missed.pop()
        {
            let (ty, _) = host.op(Op::Sort(level))?;
            let (_, caches, _) = host.parts();
            caches.recall(&key, Val::NONE, ty);
        }
    }
    Ok(level)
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
                Inner::Hit(known) => {
                    let (found_ty, mut found_val) = (known.ty, known.value);
                    if want && found_val == Val::NONE {
                        found_val = host.op(Op::Eval(term, &scope))?.0;
                        let (_, caches, _) = host.parts();
                        caches.recall(&key, found_val, Val::NONE);
                    }
                    reused = Some((found_ty, found_val));
                    break;
                }
                Inner::Miss => missed.push(key),
                Inner::Skip => {}
            }
        }
        first = false;
        let _ = host.op(Op::Tick)?;
        let (_, expected) = host.op(Op::CheckSort(ty, &scope, true))?;
        let (value, _) = host.op(Op::CheckVal(value, &scope, expected))?;
        let (heap, _, _) = host.parts();
        scope = heap.deepen(&scope, value)?;
        term = body;
    }
    let (found_ty, found_val) = match reused {
        Some(found) => found,
        None => host.op(Op::Check(term, &scope, want))?,
    };
    let (_, caches, _) = host.parts();
    for key in missed {
        caches.recall(&key, found_val, found_ty);
    }
    Ok((found_ty, found_val))
}
