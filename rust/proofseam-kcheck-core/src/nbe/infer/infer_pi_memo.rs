use alloc::vec::Vec;

use super::super::fail::{Code, Fail, Res};
use super::super::recall::{Key, Recall, WIDE};
use super::super::term::{Node, Term, TermId};
use super::super::value::{Cell, DEEP, Heap, Scope, Val};
use crate::level::{LevelArena, LevelId};

pub(super) enum Step {
    Hit(LevelId, Val),
    Tail(Val),
}

enum Target {
    Walk(Val, TermId, bool),
    Open,
}

enum Probe {
    Skip,
    Hit(LevelId, Val),
    Miss(Key),
}

pub(super) struct Missed(Vec<(usize, Key)>);

impl Missed {
    pub(super) const fn new() -> Self {
        Self(Vec::new())
    }
}

pub(super) trait Host<'a> {
    fn parts(&mut self) -> (&mut Heap<'a>, &Recall);
    fn tick(&mut self) -> Res<()>;
    fn eval(&mut self, term: TermId, scope: &Scope) -> Res<Val>;
    fn infer(&mut self, at: Val) -> Res<Val>;
    fn domain(&mut self, at: Val) -> Res<Val>;
    fn codomain(&mut self, at: Val, arg: Val) -> Res<Val>;
    fn open_with(&mut self, near: &[Val], ty: Val) -> Res<Val>;
    fn side_type(&self, at: Val) -> Val;
    fn side_body(&self, lam: Val) -> Val;
    fn sort(&mut self, level: LevelId) -> Res<Val>;
    fn sort_of_val(&mut self, at: Val) -> Res<(LevelId, Val)>;
    fn levels_mut(&mut self) -> &mut LevelArena;
    fn recall_ty(&mut self, key: &Key, ty: Val);
    fn memo_on(&self) -> bool;
}

#[inline]
fn inline_key_eligible(info: &Term) -> bool {
    !info.uses_far() && usize::try_from(info.mask.count_ones()).is_ok_and(|n| n <= WIDE - 2)
}

#[inline]
fn probe(heap: &mut Heap<'_>, recall: &Recall, term: TermId, scope: &Scope) -> Res<Probe> {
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
    let known = recall.find(&key).ty;
    if known != Val::NONE {
        return Ok(heap
            .cell_sort(known)
            .map_or(Probe::Skip, |level| Probe::Hit(level, known)));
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
                tail = Some((level, known));
                break;
            }
        }
        match target {
            Target::Open => {
                let domain = host.domain(at)?;
                domains.push(host.sort_of_val(domain)?);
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
                    Step::Hit(level, known) => {
                        tail = Some((level, known));
                        break;
                    }
                    Step::Tail(next) => at = if is_pi { next } else { host.infer(next)? },
                }
            }
        }
    }
    let tail = match tail {
        Some(found) => found,
        None => host.sort_of_val(at)?,
    };
    let folded = fold(host.levels_mut(), &domains, tail, &mut missed)?;
    let sort = host.sort(folded.level)?;
    if memo_on {
        store(host, folded.level, sort, folded.ready);
    }
    Ok(sort)
}

pub(super) fn walk<'a>(
    host: &mut impl Host<'a>,
    target: Val,
    term: TermId,
    is_pi: bool,
    memo_on: bool,
    domains: &mut Vec<(LevelId, Val)>,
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
    domains: &mut Vec<(LevelId, Val)>,
    missed: &mut Missed,
) -> Res<Step> {
    let (mut frame, mut body, outer) = {
        let (heap, _) = host.parts();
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
            let (heap, recall) = host.parts();
            match probe(heap, recall, body, frame.scope())? {
                Probe::Hit(level, known) => return Ok(Step::Hit(level, known)),
                Probe::Miss(key) => missed.0.push((domains.len(), key)),
                Probe::Skip => {}
            }
        }
        let domain = host.eval(ty, frame.scope())?;
        domains.push(host.sort_of_val(domain)?);
        let (heap, _) = host.parts();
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
    pub(super) ready: Vec<(LevelId, Val, Key)>,
}

pub(super) fn fold(
    levels: &mut LevelArena,
    domains: &[(LevelId, Val)],
    tail: (LevelId, Val),
    missed: &mut Missed,
) -> Res<Folded> {
    let (mut level, mut sort_val) = tail;
    let mut ready = Vec::with_capacity(missed.0.len());
    for (idx, &(dom_level, dom_sort)) in domains.iter().enumerate().rev() {
        let next = levels.mk_imax(dom_level, level).ok_or(Fail::Nodes)?;
        sort_val = if next == level {
            sort_val
        } else if next == dom_level {
            dom_sort
        } else {
            Val::NONE
        };
        level = next;
        if missed.0.last().is_some_and(|&(at, _)| at == idx)
            && let Some((_, key)) = missed.0.pop()
        {
            ready.push((level, sort_val, key));
        }
    }
    Ok(Folded { level, ready })
}

pub(super) fn store<'a>(
    host: &mut impl Host<'a>,
    final_level: LevelId,
    final_sort: Val,
    ready: Vec<(LevelId, Val, Key)>,
) {
    for (tail_level, tail_val, key) in ready {
        let ty = if tail_level == final_level {
            final_sort
        } else if tail_val != Val::NONE {
            tail_val
        } else {
            continue;
        };
        host.recall_ty(&key, ty);
    }
}
