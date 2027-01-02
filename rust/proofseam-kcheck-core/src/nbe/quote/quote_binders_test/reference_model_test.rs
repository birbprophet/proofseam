use alloc::vec;
use alloc::vec::Vec;

use super::super::super::fail::{Fail, Res};
use super::super::super::state::{Core, Side};
use super::super::super::term::{Node, TermId};
use super::super::super::value::{Cell, Reach, Val};
use super::super::{BinderView, LocalIndex};

pub(super) fn quote_ref(core: &mut Core<'_>, at: Val) -> Res<TermId> {
    let known = core.caches.get(Side::Quote, at);
    if known != Val::NONE {
        return Ok(TermId(known.0));
    }
    core.tick()?;
    core.enter()?;
    let vars = core.heap.vars_len();
    let result = quote_cell_ref(core, at);
    core.heap.truncate_vars(vars);
    core.leave();
    let result = result?;
    core.caches.set(Side::Quote, at, Val(result.0));
    Ok(result)
}

fn quote_cell_ref(core: &mut Core<'_>, at: Val) -> Res<TermId> {
    let node = match core.heap.cell(at) {
        Cell::App { .. } | Cell::AppStep { .. } => return quote_spine_ref(core, at),
        Cell::Const { name, levels } => Node::Const { name, levels },
        Cell::Sort(level) => Node::Sort(level),
        Cell::Local { .. } => return core.local_term(at),
        Cell::Nat(id) => Node::Nat(id),
        Cell::Str(id) => Node::Str(id),
        Cell::Bytes(id) => Node::Bytes(id),
        Cell::Proj { name, idx, value } => Node::Proj {
            name,
            idx,
            value: quote_ref(core, value)?,
        },
        cell @ (Cell::Lam { .. } | Cell::Pi { .. } | Cell::PiOf(_)) => {
            let is_lam = matches!(cell, Cell::Lam { .. });
            let domain = core.domain(at)?;
            let local = core.open_with(&[at], domain)?;
            let next = core.codomain(at, local)?;
            if core.caches.get(Side::Quote, next) != Val::NONE
                || !matches!(
                    core.heap.cell(next),
                    Cell::Lam { .. } | Cell::Pi { .. } | Cell::PiOf(_)
                )
            {
                let body = quote_ref(core, next)?;
                let body = abstracted_ref(core, body, &[local.0])?;
                let ty = quote_ref(core, domain)?;
                if is_lam {
                    Node::lam(ty, body)
                } else {
                    Node::pi(ty, body)
                }
            } else {
                return quote_binders_ref(core, is_lam, domain, local, next);
            }
        }
        Cell::Thunk { .. } | Cell::Void | Cell::Erased => return Err(Fail::Invalid.into()),
    };
    core.make(node)
}

fn quote_spine_ref(core: &mut Core<'_>, at: Val) -> Res<TermId> {
    let (mut base, mut known, mut steps) = (at, Val::NONE, Vec::new());
    while known == Val::NONE
        && let Cell::AppStep { prev, arg, .. } = core.heap.cell(base)
    {
        steps.push((base, arg));
        base = prev;
        known = core.caches.get(Side::Quote, base);
    }
    let (mut term, flat) = if known == Val::NONE {
        (
            quote_ref(core, core.heap.head(base))?,
            core.heap.app_arity(base),
        )
    } else {
        (TermId(known.0), 0)
    };
    let cost = core.heap.app_arity(at).saturating_sub(1);
    core.spend(u64::try_from(cost).map_err(|_| Fail::Nodes)?)?;
    for past in (0..flat).rev() {
        let arg = quote_ref(core, core.heap.app_arg(base, past).ok_or(Fail::Invalid)?)?;
        term = core.heap.terms.app(term, arg)?;
    }
    if known == Val::NONE && !steps.is_empty() {
        core.caches.set(Side::Quote, base, Val(term.0));
    }
    while let Some((step, arg)) = steps.pop() {
        let arg = quote_ref(core, arg)?;
        term = core.heap.terms.app(term, arg)?;
        core.caches.set(Side::Quote, step, Val(term.0));
    }
    Ok(term)
}

fn quote_binders_ref(
    core: &mut Core<'_>,
    first_lam: bool,
    first_domain: Val,
    first_local: Val,
    mut cur: Val,
) -> Res<TermId> {
    let mut binders = vec![(first_lam, first_domain)];
    let mut locals = vec![first_local.0];
    let mut min_levels = vec![core.heap.mark(first_local)];
    let mut entered = 0_u32;
    let outcome = (|| -> Res<TermId> {
        loop {
            core.tick()?;
            core.enter()?;
            entered = entered.wrapping_add(1);
            let is_lam = matches!(core.heap.cell(cur), Cell::Lam { .. });
            let domain = core.domain(cur)?;
            let local = core.open_with(&[cur], domain)?;
            let next = core.codomain(cur, local)?;
            let local_level = core.heap.mark(local);
            let next_min = min_levels
                .last()
                .map_or(local_level, |&prev| local_level.either(prev));
            binders.push((is_lam, domain));
            locals.push(local.0);
            min_levels.push(next_min);
            cur = next;
            if core.caches.get(Side::Quote, cur) != Val::NONE
                || !matches!(
                    core.heap.cell(cur),
                    Cell::Lam { .. } | Cell::Pi { .. } | Cell::PiOf(_)
                )
            {
                break;
            }
        }
        let body = quote_ref(core, cur)?;
        let mut lookup = LocalIndex::build(&locals)?;
        let min_level = min_levels.last().copied().unwrap_or(Reach::EMPTY);
        let mut body = abstracted_with_ref(
            core,
            body,
            BinderView::local(&locals, min_level, lookup.as_ref()),
        )?;
        while let Some((is_lam, domain)) = binders.pop() {
            if let Some(popped) = locals.pop()
                && let Some(lookup) = &mut lookup
            {
                lookup.pop(popped);
            }
            min_levels.pop();
            let ty = quote_ref(core, domain)?;
            if !binders.is_empty() {
                core.leave();
                entered = entered.wrapping_sub(1);
            }
            let ty = match min_levels.last().copied() {
                Some(min_level) => abstracted_with_ref(
                    core,
                    ty,
                    BinderView::local(&locals, min_level, lookup.as_ref()),
                )?,
                None => ty,
            };
            body = core.make(if is_lam {
                Node::lam(ty, body)
            } else {
                Node::pi(ty, body)
            })?;
        }
        Ok(body)
    })();
    for _ in 0..entered {
        core.leave();
    }
    outcome
}

pub(super) fn abstracted_ref(core: &mut Core<'_>, term: TermId, locals: &[u32]) -> Res<TermId> {
    let min_level = locals
        .iter()
        .map(|&id| core.heap.mark(Val(id)))
        .reduce(Reach::either)
        .unwrap_or(Reach::EMPTY);
    if core.heap.terms.level(term).misses(min_level) || locals.is_empty() {
        return Ok(term);
    }
    let lookup = LocalIndex::build(locals)?;
    abstracted_with_ref(
        core,
        term,
        BinderView::local(locals, min_level, lookup.as_ref()),
    )
}

pub(super) fn abstracted_with_ref(
    core: &mut Core<'_>,
    term: TermId,
    view: BinderView<'_>,
) -> Res<TermId> {
    let level = core.heap.terms.level(term);
    let empty = view.locals.is_empty() && view.outer.is_none_or(|(outer, _)| outer.is_empty());
    if level.is_empty() || empty || level.misses(view.min_level) {
        return Ok(term);
    }
    core.quote_map.begin();
    abstract_at_ref(core, term, view, 0)
}

pub(super) fn abstract_at_ref(
    core: &mut Core<'_>,
    term: TermId,
    view: BinderView<'_>,
    depth: u32,
) -> Res<TermId> {
    let info = *core.heap.terms.get(term);
    if core.heap.terms.level(term).misses(view.min_level) {
        return Ok(term);
    }
    let next = depth.checked_add(1).ok_or(Fail::Nodes)?;
    if let Some(known) = core.quote_map.find(term, next) {
        return Ok(known);
    }
    core.tick()?;
    core.enter()?;
    let result = (|| -> Res<TermId> {
        match info.node() {
            Node::FVar { id, .. } => match view.position(id)? {
                Some(at) => core.make(Node::BVar(depth.checked_add(at).ok_or(Fail::Nodes)?)),
                None => Ok(term),
            },
            Node::App(f, x, _) => {
                let f2 = abstract_at_ref(core, f, view, depth)?;
                let x2 = abstract_at_ref(core, x, view, depth)?;
                if f2 == f && x2 == x {
                    Ok(term)
                } else {
                    core.heap.terms.app(f2, x2)
                }
            }
            Node::Proj { name, idx, value } => {
                let next_val = abstract_at_ref(core, value, view, depth)?;
                if next_val == value {
                    Ok(term)
                } else {
                    core.make(Node::Proj {
                        name,
                        idx,
                        value: next_val,
                    })
                }
            }
            Node::Lam(ty, body, _) | Node::Pi(ty, body, _) => {
                let ty2 = abstract_at_ref(core, ty, view, depth)?;
                let body2 = abstract_at_ref(core, body, view, next)?;
                let node = if matches!(info.node(), Node::Lam(..)) {
                    Node::lam(ty2, body2)
                } else {
                    Node::pi(ty2, body2)
                };
                if ty2 == ty && body2 == body {
                    Ok(term)
                } else {
                    core.make(node)
                }
            }
            Node::Let(ty, value, body) => {
                let ty2 = abstract_at_ref(core, ty, view, depth)?;
                let val2 = abstract_at_ref(core, value, view, depth)?;
                let body2 = abstract_at_ref(core, body, view, next)?;
                if ty2 == ty && val2 == value && body2 == body {
                    Ok(term)
                } else {
                    core.make(Node::Let(ty2, val2, body2))
                }
            }
            _ => Ok(term),
        }
    })();
    core.leave();
    let result = result?;
    core.quote_map.note(term, next, result);
    Ok(result)
}
