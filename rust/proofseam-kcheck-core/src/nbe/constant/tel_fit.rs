use alloc::vec::Vec;

use super::super::fail::{Fail, Res};
use super::super::term::{Node, TermId, Terms};
use super::super::value::{Cell, Scope, Val};
use super::fit::{Fit, Place, fits_ready};
#[cfg(test)]
use super::proj_probe;
use super::{
    FIT_SIZE, FIT_STACK, TelCheckCtx, TelCheckOut, TelHost, TelParam, bit_set, eval_tel_domain,
    eval_tel_result, expect_tel, expect_val_entry, is_prefix_entry, resolve_const_tel, tel_leaf,
};
use crate::level::NameId;

#[derive(Clone, Copy)]
enum FitCheck {
    Fits,
    Exceeds,
    Unknown,
}

enum PeelStep {
    Term(TermId),
    Exceeds,
    Unknown,
}

pub(in crate::nbe) const FIT_PRECHECK_VISITS: u32 = FIT_SIZE * 2;

fn peel_proj_limited(terms: &Terms<'_>, mut term: TermId, visits: &mut u32) -> PeelStep {
    while let Node::Proj { value, .. } = terms.get(term).node() {
        #[cfg(test)]
        proj_probe::record();
        let Some(left) = visits.checked_sub(1) else {
            return PeelStep::Unknown;
        };
        *visits = left;
        let forward = (!term.is_base() && value.is_base())
            || (term.is_base() == value.is_base() && value.0 < term.0);
        if !forward {
            return PeelStep::Exceeds;
        }
        term = value;
    }
    PeelStep::Term(term)
}

fn precheck_non_proj(
    terms: &Terms<'_>,
    root: TermId,
    mut budget: u32,
    max_visits: u32,
) -> FitCheck {
    let mut pending = [TermId(0); FIT_STACK];
    let mut sp = 0_usize;
    let mut cur = root;
    let mut visits = max_visits;
    loop {
        let term = match peel_proj_limited(terms, cur, &mut visits) {
            PeelStep::Term(term) => term,
            PeelStep::Exceeds => return FitCheck::Exceeds,
            PeelStep::Unknown => return FitCheck::Unknown,
        };
        let Some(left_visits) = visits.checked_sub(1) else {
            return FitCheck::Unknown;
        };
        visits = left_visits;
        let Some(left) = budget.checked_sub(1) else {
            return FitCheck::Exceeds;
        };
        budget = left;
        match terms.get(term).node() {
            Node::App(a, b, _) | Node::Lam(a, b, _) | Node::Pi(a, b, _) => {
                let Some(slot) = pending.get_mut(sp) else {
                    return FitCheck::Exceeds;
                };
                *slot = a;
                sp = sp.wrapping_add(1);
                cur = b;
                continue;
            }
            Node::Let(a, b, c) => {
                let Some(first) = pending.get_mut(sp) else {
                    return FitCheck::Exceeds;
                };
                *first = a;
                sp = sp.wrapping_add(1);
                let Some(second) = pending.get_mut(sp) else {
                    return FitCheck::Exceeds;
                };
                *second = b;
                sp = sp.wrapping_add(1);
                cur = c;
                continue;
            }
            Node::Proj { .. } => return FitCheck::Exceeds,
            Node::BVar(_)
            | Node::FVar { .. }
            | Node::Sort(_)
            | Node::Const { .. }
            | Node::Nat(_)
            | Node::Str(_)
            | Node::Bytes(_) => {}
        }
        let Some(next) = sp.checked_sub(1) else {
            return FitCheck::Fits;
        };
        sp = next;
        let Some(&item) = pending.get(sp) else {
            return FitCheck::Exceeds;
        };
        cur = item;
    }
}

fn peel_proj(terms: &Terms<'_>, mut term: TermId) -> Option<TermId> {
    while let Node::Proj { value, .. } = terms.get(term).node() {
        #[cfg(test)]
        proj_probe::record();
        let forward = (!term.is_base() && value.is_base())
            || (term.is_base() == value.is_base() && value.0 < term.0);
        if !forward {
            return None;
        }
        term = value;
    }
    Some(term)
}

fn consume_non_proj(terms: &Terms<'_>, root: TermId, mut budget: u32) -> Option<u32> {
    let mut pending = [TermId(0); FIT_STACK];
    let mut sp = 0_usize;
    let mut cur = root;
    loop {
        let term = peel_proj(terms, cur)?;
        budget = budget.checked_sub(1)?;
        match terms.get(term).node() {
            Node::App(a, b, _) | Node::Lam(a, b, _) | Node::Pi(a, b, _) => {
                let slot = pending.get_mut(sp)?;
                *slot = a;
                sp = sp.wrapping_add(1);
                cur = b;
                continue;
            }
            Node::Let(a, b, c) => {
                let first = pending.get_mut(sp)?;
                *first = a;
                sp = sp.wrapping_add(1);
                let second = pending.get_mut(sp)?;
                *second = b;
                sp = sp.wrapping_add(1);
                cur = c;
                continue;
            }
            Node::Proj { .. } => return None,
            Node::BVar(_)
            | Node::FVar { .. }
            | Node::Sort(_)
            | Node::Const { .. }
            | Node::Nat(_)
            | Node::Str(_)
            | Node::Bytes(_) => {}
        }
        let Some(next) = sp.checked_sub(1) else {
            return Some(budget);
        };
        sp = next;
        cur = *pending.get(sp)?;
    }
}

pub(super) fn fits_small_template(terms: &Terms<'_>, term: TermId, max_size: u32) -> bool {
    let info = terms.get(term);
    if info.size() <= max_size {
        return true;
    }
    if !matches!(
        info.node(),
        Node::Proj { .. } | Node::App(..) | Node::Lam(..) | Node::Pi(..)
    ) {
        return false;
    }
    consume_non_proj(terms, term, max_size).is_some()
}

#[inline]
pub(in crate::nbe) fn fits_small<'a, H: TelHost<'a>>(
    host: &mut H,
    term: TermId,
    scope: &Scope,
    actual: Val,
) -> Res<bool> {
    match fits_ready(host, term, scope, actual) {
        Fit::Yes => Ok(true),
        Fit::No => Ok(false),
        Fit::Rest(at) => fits_from(host, scope, at),
    }
}

#[inline]
pub(super) fn fits_val_entry<'a, H: TelHost<'a>>(
    host: &mut H,
    wanted: TermId,
    scope: &Scope,
    actual: Val,
    fit_size: u32,
) -> Res<bool> {
    let info = host.tel_heap().terms.get(wanted);
    if info.size() <= fit_size {
        return fits_small(host, wanted, scope, actual);
    }
    Ok(!host.tel_hurried() && fits_mixed_guarded(host, wanted, scope, actual, fit_size)?)
}

#[inline(never)]
pub(super) fn fits_mixed_guarded<'a, H: TelHost<'a>>(
    host: &mut H,
    wanted: TermId,
    scope: &Scope,
    actual: Val,
    fit_size: u32,
) -> Res<bool> {
    let node = host.tel_heap().terms.get(wanted).node();
    let matches_root = matches!(
        (node, host.tel_heap().cell(actual)),
        (Node::Proj { .. }, Cell::Proj { .. })
            | (Node::App(..), Cell::App { .. } | Cell::AppStep { .. })
            | (Node::Lam(..), Cell::Lam { .. })
            | (Node::Pi(..), Cell::Pi { .. })
    );
    if !matches_root
        || matches!(
            precheck_non_proj(
                &host.tel_heap().terms,
                wanted,
                fit_size,
                FIT_PRECHECK_VISITS,
            ),
            FitCheck::Exceeds
        )
    {
        return Ok(false);
    }
    fits_mixed_entry(host, wanted, scope, actual, fit_size)
}

#[cfg(test)]
pub(in crate::nbe) fn fits_mixed_guarded_for_test<'a, H: TelHost<'a>>(
    host: &mut H,
    wanted: TermId,
    scope: &Scope,
    actual: Val,
    fit_size: u32,
) -> Res<bool> {
    fits_mixed_guarded(host, wanted, scope, actual, fit_size)
}

#[cfg(test)]
pub(in crate::nbe) fn fits_mixed_entry_for_test<'a, H: TelHost<'a>>(
    host: &mut H,
    wanted: TermId,
    scope: &Scope,
    actual: Val,
    fit_size: u32,
) -> Res<bool> {
    fits_mixed_entry(host, wanted, scope, actual, fit_size)
}

fn fits_mixed_leaf<'a, H: TelHost<'a>>(
    host: &mut H,
    term: TermId,
    scope: &Scope,
    actual: Val,
    node: Node,
    budget: &mut u32,
) -> Res<bool> {
    match (node, host.tel_heap().cell(actual)) {
        (Node::Lam(..), Cell::Lam { .. }) | (Node::Pi(..), Cell::Pi { .. }) => {
            let Some(left) = consume_non_proj(&host.tel_heap().terms, term, *budget) else {
                return Ok(false);
            };
            *budget = left;
            Ok(host.tel_parts().0.covers(term, scope, actual))
        }
        (Node::Const { name, .. }, Cell::Const { name: other, .. }) if name != other => Ok(false),
        (Node::Const { .. }, Cell::Const { .. })
        | (Node::Sort(_), Cell::Sort(_))
        | (Node::Nat(_), Cell::Nat(_))
        | (Node::Str(_), Cell::Str(_))
        | (Node::Bytes(_), Cell::Bytes(_)) => {
            let Some(left) = budget.checked_sub(1) else {
                return Ok(false);
            };
            *budget = left;
            Ok(host.tel_eval(term, scope)? == actual)
        }
        _ => Ok(false),
    }
}

fn fits_mixed_entry<'a, H: TelHost<'a>>(
    host: &mut H,
    term: TermId,
    scope: &Scope,
    actual: Val,
    fit_size: u32,
) -> Res<bool> {
    let mut pending = [(TermId(0), Val::NONE, 0_usize); FIT_STACK];
    let mut sp = 0_usize;
    let (mut term, mut actual, mut past) = (term, actual, 0_usize);
    let mut budget = fit_size;
    loop {
        let known = tel_leaf(host, term, scope);
        let matched = if known == Val::NONE {
            let node = host.tel_heap().terms.get(term).node();
            let step = match host.tel_heap().cell(actual) {
                Cell::AppStep { prev, arg, .. } => Some((arg, prev, 0)),
                Cell::App { .. } => host
                    .tel_heap()
                    .args(actual)
                    .get(past)
                    .copied()
                    .map(|arg| (arg, actual, past.wrapping_add(1))),
                _ => None,
            };
            if let Some((arg, next_actual, next_past)) = step {
                let Node::App(f, x, _) = node else {
                    return Ok(false);
                };
                let Some(left) = budget.checked_sub(1) else {
                    return Ok(false);
                };
                budget = left;
                let Some(slot) = pending.get_mut(sp) else {
                    return Ok(false);
                };
                *slot = (f, next_actual, next_past);
                sp = sp.wrapping_add(1);
                (term, actual, past) = (x, arg, 0);
                continue;
            }
            if past != 0 {
                (actual, past) = (host.tel_heap().head(actual), 0);
            }
            if let (
                Node::Proj { name, idx, value },
                Cell::Proj {
                    name: other,
                    idx: at,
                    value: inner,
                },
            ) = (node, host.tel_heap().cell(actual))
            {
                if name != other || idx != at {
                    return Ok(false);
                }
                #[cfg(test)]
                proj_probe::record();
                term = value;
                actual = inner;
                continue;
            }
            fits_mixed_leaf(host, term, scope, actual, node, &mut budget)?
        } else {
            if !is_prefix_entry(host, known, actual, past)? {
                return Ok(false);
            }
            let info = host.tel_heap().terms.get(term);
            let next_budget = if info.size() == 1 {
                budget.checked_sub(1)
            } else {
                consume_non_proj(&host.tel_heap().terms, term, budget)
            };
            let Some(left) = next_budget else {
                return Ok(false);
            };
            budget = left;
            true
        };
        if !matched {
            return Ok(false);
        }
        let Some(next) = sp.checked_sub(1) else {
            return Ok(true);
        };
        sp = next;
        let Some(item) = pending.get(sp).copied() else {
            return Ok(false);
        };
        (term, actual, past) = item;
    }
}

#[inline(never)]
pub(in crate::nbe) fn fits_from<'a, H: TelHost<'a>>(
    host: &mut H,
    scope: &Scope,
    at: Place,
) -> Res<bool> {
    let Place {
        mut term,
        mut actual,
        mut past,
    } = at;
    loop {
        let known = tel_leaf(host, term, scope);
        if known != Val::NONE {
            return is_prefix_entry(host, known, actual, past);
        }
        let node = host.tel_heap().terms.get(term).node();
        let step = match host.tel_heap().cell(actual) {
            Cell::AppStep { prev, arg, .. } => Some((arg, prev, 0)),
            Cell::App { .. } => host
                .tel_heap()
                .args(actual)
                .get(past)
                .copied()
                .map(|arg| (arg, actual, past.wrapping_add(1))),
            _ => None,
        };
        if let Some((arg, next_actual, next_past)) = step {
            let Node::App(f, x, _) = node else {
                return Ok(false);
            };
            let known = tel_leaf(host, x, scope);
            let same = if known == Val::NONE {
                fits_from(
                    host,
                    scope,
                    Place {
                        term: x,
                        actual: arg,
                        past: 0,
                    },
                )?
            } else {
                known == arg
            };
            if !same {
                return Ok(false);
            }
            (term, actual, past) = (f, next_actual, next_past);
            continue;
        }
        if past != 0 {
            (actual, past) = (host.tel_heap().head(actual), 0);
        }
        match (node, host.tel_heap().cell(actual)) {
            (Node::Lam(..), Cell::Lam { .. }) | (Node::Pi(..), Cell::Pi { .. }) => {
                return Ok(host.tel_parts().0.covers(term, scope, actual));
            }
            (Node::Const { name, .. }, Cell::Const { name: other, .. }) if name != other => {
                return Ok(false);
            }
            (Node::Const { .. }, Cell::Const { .. })
            | (Node::Sort(_), Cell::Sort(_))
            | (Node::Nat(_), Cell::Nat(_))
            | (Node::Str(_), Cell::Str(_))
            | (Node::Bytes(_), Cell::Bytes(_)) => {
                return Ok(host.tel_eval(term, scope)? == actual);
            }
            (
                Node::Proj { name, idx, value },
                Cell::Proj {
                    name: other,
                    idx: at,
                    value: inner,
                },
            ) if name == other && idx == at => {
                term = value;
                actual = inner;
            }
            _ => return Ok(false),
        }
    }
}

#[cold]
#[inline(never)]
fn try_grow_push<T>(vec: &mut Vec<T>, item: T) -> Res<()> {
    if vec.try_reserve(1).is_err() || vec.len() == vec.capacity() {
        return Err(Fail::Nodes.into());
    }
    vec.push(item);
    Ok(())
}

#[inline]
pub(super) fn try_push<T>(vec: &mut Vec<T>, item: T) -> Res<()> {
    if vec.len() < vec.capacity() {
        vec.push(item);
        Ok(())
    } else {
        try_grow_push(vec, item)
    }
}

#[cold]
#[inline(never)]
fn try_grow_push_pair<T>(first: &mut Vec<T>, a: T, second: &mut Vec<T>, b: T) -> bool {
    if first.len() == first.capacity()
        && (first.try_reserve(1).is_err() || first.len() == first.capacity())
    {
        return false;
    }
    if second.len() == second.capacity()
        && (second.try_reserve(1).is_err() || second.len() == second.capacity())
    {
        return false;
    }
    first.push(a);
    second.push(b);
    true
}

#[inline]
pub(super) fn try_push_pair<T>(first: &mut Vec<T>, a: T, second: &mut Vec<T>, b: T) -> bool {
    if first.len() < first.capacity() && second.len() < second.capacity() {
        first.push(a);
        second.push(b);
        true
    } else {
        try_grow_push_pair(first, a, second, b)
    }
}

#[cfg(test)]
pub(super) fn try_push_with<T>(
    vec: &mut Vec<T>,
    item: T,
    reserve: impl FnOnce(&mut Vec<T>, usize) -> bool,
) -> Res<()> {
    if vec.len() < vec.capacity() || (reserve(vec, 1) && vec.len() < vec.capacity()) {
        vec.push(item);
        Ok(())
    } else {
        Err(Fail::Nodes.into())
    }
}

#[cfg(test)]
pub(super) fn try_push_pair_with<T>(
    first: &mut Vec<T>,
    a: T,
    second: &mut Vec<T>,
    b: T,
    mut reserve: impl FnMut(&mut Vec<T>, usize) -> bool,
) -> bool {
    if first.len() == first.capacity() && (!reserve(first, 1) || first.len() == first.capacity()) {
        return false;
    }
    if second.len() == second.capacity()
        && (!reserve(second, 1) || second.len() == second.capacity())
    {
        return false;
    }
    first.push(a);
    second.push(b);
    true
}

pub(in crate::nbe) fn check_app_tail_entry<'a, H: TelHost<'a>>(
    host: &mut H,
    mut value: Val,
    mut ty: Val,
    scope: &Scope,
    want: bool,
    base: usize,
    args: usize,
) -> Res<(Val, Val)> {
    while host.tel_parts().2.len() > base {
        ty = host.tel_as_pi(ty)?.ok_or(Fail::NotFunction(ty.0))?;
        let vars = host.tel_heap().vars_len();
        let Cell::Pi { term, .. } = host.tel_heap().cell(ty) else {
            let arg = host.tel_parts().2.pop().ok_or(Fail::Invalid)?;
            let expected = host.tel_domain(ty)?;
            let arg = host.tel_check_goal(arg, scope, expected, true)?;
            ty = host.tel_codomain(ty, arg)?;
            if want {
                try_push(host.tel_parts().1, arg)?;
            }
            continue;
        };
        let mut frame = host.tel_heap().frame(ty)?;
        let mut body = term;
        while host.tel_parts().2.len() > base
            && let Node::Pi(domain, inner, _) = host.tel_heap().terms.node(body)
        {
            let arg = host.tel_parts().2.pop().ok_or(Fail::Invalid)?;
            let used = want || host.tel_heap().terms.get(inner).uses_bound();
            let node = host.tel_heap().terms.node(arg);
            let found = if matches!(node, Node::Lam(..)) {
                let expected = host.tel_eval(domain, frame.scope())?;
                host.tel_check_goal(arg, scope, expected, used)?
            } else if let Some((val, aty)) = host.tel_ready(node, arg, scope) {
                expect_val_entry(host, aty, domain, frame.scope(), FIT_SIZE)?;
                val
            } else {
                let (val, aty) = host.tel_check(arg, scope, used)?;
                expect_val_entry(host, aty, domain, frame.scope(), FIT_SIZE)?;
                val
            };
            if want {
                try_push(host.tel_parts().1, found)?;
            }
            host.tel_parts().0.grow(&mut frame, found)?;
            body = inner;
        }
        let known = if want && host.tel_parts().2.len() == base {
            if let Some(own) = host.tel_parts().1.get_mut(args..) {
                own.reverse();
            }
            value = host.tel_wrap(value, args)?;
            host.tel_type_get(value)
        } else {
            Val::NONE
        };
        ty = match known.some() {
            Some(known) => known,
            None => host.tel_eval(body, frame.scope())?,
        };
        host.tel_parts().0.truncate_vars(vars);
    }
    if host.tel_parts().1.len() > args {
        if let Some(own) = host.tel_parts().1.get_mut(args..) {
            own.reverse();
        }
        value = host.tel_wrap(value, args)?;
    }
    Ok((ty, if want { value } else { Val::NONE }))
}

pub(in crate::nbe) fn const_head_val<'a, H: TelHost<'a>>(
    host: &mut H,
    head: TermId,
    name: NameId,
    list: u32,
    scope_root: u32,
) -> Res<Val> {
    let fixed_ok = scope_root == 0 || host.tel_heap().terms.get(head).params() == 0;
    if fixed_ok {
        let known = host.tel_fixed_get(head);
        if known != Val::NONE {
            return Ok(known);
        }
    }
    let value = host
        .tel_parts()
        .0
        .make(Cell::Const { name, levels: list })?;
    if fixed_ok && host.tel_enabled(7) {
        host.tel_fixed_set(head, value);
    }
    Ok(value)
}

pub(in crate::nbe) fn check_const_app_entry<'a, H: TelHost<'a>>(
    host: &mut H,
    ctx: &TelCheckCtx<'_>,
) -> Res<Option<TelCheckOut>> {
    let need = host.tel_parts().2.len().wrapping_sub(ctx.base);
    let Some((span, arity)) = resolve_const_tel(host, ctx.name, need) else {
        return Ok(None);
    };
    let (list, root) = if ctx.levels == 0 && arity == 0 {
        (0, 0)
    } else {
        let list = host.tel_list_at(ctx.levels, ctx.scope.root())?;
        let root = host.tel_const_root(ctx.name, list)?;
        (list, root)
    };
    let pmask = host.tel_pmask(ctx.name);
    let vars = host.tel_heap().vars_len();
    let mut bound = false;
    let step: Res<TelCheckOut> = (|| {
        let mut frame = host.tel_heap().root_frame(root)?;
        let mut consumed = 0_usize;
        while host.tel_parts().2.len() > ctx.base
            && let Some(param) = host.tel_cache().param(span, consumed)
        {
            let arg = host.tel_parts().2.pop().ok_or(Fail::Invalid)?;
            let dep = param.has(TelParam::DEPENDS);
            let erased = !dep && bit_set(pmask, consumed);
            let used = (ctx.want && !erased) || dep;
            let anode = host.tel_heap().terms.node(arg);
            let found = if matches!(anode, Node::Lam(..)) {
                let expected = eval_tel_domain(host, param, frame.scope())?;
                host.tel_check_goal(arg, ctx.scope, expected, used)?
            } else if let Some((value, ty)) = host.tel_ready(anode, arg, ctx.scope) {
                expect_tel(host, ty, param, frame.scope(), root)?;
                value
            } else {
                let (val, ty) = host.tel_check(arg, ctx.scope, used)?;
                expect_tel(host, ty, param, frame.scope(), root)?;
                val
            };
            if ctx.want {
                let stored = if erased {
                    host.tel_parts().0.erased()?
                } else {
                    found
                };
                try_push(host.tel_parts().1, stored)?;
            }
            if dep || bound {
                host.tel_parts()
                    .0
                    .grow(&mut frame, if dep { found } else { Val::NONE })?;
                bound = true;
            }
            consumed = consumed.wrapping_add(1);
        }
        let done = host.tel_parts().2.len() == ctx.base;
        if done {
            let (value, known) = if ctx.want {
                let head_val = const_head_val(host, ctx.head, ctx.name, list, ctx.scope.root())?;
                if let Some(own) = host.tel_parts().1.get_mut(ctx.args..) {
                    own.reverse();
                }
                let wrapped = host.tel_wrap(head_val, ctx.args)?;
                (wrapped, host.tel_type_get(wrapped))
            } else {
                (Val::NONE, Val::NONE)
            };
            let ty = match known.some() {
                Some(known) => known,
                None => eval_tel_result(host, span, consumed, frame.scope())?,
            };
            Ok(TelCheckOut {
                ty,
                value,
                done: true,
            })
        } else {
            let ty = eval_tel_result(host, span, consumed, frame.scope())?;
            Ok(TelCheckOut {
                ty,
                value: Val::NONE,
                done: false,
            })
        }
    })();
    if bound {
        host.tel_parts().0.truncate_vars(vars);
    }
    let mut out = step?;
    if !out.done && ctx.want {
        out.value = const_head_val(host, ctx.head, ctx.name, list, ctx.scope.root())?;
    }
    Ok(Some(out))
}

pub(in crate::nbe) fn infer_app_entry<'a, H: TelHost<'a>>(
    host: &mut H,
    at: Val,
    base: usize,
) -> Res<Val> {
    let (mut cur, mut known) = (at, Val::NONE);
    while known == Val::NONE && matches!(host.tel_heap().cell(cur), Cell::AppStep { .. }) {
        let (next, ty, n) = host.tel_peel_steps(cur)?;
        if n == 8 {
            host.tel_walk(8)?;
        }
        (cur, known) = (next, ty);
    }
    if known != Val::NONE {
        return host.tel_apply_type(known, base);
    }
    let (heap, args, _, _) = host.tel_parts();
    let (count, root) = (heap.app_arity(cur), heap.head(cur));
    heap.extend_args(cur, args)?;
    host.tel_walk(count)?;
    if let Cell::Const { name, levels } = host.tel_heap().cell(root)
        && host.tel_enabled(0)
        && let Some(ty) = apply_const_type_entry(host, name, levels, base)?
    {
        return Ok(ty);
    }
    let ty = host.tel_infer(root)?;
    host.tel_apply_type(ty, base)
}

fn apply_const_type_entry<'a, H: TelHost<'a>>(
    host: &mut H,
    name: NameId,
    levels: u32,
    base: usize,
) -> Res<Option<Val>> {
    let need = host.tel_parts().1.len().wrapping_sub(base);
    let Some((span, arity)) = resolve_const_tel(host, name, need) else {
        return Ok(None);
    };
    let root = if levels == 0 && arity == 0 {
        0
    } else {
        host.tel_const_root(name, levels)?
    };
    let vars = host.tel_heap().vars_len();
    let mut bound = false;
    let result = (|| {
        let mut frame = host.tel_heap().root_frame(root)?;
        let mut consumed = 0_usize;
        while host.tel_parts().1.len() > base
            && let Some(param) = host.tel_cache().param(span, consumed)
        {
            let arg = host.tel_parts().1.pop().ok_or(Fail::Invalid)?;
            let dep = param.has(TelParam::DEPENDS);
            if dep || bound {
                host.tel_parts()
                    .0
                    .grow(&mut frame, if dep { arg } else { Val::NONE })?;
                bound = true;
            }
            consumed = consumed.wrapping_add(1);
        }
        eval_tel_result(host, span, consumed, frame.scope())
    })();
    if bound {
        host.tel_parts().0.truncate_vars(vars);
    }
    let ty = result?;
    if host.tel_parts().1.len() > base {
        return host.tel_apply_type(ty, base).map(Some);
    }
    Ok(Some(ty))
}
