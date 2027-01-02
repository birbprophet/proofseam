use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec::Vec;

use super::super::fail::{Fail, Reason, Res};
use super::super::quote::{BinderView, LocalIndex, TelescopeMemo};
use super::super::recall::QuoteMap;
use super::super::state::{Core, Mode};
use super::super::table::index;
use super::super::term::{Node, TermId};
use super::super::value::{Cell, Reach, Scope, Val};
use super::super::words::Word;
use super::require;
use crate::level::NameId;

pub(super) struct Subst<'a> {
    memo: TelescopeMemo,
    pub(super) bound: Vec<TermId>,
    root: u32,
    persist: bool,
    closed_cache: Option<&'a mut QuoteMap>,
}

pub(super) fn open_declared_type(
    core: &mut Core<'_>,
    name: NameId,
    levels: u32,
) -> Res<(TermId, u32)> {
    let root = core.const_root(name, levels)?;
    let ty = core.constant(name).ok_or(Fail::Unknown(name))?.ty;
    Ok((ty, root))
}

#[cfg(test)]
pub(super) fn instantiate_in_frame(
    core: &mut Core<'_>,
    term: TermId,
    bound: &[TermId],
    root: u32,
    closed_cache: Option<&mut QuoteMap>,
) -> Res<TermId> {
    let mut subst = Subst::new(core, root, closed_cache);
    subst.bound.extend_from_slice(bound);
    subst.instantiate_in_frame(core, term)
}

impl<'a> Subst<'a> {
    pub(super) const fn new(
        core: &Core<'_>,
        root: u32,
        closed_cache: Option<&'a mut QuoteMap>,
    ) -> Self {
        let persist = core.caches.enabled(7);
        Self {
            memo: TelescopeMemo::new(),
            bound: Vec::new(),
            root,
            persist,
            closed_cache: if persist && root != 0 {
                closed_cache
            } else {
                None
            },
        }
    }

    pub(super) fn instantiate_in_frame(
        &mut self,
        core: &mut Core<'_>,
        term: TermId,
    ) -> Res<TermId> {
        let info = core.heap.terms.get(term);
        if info.closed() && (self.root == 0 || info.params() == 0) {
            return core.imported(term);
        }
        self.memo.binder(core, self.bound.len(), term);
        instantiate_at(core, term, self, 0)
    }

    pub(super) fn substitute_tail(&mut self, core: &mut Core<'_>, body: TermId) -> Res<TermId> {
        let info = core.heap.terms.get(body);
        if (self.bound.is_empty() || core.heap.terms.range(body, info) == 0)
            && (self.root == 0 || info.params() == 0)
        {
            return Ok(body);
        }
        self.instantiate_in_frame(core, body)
    }
}

fn reuse_or_make(core: &mut Core<'_>, term: TermId, node: Node, unchanged: bool) -> Res<TermId> {
    if unchanged { Ok(term) } else { core.make(node) }
}

pub(super) fn instantiate_at(
    core: &mut Core<'_>,
    term: TermId,
    subst: &mut Subst<'_>,
    depth: u32,
) -> Res<TermId> {
    let info = *core.heap.terms.get(term);
    let keep = !term.is_base();
    let closed = info.closed();
    let closed_here = closed || core.heap.terms.range(term, &info) <= depth;
    if closed_here && (subst.root == 0 || info.params() == 0) {
        if keep {
            return Ok(term);
        }
        if subst.persist {
            return core.import_at(term, true);
        }
    }
    if closed
        && let Some(cache) = subst.closed_cache.as_deref()
        && let Some(known) = cache.find(term, subst.root)
    {
        return Ok(known);
    }
    let next = depth.checked_add(1).ok_or(Fail::Nodes)?;
    let place = if closed_here { 0 } else { next };
    if let Some(known) = subst.memo.find(core, term, place) {
        return Ok(known);
    }
    core.tick()?;
    core.enter()?;
    let result = instantiate_node(core, term, info.node(), subst, depth, next);
    core.leave();
    let result = result?;
    if closed && let Some(cache) = subst.closed_cache.as_deref_mut() {
        cache.note(term, subst.root, result);
    }
    subst.memo.note(
        core,
        term,
        place,
        result,
        core.heap.terms.get(result).closed(),
    );
    Ok(result)
}

fn instantiate_node(
    core: &mut Core<'_>,
    term: TermId,
    node: Node,
    subst: &mut Subst<'_>,
    depth: u32,
    next: u32,
) -> Res<TermId> {
    let keep = !term.is_base();
    match node {
        Node::BVar(idx) if idx < depth => reuse_or_make(core, term, node, keep),
        Node::BVar(idx) => {
            let rel = index(idx.checked_sub(depth).ok_or(Fail::Invalid)?);
            let at = subst
                .bound
                .len()
                .checked_sub(1)
                .and_then(|last| last.checked_sub(rel))
                .ok_or(Fail::Loose)?;
            let value = subst.bound.get(at).copied().ok_or(Fail::Loose)?;
            if !core.heap.terms.get(value).closed() {
                return Err(Fail::Loose.into());
            }
            Ok(value)
        }
        Node::App(f, x, _) => {
            let f2 = instantiate_at(core, f, subst, depth)?;
            let x2 = instantiate_at(core, x, subst, depth)?;
            if keep && f2 == f && x2 == x {
                Ok(term)
            } else {
                core.heap.terms.app(f2, x2)
            }
        }
        Node::Proj {
            name,
            idx,
            value: inner,
        } => {
            let inner2 = instantiate_at(core, inner, subst, depth)?;
            reuse_or_make(
                core,
                term,
                Node::Proj {
                    name,
                    idx,
                    value: inner2,
                },
                keep && inner2 == inner,
            )
        }
        Node::Lam(ty, body, _) => {
            let ty2 = instantiate_at(core, ty, subst, depth)?;
            let body2 = instantiate_at(core, body, subst, next)?;
            reuse_or_make(
                core,
                term,
                Node::lam(ty2, body2),
                keep && ty2 == ty && body2 == body,
            )
        }
        Node::Pi(ty, body, _) => {
            let ty2 = instantiate_at(core, ty, subst, depth)?;
            let body2 = instantiate_at(core, body, subst, next)?;
            reuse_or_make(
                core,
                term,
                Node::pi(ty2, body2),
                keep && ty2 == ty && body2 == body,
            )
        }
        Node::Let(ty, value, body) => {
            let ty2 = instantiate_at(core, ty, subst, depth)?;
            let val2 = instantiate_at(core, value, subst, depth)?;
            let body2 = instantiate_at(core, body, subst, next)?;
            reuse_or_make(
                core,
                term,
                Node::Let(ty2, val2, body2),
                keep && ty2 == ty && val2 == value && body2 == body,
            )
        }
        Node::Sort(level) => {
            let level2 = core.level_at(level, subst.root)?;
            reuse_or_make(core, term, Node::Sort(level2), keep && level2 == level)
        }
        Node::Const { name, levels } => {
            let levels2 = core.list_at(levels, subst.root)?;
            reuse_or_make(
                core,
                term,
                Node::Const {
                    name,
                    levels: levels2,
                },
                keep && levels2 == levels,
            )
        }
        node => reuse_or_make(core, term, node, keep),
    }
}

pub(super) fn fvar_val(core: &Core<'_>, var: TermId) -> Res<Val> {
    let Node::FVar { id, .. } = core.node(var) else {
        return Err(Fail::Invalid.into());
    };
    Ok(Val(id))
}

fn check_param_val(core: &mut Core<'_>, domain: Val, param: TermId) -> Res<Val> {
    if !core.heap.terms.get(param).closed() {
        return Err(Fail::Loose.into());
    }
    let typed = core.check(param, &Scope::empty(), true)?;
    require(
        core.conv(domain, typed.ty)?,
        Reason::ConstructorParameterTypeMismatch,
    )?;
    Ok(typed.value)
}

enum StepState {
    Done(TermId),
    Tail(TermId, usize),
}
#[cfg(test)]
pub(super) fn telescope_term(
    core: &mut Core<'_>,
    ty: TermId,
    root: u32,
    prefix: &[TermId],
    arity: u32,
) -> Res<(Vec<TermId>, TermId)> {
    telescope_term_with(core, ty, root, prefix, arity, None)
}

pub(super) fn telescope_term_with(
    core: &mut Core<'_>,
    ty: TermId,
    root: u32,
    prefix: &[TermId],
    arity: u32,
    closed_cache: Option<&mut QuoteMap>,
) -> Res<(Vec<TermId>, TermId)> {
    let arity = index(arity);
    let mut vars = Vec::new();
    let mut subst = Subst::new(core, root, closed_cache);
    let mut body = ty;
    let mut used = 0_usize;
    let step: Res<StepState> = (|| {
        while used < prefix.len() {
            let Node::Pi(_, inner, _) = core.node(body) else {
                return Ok(StepState::Tail(subst.substitute_tail(core, body)?, used));
            };
            core.tick()?;
            let &param = prefix.get(used).ok_or(Fail::Invalid)?;
            if !core.heap.terms.get(param).closed() {
                return Err(Fail::Loose.into());
            }
            subst.bound.push(param);
            body = inner;
            used = used.saturating_add(1);
        }
        while vars.len() < arity {
            let Node::Pi(dom, inner, _) = core.node(body) else {
                return Ok(StepState::Tail(subst.substitute_tail(core, body)?, used));
            };
            core.tick()?;
            let domain = subst.instantiate_in_frame(core, dom)?;
            let var = binder(core, domain)?;
            subst.bound.push(var);
            vars.push(var);
            body = inner;
        }
        Ok(StepState::Done(subst.substitute_tail(core, body)?))
    })();
    let tail = match step? {
        StepState::Done(tail) => return Ok((vars, core.reduce(tail)?)),
        StepState::Tail(tail, used) => {
            let tail = core.open_term(tail)?;
            skip_params_val(core, tail, prefix.get(used..).unwrap_or_default())?
        }
    };
    telescope_val(core, tail, vars, arity)
}

fn skip_params_val(core: &mut Core<'_>, mut ty: Val, mut rest: &[TermId]) -> Res<Val> {
    while !rest.is_empty() {
        ty = core.as_pi(ty)?.ok_or(Fail::Invalid)?;
        let Cell::Pi { term, .. } = core.heap.cell(ty) else {
            let Some((&param, next)) = rest.split_first() else {
                break;
            };
            core.tick()?;
            if !core.heap.terms.get(param).closed() {
                return Err(Fail::Loose.into());
            }
            let val = core.open_term(param)?;
            ty = core.codomain(ty, val)?;
            rest = next;
            continue;
        };
        let saved = core.heap.vars_len();
        let result = (|| {
            let mut frame = core.heap.frame(ty)?;
            let mut body = term;
            while let Node::Pi(_, inner, _) = core.node(body) {
                let Some((&param, next)) = rest.split_first() else {
                    break;
                };
                core.tick()?;
                if !core.heap.terms.get(param).closed() {
                    return Err(Fail::Loose.into());
                }
                let val = core.open_term(param)?;
                core.heap.grow(&mut frame, val)?;
                body = inner;
                rest = next;
            }
            core.eval(body, frame.scope())
        })();
        core.heap.truncate_vars(saved);
        ty = result?;
    }
    Ok(ty)
}

pub(super) fn telescope_val(
    core: &mut Core<'_>,
    mut ty: Val,
    mut vars: Vec<TermId>,
    arity: usize,
) -> Res<(Vec<TermId>, TermId)> {
    while vars.len() < arity {
        ty = core
            .as_pi(ty)?
            .ok_or(Fail::Inductive(Reason::TruncatedTelescope))?;
        let Cell::Pi { term, .. } = core.heap.cell(ty) else {
            core.tick()?;
            let domain_val = core.domain(ty)?;
            let domain = core.quote(domain_val)?;
            let var = binder_with_val(core, domain, Some(domain_val))?;
            let var_val = fvar_val(core, var)?;
            vars.push(var);
            ty = core.codomain(ty, var_val)?;
            continue;
        };
        let saved = core.heap.vars_len();
        let result = (|| {
            let mut frame = core.heap.frame(ty)?;
            let mut body = term;
            while vars.len() < arity
                && let Node::Pi(dom, inner, _) = core.node(body)
            {
                core.tick()?;
                let domain_val = core.eval(dom, frame.scope())?;
                let domain = core.quote(domain_val)?;
                let var = binder_with_val(core, domain, Some(domain_val))?;
                let var_val = fvar_val(core, var)?;
                core.heap.grow(&mut frame, var_val)?;
                vars.push(var);
                body = inner;
            }
            core.eval(body, frame.scope())
        })();
        core.heap.truncate_vars(saved);
        ty = result?;
    }
    let reduced = core.whnf(ty, Mode::Full)?;
    Ok((vars, core.quote(reduced)?))
}

#[cfg(test)]
pub(super) fn case_telescope(
    core: &mut Core<'_>,
    ty: TermId,
    root: u32,
    params: &[TermId],
    fields: u32,
) -> Res<(Vec<TermId>, TermId)> {
    case_telescope_with(core, ty, root, params, fields, None)
}

pub(super) fn case_telescope_with(
    core: &mut Core<'_>,
    ty: TermId,
    root: u32,
    params: &[TermId],
    fields: u32,
    closed_cache: Option<&mut QuoteMap>,
) -> Res<(Vec<TermId>, TermId)> {
    let arity = index(fields);
    let mut vars = Vec::new();
    let mut subst = Subst::new(core, root, closed_cache);
    let saved = core.heap.vars_len();
    let step: Res<StepState> = (|| {
        let mut frame = core.heap.root_frame(root)?;
        let mut body = ty;
        let mut used = 0_usize;
        while used < params.len() {
            let Node::Pi(dom, inner, _) = core.node(body) else {
                return Ok(StepState::Tail(subst.substitute_tail(core, body)?, used));
            };
            core.tick()?;
            let &param = params.get(used).ok_or(Fail::Invalid)?;
            let domain = core.eval(dom, frame.scope())?;
            let val = check_param_val(core, domain, param)?;
            core.heap.grow(&mut frame, val)?;
            subst.bound.push(param);
            body = inner;
            used = used.saturating_add(1);
        }
        while vars.len() < arity {
            let Node::Pi(dom, inner, _) = core.node(body) else {
                return Ok(StepState::Tail(subst.substitute_tail(core, body)?, used));
            };
            core.tick()?;
            let domain = subst.instantiate_in_frame(core, dom)?;
            let var = binder(core, domain)?;
            let var_val = fvar_val(core, var)?;
            core.heap.grow(&mut frame, var_val)?;
            subst.bound.push(var);
            vars.push(var);
            body = inner;
        }
        Ok(StepState::Done(subst.substitute_tail(core, body)?))
    })();
    core.heap.truncate_vars(saved);
    let tail = match step? {
        StepState::Done(tail) => return Ok((vars, core.reduce(tail)?)),
        StepState::Tail(tail, used) => {
            let tail = core.open_term(tail)?;
            check_params_val(core, tail, params.get(used..).unwrap_or_default())?
        }
    };
    telescope_val(core, tail, vars, arity)
}

fn check_params_val(core: &mut Core<'_>, mut ty: Val, mut rest: &[TermId]) -> Res<Val> {
    while !rest.is_empty() {
        ty = core
            .as_pi(ty)?
            .ok_or(Fail::Inductive(Reason::ConstructorMissingParameter))?;
        let Cell::Pi { term, .. } = core.heap.cell(ty) else {
            let Some((&param, next)) = rest.split_first() else {
                break;
            };
            core.tick()?;
            let domain = core.domain(ty)?;
            let val = check_param_val(core, domain, param)?;
            ty = core.codomain(ty, val)?;
            rest = next;
            continue;
        };
        let saved = core.heap.vars_len();
        let result = (|| {
            let mut frame = core.heap.frame(ty)?;
            let mut body = term;
            while let Node::Pi(dom, inner, _) = core.node(body) {
                let Some((&param, next)) = rest.split_first() else {
                    break;
                };
                core.tick()?;
                let domain = core.eval(dom, frame.scope())?;
                let val = check_param_val(core, domain, param)?;
                core.heap.grow(&mut frame, val)?;
                body = inner;
                rest = next;
            }
            core.eval(body, frame.scope())
        })();
        core.heap.truncate_vars(saved);
        ty = result?;
    }
    Ok(ty)
}

pub(super) fn call_telescope(
    core: &mut Core<'_>,
    domain: TermId,
    pending: &[NameId],
    cache: &mut BTreeMap<TermId, bool>,
) -> Res<(Vec<TermId>, TermId)> {
    let mut subst = Subst::new(core, 0, None);
    let mut body = domain;
    while let Node::Pi(dom, inner, _) = core.node(body) {
        core.tick()?;
        let dom_term = subst.instantiate_in_frame(core, dom)?;
        require(
            !mentions_cached(core, dom_term, pending, cache)?,
            Reason::NonPositiveOccurrenceInDomainOrIndex,
        )?;
        let var = binder(core, dom_term)?;
        subst.bound.push(var);
        body = inner;
    }
    let tail = subst.substitute_tail(core, body)?;
    let binders = subst.bound;
    let tail = core.reduce(tail)?;
    if !matches!(core.node(tail), Node::Pi(..)) {
        return Ok((binders, tail));
    }
    let tail = core.open_term(tail)?;
    call_telescope_val(core, tail, binders, pending, cache)
}

pub(super) fn call_telescope_val(
    core: &mut Core<'_>,
    mut ty: Val,
    mut binders: Vec<TermId>,
    pending: &[NameId],
    cache: &mut BTreeMap<TermId, bool>,
) -> Res<(Vec<TermId>, TermId)> {
    loop {
        ty = core.whnf(ty, Mode::Full)?;
        if !matches!(core.heap.cell(ty), Cell::Pi { .. } | Cell::PiOf(_)) {
            return Ok((binders, core.quote(ty)?));
        }
        let Cell::Pi { term, .. } = core.heap.cell(ty) else {
            core.tick()?;
            let domain_val = core.domain(ty)?;
            let dom_term = core.quote(domain_val)?;
            require(
                !mentions_cached(core, dom_term, pending, cache)?,
                Reason::NonPositiveOccurrenceInDomainOrIndex,
            )?;
            let var = binder_with_val(core, dom_term, Some(domain_val))?;
            let var_val = fvar_val(core, var)?;
            binders.push(var);
            ty = core.codomain(ty, var_val)?;
            continue;
        };
        let saved = core.heap.vars_len();
        let result = (|| {
            let mut frame = core.heap.frame(ty)?;
            let mut body = term;
            while let Node::Pi(dom, inner, _) = core.node(body) {
                core.tick()?;
                let domain_val = core.eval(dom, frame.scope())?;
                let dom_term = core.quote(domain_val)?;
                require(
                    !mentions_cached(core, dom_term, pending, cache)?,
                    Reason::NonPositiveOccurrenceInDomainOrIndex,
                )?;
                let var = binder_with_val(core, dom_term, Some(domain_val))?;
                let var_val = fvar_val(core, var)?;
                core.heap.grow(&mut frame, var_val)?;
                binders.push(var);
                body = inner;
            }
            core.eval(body, frame.scope())
        })();
        core.heap.truncate_vars(saved);
        ty = result?;
    }
}

pub(super) fn binder(core: &mut Core<'_>, domain: TermId) -> Res<TermId> {
    binder_with_val(core, domain, None)
}

fn binder_with_val(core: &mut Core<'_>, mut domain: TermId, mut val: Option<Val>) -> Res<TermId> {
    loop {
        let (head, args) = core.unwind(domain);
        let Node::Const { name, .. } = core.node(head) else {
            break;
        };
        let inner = match args.as_slice() {
            [inner] if core.is(name, Word::OutParam) || core.is(name, Word::SemiOutParam) => *inner,
            [inner, _] if core.is(name, Word::OptParam) || core.is(name, Word::AutoParam) => *inner,
            _ => break,
        };
        let left = match val.take() {
            Some(v) => v,
            None => core.open_term(domain)?,
        };
        let right = core.open_term(inner)?;
        if !core.conv(left, right)? {
            val = Some(left);
            break;
        }
        domain = inner;
        val = Some(right);
    }
    match val {
        Some(v) => core.var_val(domain, v),
        None => core.var(domain),
    }
}

const fn mentions_child(node: Node, slot: u8) -> Option<TermId> {
    match (node, slot) {
        (Node::Let(_, _, c), 0) => Some(c),
        (Node::App(_, b, _) | Node::Lam(_, b, _) | Node::Pi(_, b, _), 0)
        | (Node::Let(_, b, _), 1) => Some(b),
        (Node::App(a, _, _) | Node::Lam(a, _, _) | Node::Pi(a, _, _), 1)
        | (Node::Let(a, _, _), 2) => Some(a),
        (Node::Proj { value, .. }, 0) => Some(value),
        _ => None,
    }
}

pub(super) fn mentions_cached(
    core: &mut Core<'_>,
    root: TermId,
    names: &[NameId],
    cache: &mut BTreeMap<TermId, bool>,
) -> Res<bool> {
    if let Some(&known) = cache.get(&root) {
        return Ok(known);
    }
    let mut stack: Vec<(TermId, u8)> = Vec::from([(root, 0)]);
    while let Some((term, mut slot)) = stack.pop() {
        let node = core.node(term);
        if slot == 0 {
            if cache.contains_key(&term) {
                continue;
            }
            core.tick()?;
            if let Node::Const { name, .. } = node {
                cache.insert(term, names.contains(&name));
                continue;
            }
        } else if let Some(prev) = slot
            .checked_sub(1)
            .and_then(|idx| mentions_child(node, idx))
            && cache.get(&prev).copied().ok_or(Fail::Invalid)?
        {
            cache.insert(term, true);
            continue;
        }
        let mut found = false;
        let mut descend = None;
        while let Some(child) = mentions_child(node, slot) {
            slot = slot.saturating_add(1);
            match cache.get(&child).copied() {
                Some(true) => {
                    found = true;
                    break;
                }
                Some(false) => {}
                None => {
                    descend = Some(child);
                    break;
                }
            }
        }
        if found {
            cache.insert(term, true);
        } else if let Some(child) = descend {
            stack.push((term, slot));
            stack.push((child, 0));
        } else {
            cache.insert(term, false);
        }
    }
    cache
        .get(&root)
        .copied()
        .ok_or_else(|| Fail::Invalid.into())
}

const PREFIX_INDEX_THRESHOLD: usize = 16;

pub(super) struct BoundPrefix {
    ids: Vec<u32>,
    min_level: Reach,
    pub(super) domains: Vec<TermId>,
    lookup: Option<LocalIndex>,
}

impl BoundPrefix {
    pub(super) fn build(core: &mut Core<'_>, vars: &[TermId]) -> Res<Self> {
        let mut ids = Vec::with_capacity(vars.len());
        let mut min_levels = Vec::with_capacity(vars.len());
        let mut ordered = core.caches.enabled(7);
        for &var in vars {
            let Node::FVar { id, .. } = core.node(var) else {
                return Err(Fail::Invalid.into());
            };
            let level = core.heap.mark(Val(id));
            min_levels.push(min_levels.last().map_or(level, |&prev| level.either(prev)));
            ordered &= ids.last().is_none_or(|&prev| prev < id);
            ids.push(id);
        }
        let mut lookup = if vars.len() > PREFIX_INDEX_THRESHOLD {
            Some(LocalIndex::with_capacity(vars.len())?)
        } else {
            None
        };
        let mut domains = Vec::with_capacity(vars.len());
        let mut memo = TelescopeMemo::new();
        for (idx, (&var, &id)) in vars.iter().zip(&ids).enumerate() {
            let ty = core.var_type(var)?;
            let abs = if idx == 0 {
                ty
            } else {
                let min_level = *min_levels.get(idx.wrapping_sub(1)).ok_or(Fail::Invalid)?;
                let locals = ids.get(..idx).ok_or(Fail::Invalid)?;
                let view = BinderView {
                    locals,
                    min_level,
                    lookup: lookup.as_ref(),
                    outer: None,
                };
                if ordered {
                    memo.binder(core, idx, ty);
                    core.abstract_in(ty, view, 0, &mut memo)?
                } else {
                    core.abstracted_with(ty, view)?
                }
            };
            domains.push(abs);
            if let Some(table) = &mut lookup {
                table.push(id, u32::try_from(idx).map_err(|_| Fail::Nodes)?)?;
            }
        }
        Ok(Self {
            ids,
            min_level: min_levels.last().copied().unwrap_or(Reach::VOID),
            domains,
            lookup,
        })
    }

    pub(super) fn bind(
        &self,
        core: &mut Core<'_>,
        extra: &[TermId],
        body: TermId,
        lambda: bool,
    ) -> Res<TermId> {
        let mut ids = Vec::with_capacity(extra.len());
        let mut min_levels = Vec::with_capacity(extra.len());
        for &var in extra {
            let Node::FVar { id, .. } = core.node(var) else {
                return Err(Fail::Invalid.into());
            };
            let level = core.heap.mark(Val(id));
            let next_min = level.either(min_levels.last().copied().unwrap_or(self.min_level));
            ids.push(id);
            min_levels.push(next_min);
        }
        let outer = if self.ids.is_empty() {
            None
        } else {
            Some((self.ids.as_slice(), self.lookup.as_ref()))
        };
        let mut lookup = LocalIndex::build(&ids)?;
        let body_min = min_levels.last().copied().unwrap_or(self.min_level);
        let mut body = core.abstracted_with(
            body,
            BinderView {
                locals: &ids,
                min_level: body_min,
                lookup: lookup.as_ref(),
                outer,
            },
        )?;
        for &var in extra.iter().rev() {
            if let Some(popped) = ids.pop()
                && let Some(lookup) = &mut lookup
            {
                lookup.pop(popped);
            }
            min_levels.pop();
            let ty = core.var_type(var)?;
            let min_level = min_levels.last().copied().unwrap_or(self.min_level);
            let ty = core.abstracted_with(
                ty,
                BinderView {
                    locals: &ids,
                    min_level,
                    lookup: lookup.as_ref(),
                    outer,
                },
            )?;
            body = core.make(if lambda {
                Node::lam(ty, body)
            } else {
                Node::pi(ty, body)
            })?;
        }
        Ok(body)
    }

    pub(super) fn domains(&self) -> &[TermId] {
        &self.domains
    }
}

pub(super) fn peel_prefix(
    core: &mut Core<'_>,
    mut cur: TermId,
    domains: &[TermId],
    verified: &mut [Option<TermId>],
    lambda: bool,
    reason: Reason,
) -> Res<TermId> {
    for (at, &expected) in domains.iter().enumerate() {
        core.tick()?;
        let (dom, next) = match core.node(cur) {
            Node::Lam(dom, next, _) if lambda => (dom, next),
            Node::Pi(dom, next, _) if !lambda => (dom, next),
            _ => return Err(Fail::Inductive(reason).into()),
        };
        let seen = verified.get_mut(at).ok_or(Fail::Invalid)?;
        if *seen != Some(dom) {
            let own_dom = core.imported(dom)?;
            exact(core, own_dom, expected, reason)?;
            *seen = Some(dom);
        }
        cur = next;
    }
    Ok(cur)
}

pub(super) fn exact(
    core: &mut Core<'_>,
    actual: TermId,
    expected: TermId,
    reason: Reason,
) -> Res<()> {
    let mut todo = Vec::from([(actual, expected)]);
    let mut seen = BTreeSet::new();
    while let Some((a, b)) = todo.pop() {
        if a == b || !seen.insert((a, b)) {
            continue;
        }
        core.tick()?;
        match (core.node(a), core.node(b)) {
            (Node::Lam(first, second, _), Node::Lam(third, last, _))
            | (Node::Pi(first, second, _), Node::Pi(third, last, _))
            | (Node::App(first, second, _), Node::App(third, last, _)) => {
                todo.extend([(first, third), (second, last)]);
            }
            (Node::Let(ty, value, body), Node::Let(other, bound, inner)) => {
                todo.extend([(ty, other), (value, bound), (body, inner)]);
            }
            (Node::Sort(u), Node::Sort(v)) => require(core.levels_equal(u, v)?, reason)?,
            (
                Node::Const { name, levels },
                Node::Const {
                    name: other,
                    levels: others,
                },
            ) => require(name == other && core.lists_equal(levels, others)?, reason)?,
            (
                Node::Proj { name, idx, value },
                Node::Proj {
                    name: other,
                    idx: at,
                    value: inner,
                },
            ) if name == other && idx == at => todo.push((value, inner)),
            _ => return Err(Fail::Inductive(reason).into()),
        }
    }
    Ok(())
}
