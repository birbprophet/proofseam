mod admit_and_tails_test;
mod differential_parity_test;
mod limits_and_controls_test;

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::string::String;
use alloc::vec::Vec;
use core::fmt::Write as _;

use super::super::fail::{Fail, Res};
use super::super::model::script::{Made, Script};
use super::super::state::Core;
use super::super::term::{Node, TermId};
use super::{Reason, binder, mentions_cached};
use crate::level::NameId;

fn inst_at_ref(
    core: &mut Core<'_>,
    term: TermId,
    value: Option<TermId>,
    root: u32,
    depth: u32,
) -> Res<TermId> {
    let info = *core.heap.terms.get(term);
    if (value.is_none() || core.heap.terms.range(term, &info) <= depth)
        && (root == 0 || info.params() == 0)
    {
        return Ok(term);
    }
    let next = depth.checked_add(1).ok_or(Fail::Nodes)?;
    let keep = !term.is_base();
    match info.node() {
        Node::BVar(idx) if idx < depth => Ok(term),
        Node::BVar(idx) if idx == depth => value.ok_or_else(|| Fail::Invalid.into()),
        Node::BVar(idx) => core.make(Node::BVar(idx.checked_sub(1).ok_or(Fail::Invalid)?)),
        Node::App(f, x, _) => {
            let f2 = inst_at_ref(core, f, value, root, depth)?;
            let x2 = inst_at_ref(core, x, value, root, depth)?;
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
            let inner2 = inst_at_ref(core, inner, value, root, depth)?;
            if keep && inner2 == inner {
                Ok(term)
            } else {
                core.make(Node::Proj {
                    name,
                    idx,
                    value: inner2,
                })
            }
        }
        Node::Lam(ty, body, _) => {
            let ty2 = inst_at_ref(core, ty, value, root, depth)?;
            let body2 = inst_at_ref(core, body, value, root, next)?;
            if keep && ty2 == ty && body2 == body {
                Ok(term)
            } else {
                core.make(Node::lam(ty2, body2))
            }
        }
        Node::Pi(ty, body, _) => {
            let ty2 = inst_at_ref(core, ty, value, root, depth)?;
            let body2 = inst_at_ref(core, body, value, root, next)?;
            if keep && ty2 == ty && body2 == body {
                Ok(term)
            } else {
                core.make(Node::pi(ty2, body2))
            }
        }
        Node::Let(ty, bound, body) => {
            let ty2 = inst_at_ref(core, ty, value, root, depth)?;
            let bound2 = inst_at_ref(core, bound, value, root, depth)?;
            let body2 = inst_at_ref(core, body, value, root, next)?;
            if keep && ty2 == ty && bound2 == bound && body2 == body {
                Ok(term)
            } else {
                core.make(Node::Let(ty2, bound2, body2))
            }
        }
        Node::Sort(level) => {
            let level2 = core.level_at(level, root)?;
            if keep && level2 == level {
                Ok(term)
            } else {
                core.make(Node::Sort(level2))
            }
        }
        Node::Const { name, levels } => {
            let levels2 = core.list_at(levels, root)?;
            if keep && levels2 == levels {
                Ok(term)
            } else {
                core.make(Node::Const {
                    name,
                    levels: levels2,
                })
            }
        }
        node => {
            if keep {
                Ok(term)
            } else {
                core.make(node)
            }
        }
    }
}

fn telescope_ref(core: &mut Core<'_>, mut ty: TermId, arity: u32) -> Res<(Vec<TermId>, TermId)> {
    let mut vars = Vec::new();
    for _ in 0..arity {
        core.tick()?;
        ty = core.reduce(ty)?;
        let Node::Pi(domain, body, _) = core.node(ty) else {
            return Err(Fail::Inductive(Reason::TruncatedTelescope).into());
        };
        let var = binder(core, domain)?;
        vars.push(var);
        ty = inst_at_ref(core, body, Some(var), 0, 0)?;
    }
    Ok((vars, core.reduce(ty)?))
}

fn case_ref_ty(
    core: &mut Core<'_>,
    mut ty: TermId,
    params: &[TermId],
    fields: u32,
) -> Res<(Vec<TermId>, TermId)> {
    for &param in params {
        let pi = core.reduce(ty)?;
        let Node::Pi(domain, body, _) = core.node(pi) else {
            return Err(Fail::Inductive(Reason::ConstructorMissingParameter).into());
        };
        let expected = core.type_of(param)?;
        if !core.equal(domain, expected)? {
            return Err(Fail::Inductive(Reason::ConstructorParameterTypeMismatch).into());
        }
        ty = inst_at_ref(core, body, Some(param), 0, 0)?;
    }
    telescope_ref(core, ty, fields)
}

fn call_ref(core: &mut Core<'_>, domain: TermId, pending: &[NameId]) -> Res<(Vec<TermId>, TermId)> {
    let mut binders = Vec::new();
    let mut ty = core.reduce(domain)?;
    while let Node::Pi(dom, body, _) = core.node(ty) {
        if mentions_cached(core, dom, pending, &mut BTreeMap::new())? {
            return Err(Fail::Inductive(Reason::NonPositiveOccurrenceInDomainOrIndex).into());
        }
        let var = binder(core, dom)?;
        binders.push(var);
        let next = inst_at_ref(core, body, Some(var), 0, 0)?;
        ty = core.reduce(next)?;
    }
    Ok((binders, ty))
}

fn base_script() -> Made<Script> {
    Script::parse(
        "(axiom A () Type)\n\
         (axiom P () (-> A Type))\n\
         (axiom B () Type)\n\
         (axiom defaultA () A)\n\
         (def outParam (u) (! (a (S u)) (S u)) (\\ (a (S u)) a))\n\
         (def semiOutParam (u) (! (a (S u)) (S u)) (\\ (a (S u)) a))\n\
         (def optParam (u) (! (a (S u)) (v a) (S u)) (\\ (a (S u)) (v a) a))\n\
         (def autoParam (u) (! (a (S u)) (t A) (S u)) (\\ (a (S u)) (t A) a))\n\
         (def outId (u) (-> (S u) (S u)) (\\ (a (S u)) a))\n\
         (def piAlias () (-> Type Type) (\\ (x Type) (! (y x) x)))\n\
         (def midAlias () (-> A (S 2)) (\\ (x A) (! (y (P x)) (z (P x)) Type)))\n\
         (def callAlias () (-> Type Type) (\\ (x Type) (! (y A) (P y))))\n\
         (axiom badTarget () A)\n",
    )
}

fn mk_const(core: &mut Core<'_>, name: &str) -> Res<(NameId, TermId)> {
    let id = core.names.lookup(name).ok_or(Fail::Invalid)?;
    let term = core.make(Node::Const {
        name: id,
        levels: 0,
    })?;
    Ok((id, term))
}

fn mk_dep_pi(
    core: &mut Core<'_>,
    count: usize,
    with_wrappers: bool,
    with_let: bool,
    tail: TermId,
) -> Res<TermId> {
    let (_, a_term) = mk_const(core, "A")?;
    let (_, p_term) = mk_const(core, "P")?;
    let (_, def_a) = mk_const(core, "defaultA")?;
    let (opt_id, _) = mk_const(core, "optParam")?;
    let (auto_id, _) = mk_const(core, "autoParam")?;
    let (output_id, _) = mk_const(core, "outParam")?;
    let (semi_id, _) = mk_const(core, "semiOutParam")?;
    let sort1 = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
    let sort1_term = core.make(Node::Sort(sort1))?;
    let one_list = core.heap.terms.level_list(&[sort1])?;
    let opt_c = core.make(Node::Const {
        name: opt_id,
        levels: one_list,
    })?;
    let auto_c = core.make(Node::Const {
        name: auto_id,
        levels: one_list,
    })?;
    let output_c = core.make(Node::Const {
        name: output_id,
        levels: one_list,
    })?;
    let semi_c = core.make(Node::Const {
        name: semi_id,
        levels: one_list,
    })?;
    let mut doms = Vec::with_capacity(count);
    for idx in 0..count {
        let mut dom = if idx == 0 {
            a_term
        } else {
            let bv = core.make(Node::BVar(
                u32::try_from(idx.saturating_sub(1)).map_err(|_| Fail::Nodes)?,
            ))?;
            let p_bv = core.app(p_term, bv)?;
            if with_let && idx % 5 == 0 {
                let bv0 = core.make(Node::BVar(0))?;
                core.make(Node::Let(sort1_term, p_bv, bv0))?
            } else {
                p_bv
            }
        };
        if with_wrappers && idx == 0 {
            dom = core.apps(opt_c, &[dom, def_a])?;
        } else if with_wrappers && idx % 7 == 1 {
            dom = core.app(output_c, dom)?;
        } else if with_wrappers && idx % 7 == 2 {
            dom = core.app(semi_c, dom)?;
        } else if with_wrappers && idx % 7 == 3 {
            dom = core.apps(auto_c, &[dom, def_a])?;
        }
        doms.push(dom);
    }
    let mut ty = tail;
    for &dom in doms.iter().rev() {
        ty = core.make(Node::pi(dom, ty))?;
    }
    Ok(ty)
}

fn format_term(core: &Core<'_>, term: TermId, out: &mut String, seen: &mut BTreeSet<TermId>) {
    match core.node(term) {
        Node::BVar(idx) => {
            let _ = write!(out, "#{idx}");
        }
        Node::FVar { id, .. } => match core.var_types.get(&id).copied() {
            Some(ty) if seen.insert(ty) => {
                out.push_str("(fv:");
                format_term(core, ty, out, seen);
                out.push(')');
                seen.remove(&ty);
            }
            _ => {
                let _ = write!(out, "(fv#{id})");
            }
        },
        Node::Sort(lvl) => {
            let _ = write!(out, "(S {})", lvl.0);
        }
        Node::Const { name, levels } => {
            let _ = write!(out, "({}@{levels})", core.names.get(name).unwrap_or("?"));
        }
        Node::App(f, x, _) => {
            out.push('(');
            format_term(core, f, out, seen);
            out.push(' ');
            format_term(core, x, out, seen);
            out.push(')');
        }
        Node::Lam(ty, body, _) => {
            out.push_str("(\\ ");
            format_term(core, ty, out, seen);
            out.push(' ');
            format_term(core, body, out, seen);
            out.push(')');
        }
        Node::Pi(ty, body, _) => {
            out.push_str("(! ");
            format_term(core, ty, out, seen);
            out.push(' ');
            format_term(core, body, out, seen);
            out.push(')');
        }
        Node::Let(ty, val, body) => {
            out.push_str("(let ");
            format_term(core, ty, out, seen);
            out.push(' ');
            format_term(core, val, out, seen);
            out.push(' ');
            format_term(core, body, out, seen);
            out.push(')');
        }
        Node::Nat(id) => {
            let _ = write!(out, "(nat {id})");
        }
        Node::Str(id) => {
            let _ = write!(out, "(str {id})");
        }
        Node::Bytes(id) => {
            let _ = write!(out, "(bytes {id})");
        }
        Node::Proj { name, idx, value } => {
            let _ = write!(out, "(. {} {idx} ", core.names.get(name).unwrap_or("?"));
            format_term(core, value, out, seen);
            out.push(')');
        }
    }
}

fn describe_telescope(core: &Core<'_>, vars: &[TermId], tail: TermId) -> Res<Vec<String>> {
    let mut parts = Vec::with_capacity(vars.len().saturating_add(1));
    for &var in vars {
        let ty = core.var_type(var)?;
        let mut s = String::new();
        format_term(core, ty, &mut s, &mut BTreeSet::new());
        parts.push(s);
    }
    let mut s = String::new();
    format_term(core, tail, &mut s, &mut BTreeSet::new());
    parts.push(s);
    Ok(parts)
}
