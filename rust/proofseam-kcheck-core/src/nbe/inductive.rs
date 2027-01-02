mod family;
mod telescope;

use alloc::collections::{BTreeMap, BTreeSet};
use alloc::sync::Arc;
use alloc::vec::Vec;

use self::telescope::{BoundPrefix, exact, open_declared_type, peel_prefix, telescope_term_with};
#[cfg(test)]
use self::telescope::{
    Subst, binder, call_telescope, call_telescope_val, case_telescope, fvar_val, instantiate_at,
    instantiate_in_frame, mentions_cached, telescope_term, telescope_val,
};
use super::constant::{Ctor, Inductive, Kind, ProjField, ProjIndex, Proof, Recursor, Rule, Traits};
use super::decl::{Header, begin, check_header};
use super::fail::{Fail, Reason, Res};
use super::library::{Draft, Library};
#[cfg(test)]
use super::quote::{BinderView, LocalIndex, TelescopeMemo};
use super::recall::QuoteMap;
use super::state::Core;
use super::table::index;
use super::term::{Node, TermId};
#[cfg(test)]
use super::value::Reach;
use super::value::Scope;
use super::words::Word;
use crate::env::InductiveFlags;
use crate::level::{LevelId, NameId};

#[derive(Clone, Debug)]
pub(super) struct TypeDecl {
    pub(super) header: Header,
    pub(super) params: u32,
    pub(super) indices: u32,
    pub(super) nested: u32,
    pub(super) all: Vec<NameId>,
    pub(super) ctors: Vec<NameId>,
    pub(super) recursive: bool,
    pub(super) reflexive: bool,
    pub(super) flags: InductiveFlags,
}

#[derive(Clone, Debug)]
pub(super) struct CtorDecl {
    pub(super) header: Header,
    pub(super) induct: NameId,
    pub(super) cidx: u32,
    pub(super) params: u32,
    pub(super) fields: u32,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct RuleDecl {
    pub(super) ctor: NameId,
    pub(super) fields: u32,
    pub(super) rhs: TermId,
}

#[derive(Clone, Debug)]
pub(super) struct RecDecl {
    pub(super) header: Header,
    pub(super) all: Vec<NameId>,
    pub(super) params: u32,
    pub(super) indices: u32,
    pub(super) motives: u32,
    pub(super) minors: u32,
    pub(super) rules: Vec<RuleDecl>,
    pub(super) k: bool,
}

#[derive(Clone, Debug, Default)]
pub(super) struct Block {
    pub(super) types: Vec<TypeDecl>,
    pub(super) ctors: Vec<CtorDecl>,
    pub(super) recs: Vec<RecDecl>,
}

struct Case {
    name: NameId,
    fields: Vec<TermId>,
    sorts: Vec<LevelId>,
    mentions: bool,
    result: Vec<TermId>,
    value: TermId,
    calls: Vec<Call>,
    singleton: bool,
}

struct Call {
    target: usize,
    binders: Vec<TermId>,
    args: Vec<TermId>,
}

struct Member {
    name: NameId,
    base: TermId,
    indices: Vec<TermId>,
    cases: Vec<Case>,
}

const CLOSED_CACHE_LIMIT: usize = 1 << 22;

struct Family<'a> {
    block: &'a Block,
    pending: Vec<NameId>,
    params: Vec<TermId>,
    level: LevelId,
    members: Vec<Member>,
    mentions_cache: BTreeMap<TermId, bool>,
    closed_cache: QuoteMap,
}

#[derive(Clone, Copy)]
struct Shape {
    v320: bool,
    traits: Traits,
}

impl Shape {
    const fn large(self) -> bool {
        self.traits.has(Traits::LARGE)
    }

    const fn ruled(self) -> bool {
        !self.v320 || self.large()
    }
}

fn same_mutual_flags(first: Traits, own: Traits) -> Res<()> {
    for (one, reason) in [
        (Traits::IMPREDICATIVE, Reason::IncorrectImpredicativityFlag),
        (Traits::K, Reason::IncorrectKLikeFlag),
        (Traits::LARGE, Reason::IncorrectLargeEliminationFlag),
    ] {
        require(first.has(one) == own.has(one), reason)?;
    }
    Ok(())
}

const fn declared(flags: InductiveFlags) -> Traits {
    match flags {
        InductiveFlags::V310 => Traits(0),
        InductiveFlags::V320 {
            is_impredicative,
            is_k,
            has_projections,
            has_eta,
            has_large_elim,
        } => Traits(0)
            .with(Traits::IMPREDICATIVE, is_impredicative)
            .with(Traits::K, is_k)
            .with(Traits::PROJECTIONS, has_projections)
            .with(Traits::ETA, has_eta)
            .with(Traits::LARGE, has_large_elim),
    }
}

fn require(valid: bool, reason: Reason) -> Res<()> {
    if valid {
        Ok(())
    } else {
        Err(Fail::Inductive(reason).into())
    }
}

fn count(n: usize) -> Res<u32> {
    u32::try_from(n).map_err(|_| Fail::Nodes.into())
}

fn special(library: &Library, name: NameId) -> bool {
    [Word::Nat, Word::Bool, Word::Eq, Word::Iff, Word::Nonempty]
        .into_iter()
        .any(|word| library.word(word) == name)
}

fn names(block: &Block) -> impl Iterator<Item = NameId> {
    let types = block.types.iter().map(|decl| decl.header.name);
    let ctors = block.ctors.iter().map(|decl| decl.header.name);
    let recs = block.recs.iter().map(|decl| decl.header.name);
    types.chain(ctors).chain(recs)
}

const fn size(block: &Block) -> usize {
    block
        .types
        .len()
        .saturating_add(block.ctors.len())
        .saturating_add(block.recs.len())
}

pub(super) fn foretell(draft: &mut Draft<'_>, block: &Block, v320: bool) -> Res<bool> {
    let fresh: BTreeSet<NameId> = names(block).collect();
    let plain = v320
        && !block.types.is_empty()
        && fresh.len() == size(block)
        && block.types.iter().all(|decl| {
            decl.flags != InductiveFlags::V310 && !special(draft.library, decl.header.name)
        })
        && fresh.iter().all(|&name| draft.constant(name).is_none());
    if !plain {
        return Ok(false);
    }
    for decl in &block.types {
        add(draft, &decl.header, Kind::Pending)?;
    }
    for decl in &block.ctors {
        add(draft, &decl.header, Kind::Constructor(decl.shape()))?;
    }
    let shape = Shape {
        v320,
        traits: Traits(0),
    };
    install(draft, block, shape)?;
    Ok(true)
}

fn add(draft: &mut Draft<'_>, header: &Header, kind: Kind) -> Res<()> {
    let constant = draft.made(&header.params, header.ty, kind)?;
    draft.own.add(header.name, constant);
    Ok(())
}

impl CtorDecl {
    fn shape(&self) -> Ctor {
        Ctor {
            induct: self.induct,
            cidx: self.cidx,
            params: index(self.params),
            fields: index(self.fields),
        }
    }
}

pub(super) fn admit_family(core: &mut Core<'_>, block: &Block) -> Res<Option<Word>> {
    begin(core, false);
    if core.heap.has_erased() {
        core.reset();
    }
    core.caches.begin_pending();
    let certified = check_family(core, block);
    core.caches.end_pending();
    certified
}

fn check_family(core: &mut Core<'_>, block: &Block) -> Res<Option<Word>> {
    let first = block
        .types
        .first()
        .ok_or(Fail::Inductive(Reason::EmptyFamily))?;
    let fresh: BTreeSet<NameId> = names(block).collect();
    require(fresh.len() == size(block), Reason::DuplicateDeclaration)?;
    for decl in &block.types {
        check_header(core, &decl.header)?;
    }
    for decl in &block.types {
        add(&mut core.draft(), &decl.header, Kind::Pending)?;
    }
    let mut family = open_family(core, block, first)?;
    for decl in &block.ctors {
        check_header(core, &decl.header)?;
    }
    for decl in &block.ctors {
        let kind = Kind::Constructor(decl.shape());
        add(&mut core.draft(), &decl.header, kind)?;
    }
    let recursive = family.cases(core)?;
    let shape = family.shape(core, recursive)?;
    let word = family.primitive(core)?;
    family.recursors(core, shape)?;
    install(&mut core.draft(), block, shape)?;
    Ok(word)
}

fn install(draft: &mut Draft<'_>, block: &Block, shape: Shape) -> Res<()> {
    let compiled = compile(draft, block, shape);
    draft.affordable()?;
    compiled
}

fn compile(draft: &mut Draft<'_>, block: &Block, shape: Shape) -> Res<()> {
    for (at, decl) in block.types.iter().enumerate() {
        let traits = match decl.flags {
            InductiveFlags::V320 { .. } => declared(decl.flags),
            InductiveFlags::V310 => Traits((shape.traits.0 | Traits::ETA.0) ^ Traits::ETA.0)
                .with(Traits::ETA, shape.traits.has(Traits::ETA) && at == 0)
                .with(
                    Traits::PROJECTIONS,
                    decl.ctors.len() == 1 && decl.indices == 0,
                ),
        };
        let mut result = decl.header.ty;
        while let Node::Pi(_, body, _) = draft.node(result) {
            result = body;
        }
        let sort = match draft.node(result) {
            Node::Sort(level) => Some(level),
            _ => None,
        };
        let proof = match sort {
            Some(level) if draft.levels.is_always_zero(level) => Proof::Always,
            Some(level) if draft.levels.is_nonzero(level) => Proof::Never,
            _ => Proof::Maybe,
        };
        let proj = if traits.has(Traits::PROJECTIONS) && decl.indices == 0 && decl.ctors.len() == 1
        {
            index_proj_fields(draft, decl)
        } else {
            None
        };
        let info = Inductive {
            params: index(decl.params),
            indices: index(decl.indices),
            ctors: decl.ctors.clone(),
            all: decl.all.clone(),
            traits: traits.with(Traits::GUARDED, !shape.v320 && proof != Proof::Never),
            v320: shape.v320,
            proof,
            proj,
        };
        let below = draft.library.inductives.len();
        let id = count(below.saturating_add(draft.own.inductives.len()))?;
        draft.own.inductives.push(info);
        let constant = draft.own.constant_mut(decl.header.name);
        constant.ok_or(Fail::Invalid)?.kind = Kind::Inductive(id);
    }
    for decl in &block.recs {
        let prefix = index(decl.params)
            .saturating_add(index(decl.motives))
            .saturating_add(index(decl.minors));
        let induct = major_name(draft, decl)?;
        let (eta, proof) = draft.inductive(induct).map_or((false, Proof::Maybe), |i| {
            (i.traits.has(Traits::ETA), i.proof)
        });
        let below = draft.library.recursors.len();
        let id = count(below.saturating_add(draft.own.recursors.len()))?;
        let mut rules = Vec::with_capacity(decl.rules.len());
        for rule in &decl.rules {
            rules.push(compile_rule(draft, rule, prefix)?);
        }
        draft.own.recursors.push(Recursor {
            prefix,
            major: prefix.saturating_add(index(decl.indices)),
            params: index(decl.params),
            rules,
            k: decl.k,
            induct,
            eta,
            proof,
        });
        add(draft, &decl.header, Kind::Recursor(id))?;
    }
    Ok(())
}

fn index_proj_fields(draft: &mut Draft<'_>, decl: &TypeDecl) -> Option<ProjIndex> {
    let &[ctor] = decl.ctors.as_slice() else {
        return None;
    };
    let constant = *draft.constant(ctor)?;
    let Kind::Constructor(ctor_shape) = constant.kind else {
        return None;
    };
    let params = index(decl.params);
    if ctor_shape.induct != decl.header.name || ctor_shape.params != params {
        return None;
    }
    let mut body = constant.ty;
    for _ in 0..params {
        let Node::Pi(_, inner, _) = draft.node(body) else {
            return None;
        };
        body = inner;
    }
    let fields_body = body;
    let mut fields = Vec::with_capacity(ctor_shape.fields);
    let mut first_dependent = u32::MAX;
    for field in 0..ctor_shape.fields {
        let Node::Pi(dom, inner, _) = draft.node(body) else {
            break;
        };
        let Some(field_u32) = u32::try_from(field).ok() else {
            break;
        };
        let Some(dom_term) = draft.source.base().get(dom.0) else {
            break;
        };
        let Some(inner_term) = draft.source.base().get(inner.0) else {
            break;
        };
        let dependent = inner_term.uses_bound();
        if dependent && first_dependent == u32::MAX {
            first_dependent = field_u32;
        }
        let mut flags = 0_u8;
        if dependent {
            flags |= ProjField::DEPENDS;
        }
        if dom_term.closed() {
            flags |= ProjField::CLOSED;
        } else if let Node::BVar(bvar) = dom_term.node()
            && bvar >= field_u32
            && index(bvar.wrapping_sub(field_u32)) < params
        {
            flags |= ProjField::PARAM;
        }
        fields.push(ProjField { domain: dom, flags });
        body = inner;
    }
    Some(ProjIndex {
        body: fields_body,
        first_dependent,
        fields: Arc::from(fields),
    })
}

fn compile_rule(draft: &mut Draft<'_>, rule: &RuleDecl, prefix: usize) -> Res<Rule> {
    let fields = index(rule.fields);
    let total = prefix.saturating_add(fields);
    let mut body = rule.rhs;
    for _ in 0..total {
        let Node::Lam(_, inner, _) = draft.node(body) else {
            return Err(Fail::Invalid.into());
        };
        body = inner;
    }
    let (head, args) = unwind(draft, body);
    let Node::BVar(minor) = draft.node(head) else {
        return Err(Fail::Invalid.into());
    };
    let (plain, calls) = args.split_at_checked(fields).ok_or(Fail::Invalid)?;
    for (var, idx) in plain.iter().rev().zip(0..) {
        if draft.node(*var) != Node::BVar(idx) {
            return Err(Fail::Invalid.into());
        }
    }
    let start = draft
        .library
        .calls
        .len()
        .saturating_add(draft.own.calls.len());
    if !calls.iter().all(|&call| draft.owns(call)) {
        return Err(Fail::Invalid.into());
    }
    draft.own.calls.extend(calls);
    Ok(Rule {
        ctor: rule.ctor,
        fields,
        minor: total
            .checked_sub(index(minor))
            .and_then(|at| at.checked_sub(1))
            .filter(|&at| at < prefix)
            .ok_or(Fail::Invalid)?,
        calls: (start, calls.len()),
    })
}

fn major_name(draft: &mut Draft<'_>, decl: &RecDecl) -> Res<NameId> {
    let skip = decl
        .params
        .saturating_add(decl.motives)
        .saturating_add(decl.minors)
        .saturating_add(decl.indices);
    let mut ty = decl.header.ty;
    for _ in 0..skip {
        let Node::Pi(_, body, _) = draft.node(ty) else {
            return Err(Fail::Invalid.into());
        };
        ty = body;
    }
    let Node::Pi(domain, _, _) = draft.node(ty) else {
        return Err(Fail::Invalid.into());
    };
    let (head, _) = unwind(draft, domain);
    match draft.node(head) {
        Node::Const { name, .. } => Ok(name),
        _ => Err(Fail::Invalid.into()),
    }
}

fn unwind(draft: &mut Draft<'_>, mut term: TermId) -> (TermId, Vec<TermId>) {
    let mut args = Vec::new();
    while let Node::App(f, x, _) = draft.node(term) {
        args.push(x);
        term = f;
    }
    args.reverse();
    (term, args)
}

fn open_family<'a>(core: &mut Core<'_>, block: &'a Block, first: &TypeDecl) -> Res<Family<'a>> {
    let mut closed_cache = QuoteMap::new(CLOSED_CACHE_LIMIT);
    let (params, _) = telescope_term_with(core, first.header.ty, 0, &[], first.params, None)?;
    let mut levels = Vec::new();
    for &name in &first.header.params {
        levels.push(core.levels.param(name).ok_or(Fail::Nodes)?);
    }
    let all: Vec<NameId> = block.types.iter().map(|t| t.header.name).collect();
    let mut result = None;
    let mut members = Vec::new();
    let mut constructors = block.ctors.iter();
    for decl in &block.types {
        require(
            decl.all == all
                && decl.header.params == first.header.params
                && decl.params == first.params
                && decl.nested == first.nested,
            Reason::InconsistentMutualFamily,
        )?;
        let head = core.con(decl.header.name, &levels)?;
        let Node::Const {
            levels: levels_id, ..
        } = core.node(head)
        else {
            return Err(Fail::Invalid.into());
        };
        let base = core.apps(head, &params)?;
        core.check(base, &Scope::empty(), false)?;
        let (decl_ty, root) = open_declared_type(core, decl.header.name, levels_id)?;
        let (indices, sort) = telescope_term_with(
            core,
            decl_ty,
            root,
            &params,
            decl.indices,
            Some(&mut closed_cache),
        )?;
        let Node::Sort(level) = core.node(sort) else {
            return Err(Fail::Inductive(Reason::InvalidIndexTelescope).into());
        };
        require(
            core.levels_equal(*result.get_or_insert(level), level)?,
            Reason::InconsistentResultUniverses,
        )?;
        for (at, &name) in decl.ctors.iter().enumerate() {
            let ctor = constructors
                .next()
                .ok_or(Fail::Inductive(Reason::MissingConstructor))?;
            require(
                ctor.header.name == name
                    && ctor.induct == decl.header.name
                    && ctor.cidx == count(at)?
                    && ctor.params == decl.params
                    && ctor.header.params == decl.header.params,
                Reason::ConstructorMetadataMismatch,
            )?;
        }
        members.push(Member {
            name: decl.header.name,
            base,
            indices,
            cases: Vec::new(),
        });
    }
    require(constructors.next().is_none(), Reason::ExtraConstructor)?;
    Ok(Family {
        block,
        pending: all,
        params,
        level: result.ok_or(Fail::Invalid)?,
        members,
        mentions_cache: BTreeMap::new(),
        closed_cache,
    })
}

impl Case {
    fn check_rule(
        &self,
        core: &mut Core<'_>,
        rule: &RuleDecl,
        minor: TermId,
        prefix: &BoundPrefix,
        verified: &mut [Option<TermId>],
        functions: &[TermId],
    ) -> Res<()> {
        require(
            rule.ctor == self.name && index(rule.fields) == self.fields.len(),
            Reason::RuleConstructorOrArityMismatch,
        )?;
        let mut body = core.apps(minor, &self.fields)?;
        for call in &self.calls {
            let arg = call.apply(core, functions, true)?;
            body = core.app(body, arg)?;
        }
        let rhs_tail = prefix.bind(core, &self.fields, body, true)?;
        let raw_tail = peel_prefix(
            core,
            rule.rhs,
            prefix.domains(),
            verified,
            true,
            Reason::RecursorRuleMismatch,
        )?;
        let own_tail = core.imported(raw_tail)?;
        exact(core, own_tail, rhs_tail, Reason::RecursorRuleMismatch)
    }
}

impl Call {
    fn apply(&self, core: &mut Core<'_>, functions: &[TermId], lambda: bool) -> Res<TermId> {
        let head = *functions.get(self.target).ok_or(Fail::Invalid)?;
        let body = core.apps(head, &self.args)?;
        core.bound(&self.binders, body, lambda)
    }
}

#[cfg(test)]
mod closed_dag_test;
#[cfg(test)]
mod family_discover_test;
#[cfg(test)]
mod inductive_telescope_test;
#[cfg(test)]
mod recursor_prefix_test;
#[cfg(test)]
mod telescope_memo_test;
