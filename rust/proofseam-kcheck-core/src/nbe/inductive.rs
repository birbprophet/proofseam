use alloc::collections::{BTreeMap, BTreeSet};
use alloc::format;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;

use super::constant::{Ctor, Inductive, Kind, ProjField, ProjIndex, Proof, Recursor, Rule, Traits};
use super::decl::{Header, check_params};
use super::decl::{begin, check_header, check_scope};
use super::fail::{Fail, Reason, Res};
use super::library::{Draft, Library};
use super::quote::{BinderView, LocalIndex, TelescopeMemo};
use super::recall::QuoteMap;
use super::state::{Core, Mode};
use super::table::index;
use super::term::{Node, TermId};
use super::value::{Cell, Scope, Val};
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
    begin(core);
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
        while let Node::Pi(_, body) = draft.node(result) {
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
        let Node::Pi(_, inner) = draft.node(body) else {
            return None;
        };
        body = inner;
    }
    let fields_body = body;
    let mut fields = Vec::with_capacity(ctor_shape.fields);
    let mut first_dependent = u32::MAX;
    for field in 0..ctor_shape.fields {
        let Node::Pi(dom, inner) = draft.node(body) else {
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
        } else if let Node::BVar(bvar) = dom_term.node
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
        let Node::Lam(_, inner) = draft.node(body) else {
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
        let Node::Pi(_, body) = draft.node(ty) else {
            return Err(Fail::Invalid.into());
        };
        ty = body;
    }
    let Node::Pi(domain, _) = draft.node(ty) else {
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
    while let Node::App(f, x) = draft.node(term) {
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

struct Subst<'a> {
    memo: TelescopeMemo,
    bound: Vec<TermId>,
    root: u32,
    persist: bool,
    closed_cache: Option<&'a mut QuoteMap>,
}

fn open_declared_type(core: &mut Core<'_>, name: NameId, levels: u32) -> Res<(TermId, u32)> {
    let root = core.const_root(name, levels)?;
    let ty = core.constant(name).ok_or(Fail::Unknown(name))?.ty;
    Ok((ty, root))
}

#[cfg(test)]
fn instantiate_in_frame(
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
    const fn new(core: &Core<'_>, root: u32, closed_cache: Option<&'a mut QuoteMap>) -> Self {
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

    fn instantiate_in_frame(&mut self, core: &mut Core<'_>, term: TermId) -> Res<TermId> {
        let info = core.heap.terms.get(term);
        if info.closed() && (self.root == 0 || info.params() == 0) {
            return core.imported(term);
        }
        self.memo.binder(core, self.bound.len(), term);
        instantiate_at(core, term, self, 0)
    }

    fn substitute_tail(&mut self, core: &mut Core<'_>, body: TermId) -> Res<TermId> {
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

fn instantiate_at(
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
    let result = instantiate_node(core, term, info.node, subst, depth, next);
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
        Node::App(f, x) => {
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
        Node::Lam(ty, body) => {
            let ty2 = instantiate_at(core, ty, subst, depth)?;
            let body2 = instantiate_at(core, body, subst, next)?;
            reuse_or_make(
                core,
                term,
                Node::Lam(ty2, body2),
                keep && ty2 == ty && body2 == body,
            )
        }
        Node::Pi(ty, body) => {
            let ty2 = instantiate_at(core, ty, subst, depth)?;
            let body2 = instantiate_at(core, body, subst, next)?;
            reuse_or_make(
                core,
                term,
                Node::Pi(ty2, body2),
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

fn fvar_val(core: &Core<'_>, var: TermId) -> Res<Val> {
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
fn telescope_term(
    core: &mut Core<'_>,
    ty: TermId,
    root: u32,
    prefix: &[TermId],
    arity: u32,
) -> Res<(Vec<TermId>, TermId)> {
    telescope_term_with(core, ty, root, prefix, arity, None)
}

fn telescope_term_with(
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
            let Node::Pi(_, inner) = core.node(body) else {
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
            let Node::Pi(dom, inner) = core.node(body) else {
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
            while let Node::Pi(_, inner) = core.node(body) {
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

fn telescope_val(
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
                && let Node::Pi(dom, inner) = core.node(body)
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
fn case_telescope(
    core: &mut Core<'_>,
    ty: TermId,
    root: u32,
    params: &[TermId],
    fields: u32,
) -> Res<(Vec<TermId>, TermId)> {
    case_telescope_with(core, ty, root, params, fields, None)
}

fn case_telescope_with(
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
            let Node::Pi(dom, inner) = core.node(body) else {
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
            let Node::Pi(dom, inner) = core.node(body) else {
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
            while let Node::Pi(dom, inner) = core.node(body) {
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

fn call_telescope(
    core: &mut Core<'_>,
    domain: TermId,
    pending: &[NameId],
    cache: &mut BTreeMap<TermId, bool>,
) -> Res<(Vec<TermId>, TermId)> {
    let mut subst = Subst::new(core, 0, None);
    let mut body = domain;
    while let Node::Pi(dom, inner) = core.node(body) {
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

fn call_telescope_val(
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
            while let Node::Pi(dom, inner) = core.node(body) {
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

fn binder(core: &mut Core<'_>, domain: TermId) -> Res<TermId> {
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
        (Node::App(_, b) | Node::Lam(_, b) | Node::Pi(_, b), 0) | (Node::Let(_, b, _), 1) => {
            Some(b)
        }
        (Node::App(a, _) | Node::Lam(a, _) | Node::Pi(a, _), 1) | (Node::Let(a, _, _), 2) => {
            Some(a)
        }
        (Node::Proj { value, .. }, 0) => Some(value),
        _ => None,
    }
}

fn mentions_cached(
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

struct BoundPrefix {
    ids: Vec<u32>,
    min_level: u32,
    domains: Vec<TermId>,
    lookup: Option<LocalIndex>,
}

impl BoundPrefix {
    fn build(core: &mut Core<'_>, vars: &[TermId]) -> Res<Self> {
        let mut ids = Vec::with_capacity(vars.len());
        let mut min_levels = Vec::with_capacity(vars.len());
        let mut ordered = core.caches.enabled(7);
        for &var in vars {
            let Node::FVar { id, .. } = core.node(var) else {
                return Err(Fail::Invalid.into());
            };
            let level = core.heap.level(Val(id)).max(1);
            min_levels.push(min_levels.last().copied().unwrap_or(level).min(level));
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
            min_level: min_levels.last().copied().unwrap_or(u32::MAX),
            domains,
            lookup,
        })
    }

    fn bind(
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
            let level = core.heap.level(Val(id)).max(1);
            let next_min = min_levels
                .last()
                .copied()
                .unwrap_or(self.min_level)
                .min(level);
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
                Node::Lam(ty, body)
            } else {
                Node::Pi(ty, body)
            })?;
        }
        Ok(body)
    }

    fn domains(&self) -> &[TermId] {
        &self.domains
    }
}

fn peel_prefix(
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
            Node::Lam(dom, next) if lambda => (dom, next),
            Node::Pi(dom, next) if !lambda => (dom, next),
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

fn exact(core: &mut Core<'_>, actual: TermId, expected: TermId, reason: Reason) -> Res<()> {
    let mut todo = Vec::from([(actual, expected)]);
    let mut seen = BTreeSet::new();
    while let Some((a, b)) = todo.pop() {
        if a == b || !seen.insert((a, b)) {
            continue;
        }
        core.tick()?;
        match (core.node(a), core.node(b)) {
            (Node::Lam(first, second), Node::Lam(third, last))
            | (Node::Pi(first, second), Node::Pi(third, last))
            | (Node::App(first, second), Node::App(third, last)) => {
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

impl Family<'_> {
    fn mentions(&mut self, core: &mut Core<'_>, term: TermId) -> Res<bool> {
        mentions_cached(core, term, &self.pending, &mut self.mentions_cache)
    }

    fn free(&mut self, core: &mut Core<'_>, term: TermId) -> Res<()> {
        require(
            !self.mentions(core, term)?,
            Reason::NonPositiveOccurrenceInDomainOrIndex,
        )
    }

    fn split(&mut self, core: &mut Core<'_>, term: TermId) -> Res<(TermId, Vec<TermId>)> {
        let (head, args) = core.unwind(term);
        let Node::Const { name, .. } = core.node(head) else {
            return Err(Fail::Inductive(Reason::ExpectedInductiveApplication).into());
        };
        let params = if self.pending.contains(&name) {
            self.params.len()
        } else if let Some(info) = core.inductive(name) {
            info.params
        } else {
            return Err(
                Fail::Inductive(Reason::NonPositiveOccurrenceUnderUnknownTypeFormer).into(),
            );
        };
        let (params, indices) = args
            .split_at_checked(params)
            .ok_or(Fail::Inductive(Reason::MissingParameters))?;
        for &arg in indices {
            self.free(core, arg)?;
        }
        Ok((core.apps(head, params)?, indices.to_vec()))
    }

    fn cases(&mut self, core: &mut Core<'_>) -> Res<bool> {
        let roots = self.block.types.len();
        let mut at = 0;
        let mut recursive = false;
        let mut reflexive = false;
        while at < self.members.len() {
            let member = self.members.get(at).ok_or(Fail::Invalid)?;
            let (name, base) = (member.name, member.base);
            let ctors = match self.block.types.get(at) {
                Some(decl) => decl.ctors.clone(),
                None => core.inductive(name).ok_or(Fail::Invalid)?.ctors.clone(),
            };
            let mut cases = Vec::new();
            for ctor in ctors {
                let case = self.case(core, base, ctor)?;
                recursive |= !case.calls.is_empty();
                reflexive |= case.calls.iter().any(|call| !call.binders.is_empty());
                cases.push(case);
            }
            self.members.get_mut(at).ok_or(Fail::Invalid)?.cases = cases;
            at = at.saturating_add(1);
        }
        let nested = self.block.types.first().ok_or(Fail::Invalid)?.nested;
        require(
            count(self.members.len().saturating_sub(roots))? == nested,
            Reason::NestedFamilyCountMismatch,
        )?;
        for decl in &self.block.types {
            let (agrees, reason) = if decl.flags == InductiveFlags::V310 {
                (decl.reflexive == reflexive, Reason::IncorrectRecursionFlags)
            } else {
                (true, Reason::IncorrectRecursiveFlag)
            };
            require(decl.recursive == recursive && agrees, reason)?;
        }
        Ok(recursive)
    }

    fn case(&mut self, core: &mut Core<'_>, base: TermId, ctor: NameId) -> Res<Case> {
        let (head, params) = core.unwind(base);
        let Node::Const { levels, .. } = core.node(head) else {
            return Err(Fail::Invalid.into());
        };
        let levels = core.heap.terms.levels(levels).to_vec();
        let Some(Kind::Constructor(shape)) = core.constant(ctor).map(|c| c.kind) else {
            return Err(Fail::Invalid.into());
        };
        let head = core.con(ctor, &levels)?;
        let Node::Const {
            levels: levels_id, ..
        } = core.node(head)
        else {
            return Err(Fail::Invalid.into());
        };
        let applied = core.apps(head, &params)?;
        let (ctor_ty, root) = open_declared_type(core, ctor, levels_id)?;
        let (fields, target) = case_telescope_with(
            core,
            ctor_ty,
            root,
            &params,
            count(shape.fields)?,
            Some(&mut self.closed_cache),
        )?;
        let (target, result) = self.split(core, target)?;
        require(
            target == base,
            Reason::WrongConstructorResultOrNonuniformParameters,
        )?;
        let mut case = Case {
            name: ctor,
            sorts: Vec::new(),
            mentions: false,
            result,
            value: core.apps(applied, &fields)?,
            calls: Vec::new(),
            singleton: true,
            fields,
        };
        for at in 0..case.fields.len() {
            let field = *case.fields.get(at).ok_or(Fail::Invalid)?;
            let domain = core.var_type(field)?;
            self.discover(core, domain)?;
            let sort = core.sort_term(domain)?;
            case.singleton &= core.level_zero(sort)? || case.result.contains(&field);
            case.sorts.push(sort);
            if self.mentions(core, domain)? {
                case.mentions = true;
                let call = self.call(core, field, domain)?;
                case.calls.push(call);
            }
        }
        Ok(case)
    }

    fn call(&mut self, core: &mut Core<'_>, field: TermId, domain: TermId) -> Res<Call> {
        let (binders, ty) = call_telescope(core, domain, &self.pending, &mut self.mentions_cache)?;
        let (base, mut args) = self.split(core, ty)?;
        let target = match self.members.iter().position(|m| m.base == base) {
            Some(at) => at,
            None => self.nested(core, base)?,
        };
        require(
            self.members.get(target).ok_or(Fail::Invalid)?.indices.len() == args.len(),
            Reason::RecursiveIndexCountMismatch,
        )?;
        args.push(core.apps(field, &binders)?);
        Ok(Call {
            target,
            binders,
            args,
        })
    }

    fn discover(&mut self, core: &mut Core<'_>, root: TermId) -> Res<()> {
        let mut todo = Vec::from([root]);
        let mut seen = BTreeSet::new();
        while let Some(term) = todo.pop() {
            if !seen.insert(term) {
                continue;
            }
            if !self.mentions(core, term)? {
                continue;
            }
            core.tick()?;
            match core.node(term) {
                Node::App(..) => {
                    let (head, args) = core.unwind(term);
                    if let Node::Const { name, .. } = core.node(head)
                        && let Some(params) = core.inductive(name).map(|i| i.params)
                        && let Some(params) = args.get(..params)
                    {
                        let mut found = false;
                        for &param in params {
                            if self.mentions(core, param)? {
                                found = true;
                                break;
                            }
                        }
                        if found {
                            let base = core.apps(head, params)?;
                            self.nested(core, base)?;
                            continue;
                        }
                    }
                    todo.extend(args.iter().rev());
                    todo.push(head);
                }
                Node::Lam(ty, body) | Node::Pi(ty, body) => todo.extend([body, ty]),
                Node::Let(ty, value, body) => todo.extend([body, value, ty]),
                Node::Proj { value, .. } => todo.push(value),
                _ => {}
            }
        }
        Ok(())
    }

    fn nested(&mut self, core: &mut Core<'_>, base: TermId) -> Res<usize> {
        let (head, params) = core.unwind(base);
        let Node::Const { name, levels } = core.node(head) else {
            return Err(Fail::Invalid.into());
        };
        let levels = core.heap.terms.levels(levels).to_vec();
        let info = core
            .inductive(name)
            .ok_or(Fail::Inductive(Reason::NonuniformRecursiveApplication))?;
        require(
            info.params == params.len(),
            Reason::NestedFamilyParameterMismatch,
        )?;
        let mut target = None;
        for sibling in info.all.clone() {
            let info = core
                .inductive(sibling)
                .ok_or(Fail::Inductive(Reason::NestedMemberNotInductive))?;
            require(
                info.params == params.len(),
                Reason::NestedFamilyParameterMismatch,
            )?;
            let indices = count(info.indices)?;
            let head = core.con(sibling, &levels)?;
            let base = core.apps(head, &params)?;
            let at = match self.members.iter().position(|m| m.base == base) {
                Some(at) => at,
                None => self.add_nested(core, sibling, base, indices)?,
            };
            if sibling == name {
                target = Some(at);
            }
        }
        target.ok_or_else(|| Fail::Inductive(Reason::NestedMemberMissing).into())
    }

    fn add_nested(
        &mut self,
        core: &mut Core<'_>,
        name: NameId,
        base: TermId,
        indices: u32,
    ) -> Res<usize> {
        let at = self.members.len();
        let extra = at.saturating_sub(self.block.types.len()).saturating_add(1);
        let nested = self.block.types.first().ok_or(Fail::Invalid)?.nested;
        require(
            count(extra)? <= nested && at < self.block.recs.len(),
            Reason::UnexpectedNestedInductive,
        )?;
        let closed = core.bound(&self.params, base, true)?;
        require(
            core.heap.terms.level(closed) == 0,
            Reason::NestedParameterCapturesALocalField,
        )?;
        let (head, params) = core.unwind(base);
        let Node::Const {
            levels: levels_id, ..
        } = core.node(head)
        else {
            return Err(Fail::Invalid.into());
        };
        core.check(base, &Scope::empty(), false)?;
        let (decl_ty, root) = open_declared_type(core, name, levels_id)?;
        let (indices, sort) = telescope_term_with(
            core,
            decl_ty,
            root,
            &params,
            indices,
            Some(&mut self.closed_cache),
        )?;
        for &var in &indices {
            let domain = core.var_type(var)?;
            self.free(core, domain)?;
        }
        let Node::Sort(level) = core.node(sort) else {
            return Err(Fail::Invalid.into());
        };
        require(
            core.levels_equal(level, self.level)?,
            Reason::NestedUniverseMismatch,
        )?;
        self.members.push(Member {
            name,
            base,
            indices,
            cases: Vec::new(),
        });
        Ok(at)
    }

    const fn singleton(&self) -> bool {
        match self.members.as_slice() {
            [member] => match member.cases.as_slice() {
                [] => true,
                [case] => case.singleton,
                _ => false,
            },
            _ => false,
        }
    }

    fn predicative(&self, core: &mut Core<'_>) -> Res<bool> {
        for case in self.members.iter().flat_map(|m| &m.cases) {
            for &sort in &case.sorts {
                if !core.level_leq(sort, self.level)? {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    fn format(&self, core: &Core<'_>, first: &TypeDecl) -> Res<bool> {
        let v320 = first.flags != InductiveFlags::V310;
        require(v320 == core.v320, Reason::IncorrectFamilyFlagFormat)?;
        for member in self.members.iter().skip(self.block.types.len()) {
            let own = core.inductive(member.name).ok_or(Fail::Invalid)?;
            require(own.v320 == v320, Reason::NestedMemberFlagFormat)?;
        }
        Ok(v320)
    }

    fn shape(&self, core: &mut Core<'_>, recursive: bool) -> Res<Shape> {
        let first = self.block.types.first().ok_or(Fail::Invalid)?;
        let v320 = self.format(core, first)?;
        let zero = core.level_zero(self.level)?;
        let nonzero = core.levels.is_nonzero(self.level);
        let predicative = self.predicative(core)?;
        require(
            predicative || zero,
            Reason::FieldUniverseExceedsInductiveUniverse,
        )?;
        let single = self.members.len() == 1;
        let member = self.members.first().ok_or(Fail::Invalid)?;
        let empty = matches!(member.cases.as_slice(), [case] if case.fields.is_empty());
        if !v320 {
            require(
                nonzero || zero || self.singleton(),
                Reason::UniverseMaySpecializeToProp,
            )?;
            require(
                self.block
                    .types
                    .iter()
                    .all(|t| t.flags == InductiveFlags::V310),
                Reason::MixedInductiveFlagFormats,
            )?;
            return Ok(Shape {
                v320: false,
                traits: Traits(0)
                    .with(Traits::LARGE, nonzero || self.singleton())
                    .with(Traits::K, single && zero && empty)
                    .with(
                        Traits::ETA,
                        self.block.types.len() == 1
                            && member.cases.len() == 1
                            && member.indices.is_empty()
                            && !recursive
                            && predicative,
                    )
                    .with(Traits::IMPREDICATIVE, !predicative),
            });
        }
        let mut shared = None;
        for (at, decl) in self.block.types.iter().enumerate() {
            let InductiveFlags::V320 {
                is_impredicative: impredicative,
                is_k: k,
                has_projections: projections,
                has_eta: eta,
                has_large_elim: large,
            } = decl.flags
            else {
                return Err(Fail::Inductive(Reason::MixedInductiveFlagFormats).into());
            };
            let own = self.members.get(at).ok_or(Fail::Invalid)?;
            require(!impredicative || zero, Reason::IncorrectImpredicativityFlag)?;
            require(
                impredicative || predicative,
                Reason::FieldUniverseExceedsInductiveUniverse,
            )?;
            require(
                !projections || (own.cases.len() == 1 && own.indices.is_empty() && !impredicative),
                Reason::IncorrectProjectionsFlag,
            )?;
            require(
                !eta || (projections && !own.cases.iter().any(|c| c.mentions) && !recursive),
                Reason::IncorrectEtaFlag,
            )?;
            require(!k || (single && zero && empty), Reason::IncorrectKLikeFlag)?;
            require(
                !large
                    || nonzero
                    || (single && !impredicative && (own.cases.is_empty() || eta || k)),
                Reason::IncorrectLargeEliminationFlag,
            )?;
            let traits = declared(decl.flags);
            same_mutual_flags(*shared.get_or_insert(traits), traits)?;
        }
        let traits = shared.ok_or(Fail::Invalid)?;
        for member in self.members.iter().skip(self.block.types.len()) {
            let own = core.inductive(member.name).ok_or(Fail::Invalid)?.traits;
            require(!own.has(Traits::K), Reason::IncorrectNestedKLikeFlag)?;
            require(
                own.has(Traits::LARGE) || !traits.has(Traits::LARGE),
                Reason::IncorrectNestedLargeEliminationFlag,
            )?;
            require(
                !(traits.has(Traits::IMPREDICATIVE) && own.has(Traits::PROJECTIONS)),
                Reason::IncorrectNestedProjectionsFlag,
            )?;
            require(
                !own.has(Traits::IMPREDICATIVE) || traits.has(Traits::IMPREDICATIVE),
                Reason::IncorrectNestedImpredicativityFlag,
            )?;
        }
        Ok(Shape { v320: true, traits })
    }

    fn primitive(&self, core: &mut Core<'_>) -> Res<Option<Word>> {
        let one = core.levels.succ(core.levels.zero()).ok_or(Fail::Nodes)?;
        for member in self.members.iter().take(self.block.types.len()) {
            let nat = core.is(member.name, Word::Nat);
            if !nat && !core.is(member.name, Word::Bool) {
                continue;
            }
            let plain = self.members.len() == 1
                && self.params.is_empty()
                && member.indices.is_empty()
                && self
                    .block
                    .types
                    .first()
                    .is_some_and(|t| t.header.params.is_empty())
                && core.levels_equal(self.level, one)?;
            require(plain, Reason::InvalidPrimitiveFamily)?;
            let [first, second] = member.cases.as_slice() else {
                return Err(Fail::Inductive(Reason::InvalidPrimitiveConstructors).into());
            };
            let shaped = if nat {
                core.is(first.name, Word::Zero)
                    && core.is(second.name, Word::Succ)
                    && matches!(second.fields.as_slice(), [n] if core.var_type(*n)? == member.base)
            } else {
                core.is(first.name, Word::False)
                    && core.is(second.name, Word::True)
                    && second.fields.is_empty()
            };
            require(
                first.fields.is_empty() && shaped,
                Reason::InvalidPrimitiveConstructors,
            )?;
            return Ok(Some(if nat { Word::Nat } else { Word::Bool }));
        }
        let [member] = self.members.as_slice() else {
            return Ok(None);
        };
        let [case] = member.cases.as_slice() else {
            return Ok(None);
        };
        if !core.level_zero(self.level)? {
            return Ok(None);
        }
        let types: Vec<TermId> = self
            .params
            .iter()
            .chain(&member.indices)
            .chain(&case.fields)
            .map(|&var| core.var_type(var))
            .collect::<Res<_>>()?;
        let params = &self.block.types.first().ok_or(Fail::Invalid)?.header.params;
        let sort = match params.as_slice() {
            [] => core.levels.zero(),
            [u] => core.levels.param(*u).ok_or(Fail::Nodes)?,
            _ => return Ok(None),
        };
        let universe = core.make(Node::Sort(sort))?;
        let counts = (
            params.len(),
            self.params.len(),
            member.indices.len(),
            case.fields.len(),
        );
        if core.is(member.name, Word::Eq) && counts == (1, 2, 1, 0) {
            let ([alpha, a], [first, second, third]) = (self.params.as_slice(), types.as_slice())
            else {
                return Ok(None);
            };
            let valid = *first == universe
                && second == alpha
                && third == alpha
                && core.is(case.name, Word::EqRefl)
                && case.result == [*a];
            return Ok(valid.then_some(Word::Eq));
        }
        if core.is(member.name, Word::Nonempty) && counts == (1, 1, 0, 1) {
            let valid = types == [universe, *self.params.first().ok_or(Fail::Invalid)?];
            return Ok(valid.then_some(Word::Nonempty));
        }
        if core.is(member.name, Word::Iff) && counts == (0, 2, 0, 2) {
            let ([a, b], [first, second, forward, backward]) =
                (self.params.as_slice(), types.as_slice())
            else {
                return Ok(None);
            };
            let left = core.var(*a)?;
            let left = core.bound(&[left], *b, false)?;
            let right = core.var(*b)?;
            let right = core.bound(&[right], *a, false)?;
            let valid = *first == universe
                && *second == universe
                && core.equal(*forward, left)?
                && core.equal(*backward, right)?;
            return Ok(valid.then_some(Word::Iff));
        }
        Ok(None)
    }

    fn major_type(
        core: &mut Core<'_>,
        member: &Member,
        motive: Option<TermId>,
        sort: TermId,
    ) -> Res<TermId> {
        let ty = core.apps(member.base, &member.indices)?;
        let major = core.var(ty)?;
        let mut vars = member.indices.clone();
        vars.push(major);
        let body = match motive {
            Some(motive) => core.apps(motive, &vars)?,
            None => sort,
        };
        core.bound(&vars, body, false)
    }

    fn recursors(&self, core: &mut Core<'_>, shape: Shape) -> Res<()> {
        let block = self.block;
        let first = block.types.first().ok_or(Fail::Invalid)?;
        let recs = block.recs.first();
        let universes = &recs
            .ok_or(Fail::Inductive(Reason::MissingRecursors))?
            .header
            .params;
        require(
            universes.get(usize::from(shape.large())..) == Some(first.header.params.as_slice()),
            Reason::ForbiddenLargeEliminationOrWrongEliminationLevel,
        )?;
        let mut levels = Vec::new();
        for &name in universes {
            levels.push(core.levels.param(name).ok_or(Fail::Nodes)?);
        }
        let elim = if shape.large() {
            *levels.first().ok_or(Fail::Invalid)?
        } else {
            core.levels.zero()
        };
        let sort = core.make(Node::Sort(elim))?;
        let mut motives = Vec::new();
        for member in &self.members {
            let ty = Self::major_type(core, member, None, sort)?;
            motives.push(core.var(ty)?);
        }
        let mut minors = Vec::new();
        for (member, &motive) in self.members.iter().zip(&motives) {
            for case in &member.cases {
                let mut vars = case.fields.clone();
                for call in &case.calls {
                    let ty = call.apply(core, &motives, false)?;
                    vars.push(core.var(ty)?);
                }
                let body = core.apps(motive, &case.result)?;
                let body = core.app(body, case.value)?;
                let ty = core.bound(&vars, body, false)?;
                minors.push(core.var(ty)?);
            }
        }
        let mut prefix = self.params.clone();
        prefix.extend(&motives);
        prefix.extend(&minors);
        let rec_names = self.rec_names(core)?;
        let mut functions = Vec::new();
        for &name in &rec_names {
            let head = core.con(name, &levels)?;
            functions.push(core.apps(head, &prefix)?);
        }
        require(
            block.recs.len() == self.members.len(),
            Reason::MissingOrExtraRecursor,
        )?;
        let bound_prefix = BoundPrefix::build(core, &prefix)?;
        let mut verified = alloc::vec![None; bound_prefix.domains().len()];
        let mut rest = minors.as_slice();
        for ((member, &motive), name) in self.members.iter().zip(&motives).zip(rec_names) {
            let decl = block
                .recs
                .iter()
                .find(|r| r.header.name == name)
                .ok_or(Fail::Inductive(Reason::IncorrectRecursorName))?;
            require(
                core.constant(name).is_none()
                    && decl.header.params == *universes
                    && decl.all == first.all
                    && decl.params == first.params
                    && index(decl.indices) == member.indices.len()
                    && index(decl.motives) == motives.len()
                    && index(decl.minors) == minors.len()
                    && decl.k == shape.traits.has(Traits::K),
                Reason::RecursorMetadataMismatch,
            )?;
            check_params(core, &decl.header)?;
            check_scope(core, &decl.header, decl.header.ty)?;
            let tail = Self::major_type(core, member, Some(motive), sort)?;
            Self::check_recursor_sig(core, decl.header.ty, &bound_prefix, &mut verified, tail)?;
            let (own, others) = rest
                .split_at_checked(member.cases.len())
                .ok_or(Fail::Invalid)?;
            rest = others;
            let ruled = if shape.ruled() { member.cases.len() } else { 0 };
            require(decl.rules.len() == ruled, Reason::RecursorMetadataMismatch)?;
            for ((rule, case), &minor) in decl.rules.iter().zip(&member.cases).zip(own) {
                check_scope(core, &decl.header, rule.rhs)?;
                case.check_rule(core, rule, minor, &bound_prefix, &mut verified, &functions)?;
            }
        }
        Ok(())
    }

    fn check_recursor_sig(
        core: &mut Core<'_>,
        ty: TermId,
        prefix: &BoundPrefix,
        verified: &mut [Option<TermId>],
        tail: TermId,
    ) -> Res<()> {
        let expected_tail = prefix.bind(core, &[], tail, false)?;
        let raw_tail = peel_prefix(
            core,
            ty,
            prefix.domains(),
            verified,
            false,
            Reason::RecursorSignatureMismatch,
        )?;
        let own_tail = core.imported(raw_tail)?;
        exact(
            core,
            own_tail,
            expected_tail,
            Reason::RecursorSignatureMismatch,
        )
    }

    fn rec_names(&self, core: &Core<'_>) -> Res<Vec<NameId>> {
        let names = core.names;
        let first = self.block.types.first().ok_or(Fail::Invalid)?.header.name;
        let first = names.get(first).ok_or(Fail::Invalid)?;
        let mut found = Vec::new();
        for (at, member) in self.members.iter().enumerate() {
            let text = if at < self.block.types.len() {
                let base = names.get(member.name).ok_or(Fail::Invalid)?;
                if base.is_empty() {
                    String::from("rec")
                } else {
                    format!("{base}.rec")
                }
            } else {
                let extra = at.saturating_sub(self.block.types.len()).saturating_add(1);
                if first.is_empty() {
                    format!("rec_{extra}")
                } else {
                    format!("{first}.rec_{extra}")
                }
            };
            found.push(names.lookup(&text).unwrap_or(NameId(u32::MAX)));
        }
        Ok(found)
    }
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
