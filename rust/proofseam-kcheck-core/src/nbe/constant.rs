use alloc::sync::Arc;
use alloc::vec::Vec;

use super::fail::{Fail, Res};
use super::table::{index, pair};
use super::term::{Node, TermId};
use super::value::{Cell, Heap, Scope, Val};
use crate::env::QuotKind;
use crate::level::{LevelId, NameId};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Proof {
    Never,
    Always,
    Maybe,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Kind {
    Pending,
    Axiom,
    Definition {
        value: TermId,
        rank: u64,
        native: Option<Native>,
        method: usize,
    },
    Theorem {
        value: TermId,
    },
    Opaque,
    Quot(QuotKind),
    Inductive(u32),
    Constructor(Ctor),
    Recursor(u32),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Native {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Beq,
    Ble,
    Pow,
    ShiftLeft,
    ShiftRight,
    Gcd,
    Land,
    Lor,
    Xor,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Ctor {
    pub(super) induct: NameId,
    pub(super) cidx: u32,
    pub(super) params: usize,
    pub(super) fields: usize,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) struct Traits(pub(super) u8);

impl Traits {
    pub(super) const ETA: Self = Self(1);
    pub(super) const K: Self = Self(2);
    pub(super) const LARGE: Self = Self(4);
    pub(super) const IMPREDICATIVE: Self = Self(8);
    pub(super) const PROJECTIONS: Self = Self(16);
    pub(super) const GUARDED: Self = Self(32);

    pub(super) const fn has(self, one: Self) -> bool {
        self.0 & one.0 != 0
    }

    pub(super) const fn with(self, one: Self, on: bool) -> Self {
        if on { Self(self.0 | one.0) } else { self }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct ProjField {
    pub(super) domain: TermId,
    pub(super) flags: u8,
}

impl ProjField {
    pub(super) const DEPENDS: u8 = 1;
    pub(super) const CLOSED: u8 = 2;
    pub(super) const PARAM: u8 = 4;

    pub(super) const fn has(self, flag: u8) -> bool {
        self.flags & flag != 0
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ProjIndex {
    pub(super) body: TermId,
    pub(super) first_dependent: u32,
    pub(super) fields: Arc<[ProjField]>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Inductive {
    pub(super) params: usize,
    pub(super) indices: usize,
    pub(super) ctors: Vec<NameId>,
    pub(super) all: Vec<NameId>,
    pub(super) traits: Traits,
    pub(super) v320: bool,
    pub(super) proof: Proof,
    pub(super) proj: Option<ProjIndex>,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Rule {
    pub(super) ctor: NameId,
    pub(super) fields: usize,
    pub(super) minor: usize,
    pub(super) calls: (usize, usize),
}

#[derive(Clone, Debug)]
pub(super) struct Recursor {
    pub(super) prefix: usize,
    pub(super) major: usize,
    pub(super) params: usize,
    pub(super) rules: Vec<Rule>,
    pub(super) k: bool,
    pub(super) induct: NameId,
    pub(super) eta: bool,
    pub(super) proof: Proof,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct Constant {
    pub(super) params: u32,
    pub(super) arity: usize,
    pub(super) ty: TermId,
    pub(super) kind: Kind,
    pub(super) proof: Proof,
    pub(super) skip: u64,
}

const PROJ_CACHE_SLOTS: usize = 32;
const PROJ_CACHE_VALS: usize = 1 << 16;
const SHARED_APP_SIZE: u32 = 8;

#[derive(Clone, Debug)]
pub(super) struct ProjEntry {
    key: u64,
    body: TermId,
    root: u32,
    next: u32,
    strict_ok: u32,
    strict_fail_dep: Option<u32>,
    domains: Vec<Val>,
    vars: Vec<Val>,
}

impl ProjEntry {
    const fn vals_len(&self) -> usize {
        self.domains.len().saturating_add(self.vars.len())
    }
}

#[derive(Clone, Debug, Default)]
pub(super) struct ProjCache {
    entries: Vec<ProjEntry>,
    total_vals: usize,
}

impl ProjCache {
    pub(super) const fn new() -> Self {
        Self {
            entries: Vec::new(),
            total_vals: 0,
        }
    }

    pub(super) fn take(&mut self, key: u64) -> Option<ProjEntry> {
        let pos = self.entries.iter().position(|entry| entry.key == key)?;
        let entry = self.entries.remove(pos);
        self.total_vals = self.total_vals.saturating_sub(entry.vals_len());
        Some(entry)
    }

    pub(super) fn put(&mut self, entry: ProjEntry) {
        let cost = entry.vals_len();
        if cost > PROJ_CACHE_VALS {
            return;
        }
        if let Some(pos) = self.entries.iter().position(|old| old.key == entry.key) {
            let keep = self.entries.get(pos).is_none_or(|old| {
                (entry.next, entry.strict_ok, entry.strict_fail_dep.is_some())
                    >= (old.next, old.strict_ok, old.strict_fail_dep.is_some())
            });
            if !keep {
                return;
            }
            let old = self.entries.remove(pos);
            self.total_vals = self.total_vals.saturating_sub(old.vals_len());
        }
        while self.entries.len() >= PROJ_CACHE_SLOTS
            || self.total_vals.saturating_add(cost) > PROJ_CACHE_VALS
        {
            if self.entries.is_empty() {
                return;
            }
            let old = self.entries.remove(0);
            self.total_vals = self.total_vals.saturating_sub(old.vals_len());
        }
        self.total_vals = self.total_vals.saturating_add(cost);
        self.entries.push(entry);
    }

    pub(super) fn clear(&mut self) {
        self.entries.clear();
        self.total_vals = 0;
    }

    #[cfg(test)]
    pub(super) const fn held(&self) -> usize {
        self.entries.len()
    }

    pub(super) const fn size(&self) -> usize {
        self.total_vals
            .saturating_mul(core::mem::size_of::<Val>())
            .saturating_add(
                self.entries
                    .len()
                    .saturating_mul(core::mem::size_of::<ProjEntry>()),
            )
    }
}

pub(super) struct ProjIndMeta {
    pub(super) params: usize,
    pub(super) guarded: bool,
    pub(super) valid: bool,
    pub(super) ctor: NameId,
    pub(super) fields: usize,
    pub(super) proj: Option<ProjIndex>,
}

pub(super) enum TickOp {
    Tick,
    Enter,
    Leave,
    Stride(usize),
    Put(ProjEntry),
}

pub(super) enum ValOp<'a> {
    Eval(TermId, &'a Scope),
    Finish(Val, bool, usize),
    MakeConst(NameId, u32, u32),
    MakeSort(LevelId, u32),
    Domain(Val),
    Codomain(Val, Val),
    Whnf(Val),
    CtorPi(NameId, u32, Val),
    IsProp(Val),
    AsPi(Val),
    RootFor(NameId, u32),
}

struct ProjQuery<'a> {
    name: NameId,
    idx: u32,
    subject: Val,
    strict: bool,
    fail: Fail,
    fields: &'a [ProjField],
}

pub(super) enum ProjSlot {
    Disabled,
    Miss,
    Hit(ProjEntry),
}

pub(super) trait ProjHost<'a> {
    fn heap_and_args(&mut self) -> (&mut Heap<'a>, &mut Vec<Val>);
    fn heap_ref(&self) -> &Heap<'a>;
    fn tick_op(&mut self, op: TickOp) -> Res<()>;
    fn val_op(&mut self, op: ValOp<'_>) -> Res<Val>;
    fn uses_bound_val(&self, at: Val) -> bool;
    fn ind_meta(&self, found: NameId, name: NameId) -> Option<ProjIndMeta>;
    fn cache_take(&mut self, key: u64) -> ProjSlot;
}

pub(super) fn make_ind_meta(
    info: &Inductive,
    found: NameId,
    name: NameId,
    ctor: NameId,
    fields: usize,
) -> ProjIndMeta {
    ProjIndMeta {
        params: info.params,
        guarded: info.traits.has(Traits::GUARDED),
        valid: found == name && info.traits.has(Traits::PROJECTIONS),
        ctor,
        fields,
        proj: info.proj.clone(),
    }
}

fn check_prop<'a, H: ProjHost<'a>>(host: &mut H, domain: Val) -> Res<bool> {
    Ok(host.val_op(ValOp::IsProp(domain))? != Val::NONE)
}

fn as_pi_val<'a, H: ProjHost<'a>>(host: &mut H, at: Val) -> Res<Option<Val>> {
    Ok(host.val_op(ValOp::AsPi(at))?.some())
}

fn eval_closed<'a, H: ProjHost<'a>>(host: &mut H, term: TermId, root: u32) -> Res<Val> {
    let scope = host.heap_ref().scope(root)?;
    host.val_op(ValOp::Eval(term, &scope))
}

fn eval_in_vars<'a, H: ProjHost<'a>>(
    host: &mut H,
    term: TermId,
    root: u32,
    vars: &[Val],
) -> Res<Val> {
    let (node, closed, shared_app) = {
        let terms = &host.heap_ref().terms;
        let info = terms.get(term);
        let shared = matches!(info.node, Node::App(..))
            && info.size() > SHARED_APP_SIZE
            && !info.closed()
            && terms.shared(term, info);
        (info.node, info.closed(), shared)
    };
    if let Node::BVar(idx) = node {
        let at = vars
            .len()
            .checked_sub(1)
            .and_then(|last| last.checked_sub(index(idx)))
            .ok_or(Fail::Loose)?;
        return vars
            .get(at)
            .copied()
            .and_then(Val::some)
            .ok_or_else(|| Fail::Loose.into());
    }
    if closed {
        return eval_closed(host, term, root);
    }
    match node {
        Node::App(f, x) if !shared_app => {
            host.tick_op(TickOp::Tick)?;
            eval_app_vars(host, f, x, root, vars)
        }
        Node::Const { name, levels } => {
            host.tick_op(TickOp::Tick)?;
            host.val_op(ValOp::MakeConst(name, levels, root))
        }
        Node::Sort(level) => {
            host.tick_op(TickOp::Tick)?;
            host.val_op(ValOp::MakeSort(level, root))
        }
        Node::Nat(id) => {
            host.tick_op(TickOp::Tick)?;
            host.heap_and_args().0.make(Cell::Nat(id))
        }
        Node::Str(id) => {
            host.tick_op(TickOp::Tick)?;
            host.heap_and_args().0.make(Cell::Str(id))
        }
        Node::Bytes(id) => {
            host.tick_op(TickOp::Tick)?;
            host.heap_and_args().0.make(Cell::Bytes(id))
        }
        _ => {
            let saved = host.heap_ref().vars_len();
            let res = (|| {
                let mut frame = host.heap_ref().root_frame(root)?;
                for &v in vars {
                    host.heap_and_args().0.grow(&mut frame, v)?;
                }
                let scope = *frame.scope();
                host.val_op(ValOp::Eval(term, &scope))
            })();
            host.heap_and_args().0.truncate_vars(saved);
            res
        }
    }
}

fn eval_app_vars<'a, H: ProjHost<'a>>(
    host: &mut H,
    f: TermId,
    x: TermId,
    root: u32,
    vars: &[Val],
) -> Res<Val> {
    host.tick_op(TickOp::Enter)?;
    let (mut head, mut last, mut base) = (f, x, None);
    let res = (|| {
        loop {
            let arg = eval_in_vars(host, last, root, vars)?;
            let before = {
                let (_, args) = host.heap_and_args();
                let before = args.len();
                args.push(arg);
                before
            };
            let start = *base.get_or_insert(before);
            host.tick_op(TickOp::Stride(before.saturating_add(1).wrapping_sub(start)))?;
            let (next_node, closed) = {
                let info = host.heap_ref().terms.get(head);
                (info.node, info.closed())
            };
            match next_node {
                Node::App(nf, nx) if !closed => (head, last) = (nf, nx),
                _ => break,
            }
        }
        let start = base.ok_or(Fail::Invalid)?;
        let redex = matches!(host.heap_ref().terms.node(head), Node::BVar(_));
        let value = eval_in_vars(host, head, root, vars)?;
        host.val_op(ValOp::Finish(value, redex, start))
    })();
    if let Some(start) = base {
        host.heap_and_args().1.truncate(start);
    }
    let _ = host.tick_op(TickOp::Leave);
    res
}

fn make_proj<'a, H: ProjHost<'a>>(host: &mut H, name: NameId, idx: u32, value: Val) -> Res<Val> {
    host.heap_and_args().0.make(Cell::Proj { name, idx, value })
}

fn walk_from<'a, H: ProjHost<'a>>(
    host: &mut H,
    query: &ProjQuery<'_>,
    mut at: Val,
    mut field: u32,
) -> Res<Val> {
    let ProjQuery {
        name,
        idx,
        subject,
        strict,
        fail,
        ..
    } = *query;
    while field <= idx {
        at = as_pi_val(host, at)?.ok_or(fail)?;
        let Cell::Pi { term, .. } = host.heap_ref().cell(at) else {
            let dep = host.uses_bound_val(at);
            if strict && (field == idx || dep) {
                let dom = host.val_op(ValOp::Domain(at))?;
                if !check_prop(host, dom)? {
                    return Err(fail.into());
                }
            }
            if field == idx {
                return host.val_op(ValOp::Domain(at));
            }
            let val = if dep {
                make_proj(host, name, field, subject)?
            } else {
                Val::NONE
            };
            at = host.val_op(ValOp::Codomain(at, val))?;
            field = field.wrapping_add(1);
            continue;
        };
        let vars = host.heap_ref().vars_len();
        let res = (|| {
            let (mut frame, mut body) = (host.heap_ref().frame(at)?, term);
            while let Node::Pi(dom, inner) = host.heap_ref().terms.node(body) {
                let dep = host.heap_ref().terms.get(inner).uses_bound();
                let scope = *frame.scope();
                if strict && (field == idx || dep) {
                    let d = host.val_op(ValOp::Eval(dom, &scope))?;
                    if !check_prop(host, d)? {
                        return Err(fail.into());
                    }
                }
                if field == idx {
                    return host.val_op(ValOp::Eval(dom, &scope)).map(Ok);
                }
                let val = if dep {
                    make_proj(host, name, field, subject)?
                } else {
                    Val::NONE
                };
                host.heap_and_args().0.grow(&mut frame, val)?;
                field = field.wrapping_add(1);
                body = inner;
                if matches!(host.heap_ref().terms.node(body), Node::Pi(..)) {
                    host.tick_op(TickOp::Tick)?;
                }
            }
            let scope = *frame.scope();
            host.val_op(ValOp::Eval(body, &scope)).map(Err)
        })();
        host.heap_and_args().0.truncate_vars(vars);
        match res? {
            Ok(domain) => return Ok(domain),
            Err(next) => at = next,
        }
    }
    Err(fail.into())
}

fn step_hit<'a, H: ProjHost<'a>>(
    host: &mut H,
    query: &ProjQuery<'_>,
    entry: &mut ProjEntry,
) -> Res<Val> {
    let ProjQuery {
        idx,
        strict,
        fail,
        fields,
        ..
    } = *query;
    let idx_usize = index(idx);
    let cached = entry.domains.get(idx_usize).copied().unwrap_or(Val::NONE);
    let domain = if cached == Val::NONE {
        let meta = fields.get(idx_usize).copied().ok_or(fail)?;
        let params_len = entry
            .vars
            .len()
            .checked_sub(index(entry.next))
            .ok_or(Fail::Invalid)?;
        let prefix_end = params_len.checked_add(idx_usize).ok_or(Fail::Invalid)?;
        let vars_prefix = entry.vars.get(..prefix_end).ok_or(Fail::Invalid)?;
        let computed = eval_in_vars(host, meta.domain, entry.root, vars_prefix)?;
        if let Some(slot) = entry.domains.get_mut(idx_usize) {
            *slot = computed;
        }
        computed
    } else {
        host.tick_op(TickOp::Tick)?;
        cached
    };
    if strict {
        while entry.strict_ok < idx {
            let check_at = entry.strict_ok;
            let check_idx = index(check_at);
            let dep = fields
                .get(check_idx)
                .is_some_and(|meta| meta.has(ProjField::DEPENDS));
            if dep
                && let Some(prev) = entry.domains.get(check_idx).copied()
                && prev != Val::NONE
                && !check_prop(host, prev)?
            {
                if entry.strict_fail_dep.is_none_or(|f| check_at < f) {
                    entry.strict_fail_dep = Some(check_at);
                }
                return Err(fail.into());
            }
            entry.strict_ok = check_at.wrapping_add(1);
        }
        let dep = fields
            .get(idx_usize)
            .is_some_and(|meta| meta.has(ProjField::DEPENDS));
        let verified = idx < entry.strict_ok && dep && cached != Val::NONE;
        if !verified && !check_prop(host, domain)? {
            if dep && entry.strict_fail_dep.is_none_or(|f| idx < f) {
                entry.strict_fail_dep = Some(idx);
            }
            return Err(fail.into());
        }
    }
    Ok(domain)
}

fn step_cached<'a, H: ProjHost<'a>>(
    host: &mut H,
    query: &ProjQuery<'_>,
    entry: &mut ProjEntry,
) -> Res<Val> {
    let ProjQuery {
        name,
        idx,
        subject,
        strict,
        fail,
        ..
    } = *query;
    if strict && entry.strict_fail_dep.is_some_and(|f| f < idx) {
        return Err(fail.into());
    }
    if idx < entry.next {
        return step_hit(host, query, entry);
    }
    while entry.next <= idx {
        let field = entry.next;
        let Node::Pi(dom, inner) = host.heap_ref().terms.node(entry.body) else {
            let at = eval_in_vars(host, entry.body, entry.root, &entry.vars)?;
            return walk_from(host, query, at, field);
        };
        if entry.vals_len() >= PROJ_CACHE_VALS {
            let at = eval_in_vars(host, entry.body, entry.root, &entry.vars)?;
            return walk_from(host, query, at, field);
        }
        let dependent = host.heap_ref().terms.get(inner).uses_bound();
        let need_domain = field == idx || (strict && dependent);
        let (domain, dom_ticked) = if need_domain {
            let evaluated = eval_in_vars(host, dom, entry.root, &entry.vars)?;
            let is_app = matches!(host.heap_ref().terms.node(dom), Node::App(..));
            (evaluated, is_app)
        } else {
            (Val::NONE, false)
        };
        if strict && (field == idx || dependent) && !check_prop(host, domain)? {
            if dependent && entry.strict_fail_dep.is_none_or(|f| field < f) {
                entry.strict_fail_dep = Some(field);
            }
            return Err(fail.into());
        }
        if field == idx {
            let maybe_val = if dependent {
                make_proj(host, name, field, subject)
            } else {
                Ok(Val::NONE)
            };
            if let Ok(value) = maybe_val {
                entry.domains.push(domain);
                entry.vars.push(value);
                entry.body = inner;
                entry.next = field.wrapping_add(1);
                if strict && entry.strict_ok == field {
                    entry.strict_ok = entry.next;
                }
            }
            return Ok(domain);
        }
        let value = if dependent {
            make_proj(host, name, field, subject)?
        } else {
            Val::NONE
        };
        entry.domains.push(domain);
        entry.vars.push(value);
        entry.body = inner;
        entry.next = field.wrapping_add(1);
        if strict && entry.strict_ok == field {
            entry.strict_ok = entry.next;
        }
        if !dom_ticked && matches!(host.heap_ref().terms.node(entry.body), Node::Pi(..)) {
            host.tick_op(TickOp::Tick)?;
        }
    }
    Err(fail.into())
}

pub(super) fn projected_type_entry<'a, H: ProjHost<'a>>(
    host: &mut H,
    name: NameId,
    idx: u32,
    subject: Val,
    ty: Val,
) -> Res<Val> {
    let fail = Fail::Projection(name, idx);
    let ty = host.val_op(ValOp::Whnf(ty))?;
    let Cell::Const {
        name: found,
        levels,
    } = host.heap_ref().cell(host.heap_ref().head(ty))
    else {
        return Err(fail.into());
    };
    let meta = host.ind_meta(found, name).ok_or(fail)?;
    if !meta.valid || host.heap_ref().args(ty).len() != meta.params || index(idx) >= meta.fields {
        return Err(fail.into());
    }
    let strict = meta.guarded && check_prop(host, ty)?;
    let (ctor, Some(proj)) = (meta.ctor, meta.proj) else {
        let at = host.val_op(ValOp::CtorPi(meta.ctor, levels, ty))?;
        let query = ProjQuery {
            name,
            idx,
            subject,
            strict,
            fail,
            fields: &[],
        };
        return walk_from(host, &query, at, 0);
    };
    let root = host.val_op(ValOp::RootFor(ctor, levels))?.0;
    if let Some(fmeta) = proj.fields.get(index(idx)).copied()
        && (!strict || idx <= proj.first_dependent)
    {
        let fast = if fmeta.has(ProjField::CLOSED) {
            Some(eval_closed(host, fmeta.domain, root)?)
        } else if fmeta.has(ProjField::PARAM)
            && let Node::BVar(bvar) = host.heap_ref().terms.node(fmeta.domain)
        {
            host.tick_op(TickOp::Tick)?;
            let rev = index(bvar.wrapping_sub(idx));
            Some(host.heap_ref().args(ty).get(rev).copied().ok_or(fail)?)
        } else {
            None
        };
        if let Some(domain) = fast {
            if strict && !check_prop(host, domain)? {
                return Err(fail.into());
            }
            return Ok(domain);
        }
    }
    let key = pair(
        ty.0,
        if proj.first_dependent == u32::MAX {
            Val::NONE
        } else {
            subject
        }
        .0,
    );
    let mut entry = match host.cache_take(key) {
        ProjSlot::Disabled => {
            let at = host.val_op(ValOp::CtorPi(ctor, levels, ty))?;
            let query = ProjQuery {
                name,
                idx,
                subject,
                strict,
                fail,
                fields: &[],
            };
            return walk_from(host, &query, at, 0);
        }
        ProjSlot::Hit(entry) => entry,
        ProjSlot::Miss => {
            let mut vars = host.heap_ref().args(ty).to_vec();
            vars.reverse();
            ProjEntry {
                key,
                body: proj.body,
                root,
                next: 0,
                strict_ok: 0,
                strict_fail_dep: None,
                domains: Vec::new(),
                vars,
            }
        }
    };
    let query = ProjQuery {
        name,
        idx,
        subject,
        strict,
        fail,
        fields: &proj.fields,
    };
    let result = step_cached(host, &query, &mut entry);
    if entry.next > 0 || entry.strict_fail_dep.is_some() {
        let _ = host.tick_op(TickOp::Put(entry));
    }
    result
}
