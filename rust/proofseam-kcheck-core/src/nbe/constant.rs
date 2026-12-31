mod fit;
mod proj_cache;

use alloc::sync::Arc;
use alloc::vec::Vec;

pub(super) use self::fit::{Fit, Place, fits_ready};
pub(super) use self::proj_cache::{PROJ_CACHE_VALS, ProjAnchor, ProjCache, ProjEntry};
use super::fail::{Fail, Res};
use super::table::{hash1, index, pair};
use super::term::{FORGOTTEN, Node, Term, TermId, Terms};
use super::value::{Cell, DEEP, Heap, Scope, Val};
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

impl ProjIndex {
    fn map(&mut self, f: &mut impl FnMut(TermId) -> TermId) {
        let Self {
            body,
            first_dependent: _,
            fields,
        } = self;
        *body = f(*body);
        let fresh = fields.iter().map(|&ProjField { domain, flags }| ProjField {
            domain: f(domain),
            flags,
        });
        *fields = fresh.collect();
    }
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

impl Inductive {
    pub(super) fn map(&mut self, f: &mut impl FnMut(TermId) -> TermId) {
        let Self {
            params: _,
            indices: _,
            ctors: _,
            all: _,
            traits: _,
            v320: _,
            proof: _,
            proj,
        } = self;
        if let Some(proj) = proj {
            proj.map(f);
        }
    }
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

impl Constant {
    pub(super) fn map(&mut self, unfolds: bool, f: &mut impl FnMut(TermId) -> TermId) {
        let Self {
            params: _,
            arity: _,
            ty,
            kind,
            proof: _,
            skip: _,
        } = self;
        *ty = f(*ty);
        match kind {
            Kind::Definition {
                value,
                rank: _,
                native: _,
                method: _,
            } => *value = f(*value),
            Kind::Theorem { value } => *value = if unfolds { f(*value) } else { FORGOTTEN },
            Kind::Pending
            | Kind::Axiom
            | Kind::Opaque
            | Kind::Quot(_)
            | Kind::Inductive(_)
            | Kind::Constructor(_)
            | Kind::Recursor(_) => {}
        }
    }
}

pub(super) const FIT_SIZE: u32 = 9;
pub(super) const TEL_MAX_PARAMS: usize = 4096;
const TEL_CACHE_SLOTS: usize = 1024;
const TEL_CACHE_PARAMS: usize = 1 << 16;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct TelParam {
    pub(super) pi: TermId,
    pub(super) domain: TermId,
    pub(super) bvar: u32,
    pub(super) flags: u8,
}

impl TelParam {
    pub(super) const DEPENDS: u8 = 1;
    pub(super) const CLOSED: u8 = 2;
    pub(super) const ZERO_PARAMS: u8 = 4;
    pub(super) const BVAR: u8 = 8;
    pub(super) const SMALL_FIT: u8 = 16;
    pub(super) const PI_ZERO_PARAMS: u8 = 32;
    pub(super) const TINY: u8 = 64;

    pub(super) const fn has(self, flag: u8) -> bool {
        self.flags & flag != 0
    }
}

pub(super) const TEL_BODY_ZERO_PARAMS: u8 = 1;
pub(super) const TEL_BODY_BVAR: u8 = 2;

const EMPTY_TEL_NAME: NameId = NameId(u32::MAX);

pub(super) struct TelCheckCtx<'a> {
    pub(super) head: TermId,
    pub(super) name: NameId,
    pub(super) levels: u32,
    pub(super) scope: &'a Scope,
    pub(super) want: bool,
    pub(super) base: usize,
    pub(super) args: usize,
}

pub(super) struct TelCheckOut {
    pub(super) ty: Val,
    pub(super) value: Val,
    pub(super) done: bool,
}

pub(super) trait TelHost<'a> {
    fn tel_parts(
        &mut self,
    ) -> (
        &mut Heap<'a>,
        &mut Vec<Val>,
        &mut Vec<TermId>,
        &mut TelCache,
    );
    fn tel_heap(&self) -> &Heap<'a>;
    fn tel_cache(&self) -> &TelCache;
    fn tel_lookup(&self, name: NameId) -> Option<(TermId, usize)>;
    fn tel_enabled(&self, bit: u32) -> bool;
    fn tel_fixed_get(&self, term: TermId) -> Val;
    fn tel_fixed_set(&mut self, term: TermId, val: Val);
    fn tel_rooted_get(&self, term: TermId, root: u32) -> Val;
    fn tel_type_get(&self, val: Val) -> Val;
    fn tel_ready(&self, node: Node, term: TermId, scope: &Scope) -> Option<(Val, Val)>;
    fn tel_peel_steps(&mut self, cur: Val) -> Res<(Val, Val, usize)>;
    fn tel_eval(&mut self, term: TermId, scope: &Scope) -> Res<Val>;
    fn tel_list_at(&mut self, list: u32, root: u32) -> Res<u32>;
    fn tel_const_root(&mut self, name: NameId, list: u32) -> Res<u32>;
    fn tel_check(&mut self, term: TermId, scope: &Scope, want: bool) -> Res<(Val, Val)>;
    fn tel_check_goal(&mut self, term: TermId, scope: &Scope, goal: Val, want: bool) -> Res<Val>;
    fn tel_conv(&mut self, a: Val, b: Val) -> Res<bool>;
    fn tel_wrap(&mut self, head: Val, base: usize) -> Res<Val>;
    fn tel_apply_type(&mut self, ty: Val, base: usize) -> Res<Val>;
    fn tel_as_pi(&mut self, ty: Val) -> Res<Option<Val>>;
    fn tel_domain(&mut self, ty: Val) -> Res<Val>;
    fn tel_codomain(&mut self, ty: Val, arg: Val) -> Res<Val>;
    fn tel_walk(&mut self, count: usize) -> Res<()>;
    fn tel_infer(&mut self, at: Val) -> Res<Val>;
}

#[inline]
pub(super) fn resolve_const_tel<'a, H: TelHost<'a>>(
    host: &mut H,
    name: NameId,
    need: usize,
) -> Option<(TelSpan, usize)> {
    if let Some(span) = host.tel_cache().get_by_name(name)
        && (index(span.len) >= need || span.done || index(span.len) >= TEL_MAX_PARAMS)
    {
        return (span.done || need <= index(span.len)).then_some((span, index(span.arity)));
    }
    build_const_tel(host, name, need)
}

#[inline(never)]
fn build_const_tel<'a, H: TelHost<'a>>(
    host: &mut H,
    name: NameId,
    need: usize,
) -> Option<(TelSpan, usize)> {
    let (ty, arity) = host.tel_lookup(name)?;
    if !ty.is_base() || !matches!(host.tel_heap().terms.node(ty), Node::Pi(..)) {
        return None;
    }
    let Ok(arity_u32) = u32::try_from(arity) else {
        return None;
    };
    let (heap, _, _, cache) = host.tel_parts();
    let span = cache.ensure_with_arity(&heap.terms, name, ty, need, arity_u32)?;
    (span.done || need <= index(span.len)).then_some((span, arity))
}

#[inline]
pub(super) fn eval_tel_result<'a, H: TelHost<'a>>(
    host: &mut H,
    span: TelSpan,
    consumed: usize,
    scope: &Scope,
) -> Res<Val> {
    if consumed == index(span.len) && span.done {
        if span.body_flags & TEL_BODY_BVAR != 0 {
            let found = host.tel_heap().peek(scope, span.body_bvar);
            if found != Val::NONE {
                return Ok(found);
            }
        } else if span.body_flags & TEL_BODY_ZERO_PARAMS != 0 {
            let known = host.tel_fixed_get(span.body);
            if known != Val::NONE {
                return Ok(known);
            }
        }
        return host.tel_eval(span.body, scope);
    }
    if let Some(param) = host.tel_cache().param(span, consumed) {
        if param.has(TelParam::PI_ZERO_PARAMS) {
            let known = host.tel_fixed_get(param.pi);
            if known != Val::NONE {
                return Ok(known);
            }
        }
        return host.tel_eval(param.pi, scope);
    }
    host.tel_eval(span.body, scope)
}

pub(super) fn eval_tel_domain<'a, H: TelHost<'a>>(
    host: &mut H,
    param: TelParam,
    scope: &Scope,
) -> Res<Val> {
    if param.has(TelParam::BVAR) {
        let known = host.tel_heap().peek(scope, param.bvar);
        if known != Val::NONE {
            return Ok(known);
        }
    } else if param.has(TelParam::ZERO_PARAMS) {
        let known = host.tel_fixed_get(param.domain);
        if known != Val::NONE {
            return Ok(known);
        }
    }
    host.tel_eval(param.domain, scope)
}

#[inline(never)]
pub(super) fn reconcile_val_entry<'a, H: TelHost<'a>>(
    host: &mut H,
    actual: Val,
    wanted: Val,
) -> Res<()> {
    if host.tel_conv(actual, wanted)? {
        return Ok(());
    }
    Err(Fail::Mismatch(actual.0).into())
}

#[inline]
pub(super) fn expect_val_entry<'a, H: TelHost<'a>>(
    host: &mut H,
    actual: Val,
    wanted: TermId,
    scope: &Scope,
    fit_size: u32,
) -> Res<()> {
    let info = host.tel_heap().terms.get(wanted);
    if let Node::BVar(idx) = info.node {
        if host.tel_heap().peek(scope, idx) == actual {
            return Ok(());
        }
    } else if info.closed() {
        let expected = host.tel_eval(wanted, scope)?;
        if expected == actual {
            return Ok(());
        }
        return reconcile_val_entry(host, actual, expected);
    } else if fits_val_entry(host, wanted, scope, actual, fit_size)? {
        return Ok(());
    }
    let expected = host.tel_eval(wanted, scope)?;
    if expected == actual {
        return Ok(());
    }
    reconcile_val_entry(host, actual, expected)
}

#[inline]
pub(super) fn expect_tel<'a, H: TelHost<'a>>(
    host: &mut H,
    actual: Val,
    param: TelParam,
    scope: &Scope,
    root: u32,
) -> Res<()> {
    if param.has(TelParam::BVAR) {
        let expected = host.tel_heap().peek(scope, param.bvar);
        if expected == actual {
            return Ok(());
        }
        if expected != Val::NONE {
            return reconcile_val_entry(host, actual, expected);
        }
        let wanted = host.tel_eval(param.domain, scope)?;
        return reconcile_val_entry(host, actual, wanted);
    }
    if param.has(TelParam::CLOSED) {
        let known = if root == 0 || param.has(TelParam::ZERO_PARAMS) {
            host.tel_fixed_get(param.domain)
        } else {
            host.tel_rooted_get(param.domain, root)
        };
        let expected = if known == Val::NONE {
            host.tel_eval(param.domain, scope)?
        } else {
            known
        };
        if expected == actual {
            return Ok(());
        }
        return reconcile_val_entry(host, actual, expected);
    }
    let fits = if param.has(TelParam::TINY) {
        fits_small(host, param.domain, scope, actual)?
    } else {
        param.has(TelParam::SMALL_FIT)
            && fits_mixed_guarded(host, param.domain, scope, actual, FIT_SIZE)?
    };
    if fits {
        return Ok(());
    }
    let expected = host.tel_eval(param.domain, scope)?;
    if expected == actual {
        return Ok(());
    }
    reconcile_val_entry(host, actual, expected)
}

#[inline]
fn tel_leaf<'a, H: TelHost<'a>>(host: &H, term: TermId, scope: &Scope) -> Val {
    let info = host.tel_heap().terms.get(term);
    if let Node::BVar(idx) = info.node {
        return host.tel_heap().peek(scope, idx);
    }
    if info.closed() && (scope.root() == 0 || info.params() == 0) {
        return host.tel_fixed_get(term);
    }
    Val::NONE
}

fn is_prefix_entry<'a, H: TelHost<'a>>(
    host: &mut H,
    known: Val,
    actual: Val,
    past: usize,
) -> Res<bool> {
    if past == 0 {
        return Ok(known == actual);
    }
    let heap = host.tel_heap();
    let rest = heap.app_arity(actual).saturating_sub(past);
    if heap.head(known) != heap.head(actual) || heap.app_arity(known) != rest {
        return Ok(false);
    }
    host.tel_walk(rest)?;
    let heap = host.tel_heap();
    Ok(heap.app_suffix_eq(actual, past, known))
}

const FIT_STACK: usize = 9;
const _: () = assert!(FIT_SIZE == 9);

#[cfg(test)]
pub(super) mod proj_probe {
    extern crate std;

    use core::cell::Cell;

    std::thread_local! {
        static COUNT: Cell<usize> = const { Cell::new(0) };
    }

    struct Guard(usize);

    impl Drop for Guard {
        fn drop(&mut self) {
            COUNT.with(|cell| cell.set(self.0));
        }
    }

    pub(super) fn record() {
        COUNT.with(|cell| cell.set(cell.get().saturating_add(1)));
    }

    pub(in crate::nbe) fn with<T>(f: impl FnOnce() -> T) -> (T, usize) {
        let prev = COUNT.with(|cell| cell.replace(0));
        let _guard = Guard(prev);
        let out = f();
        let visits = COUNT.with(Cell::get);
        (out, visits)
    }
}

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

pub(super) const FIT_PRECHECK_VISITS: u32 = FIT_SIZE * 2;

fn peel_proj_limited(terms: &Terms<'_>, mut term: TermId, visits: &mut u32) -> PeelStep {
    while let Node::Proj { value, .. } = terms.get(term).node {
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
        match terms.get(term).node {
            Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => {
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
    while let Node::Proj { value, .. } = terms.get(term).node {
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
        match terms.get(term).node {
            Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => {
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

fn fits_small_template(terms: &Terms<'_>, term: TermId, max_size: u32) -> bool {
    let info = terms.get(term);
    if info.size() <= max_size {
        return true;
    }
    if !matches!(
        info.node,
        Node::Proj { .. } | Node::App(..) | Node::Lam(..) | Node::Pi(..)
    ) {
        return false;
    }
    consume_non_proj(terms, term, max_size).is_some()
}

#[inline]
pub(super) fn fits_small<'a, H: TelHost<'a>>(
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
fn fits_val_entry<'a, H: TelHost<'a>>(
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
    fits_mixed_guarded(host, wanted, scope, actual, fit_size)
}

#[inline(never)]
fn fits_mixed_guarded<'a, H: TelHost<'a>>(
    host: &mut H,
    wanted: TermId,
    scope: &Scope,
    actual: Val,
    fit_size: u32,
) -> Res<bool> {
    let node = host.tel_heap().terms.get(wanted).node;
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
pub(super) fn fits_mixed_guarded_for_test<'a, H: TelHost<'a>>(
    host: &mut H,
    wanted: TermId,
    scope: &Scope,
    actual: Val,
    fit_size: u32,
) -> Res<bool> {
    fits_mixed_guarded(host, wanted, scope, actual, fit_size)
}

#[cfg(test)]
pub(super) fn fits_mixed_entry_for_test<'a, H: TelHost<'a>>(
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
            let node = host.tel_heap().terms.get(term).node;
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
                let Node::App(f, x) = node else {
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
pub(super) fn fits_from<'a, H: TelHost<'a>>(host: &mut H, scope: &Scope, at: Place) -> Res<bool> {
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
        let node = host.tel_heap().terms.get(term).node;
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
            let Node::App(f, x) = node else {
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
fn try_push<T>(vec: &mut Vec<T>, item: T) -> Res<()> {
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
fn try_push_pair<T>(first: &mut Vec<T>, a: T, second: &mut Vec<T>, b: T) -> bool {
    if first.len() < first.capacity() && second.len() < second.capacity() {
        first.push(a);
        second.push(b);
        true
    } else {
        try_grow_push_pair(first, a, second, b)
    }
}

#[cfg(test)]
fn try_push_with<T>(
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
fn try_push_pair_with<T>(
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

pub(super) fn check_app_tail_entry<'a, H: TelHost<'a>>(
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
            && let Node::Pi(domain, inner) = host.tel_heap().terms.node(body)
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

pub(super) fn const_head_val<'a, H: TelHost<'a>>(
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

pub(super) fn check_const_app_entry<'a, H: TelHost<'a>>(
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
            let used = ctx.want || dep;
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
                try_push(host.tel_parts().1, found)?;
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

pub(super) fn infer_app_entry<'a, H: TelHost<'a>>(host: &mut H, at: Val, base: usize) -> Res<Val> {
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

pub(super) fn apply_const_type_entry<'a, H: TelHost<'a>>(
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

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct TelSpan {
    pub(super) name: NameId,
    pub(super) ty: TermId,
    pub(super) body: TermId,
    pub(super) start: u32,
    pub(super) len: u32,
    pub(super) body_bvar: u32,
    pub(super) arity: u32,
    pub(super) body_flags: u8,
    pub(super) done: bool,
}

const _: () = assert!(core::mem::size_of::<TelSpan>() == 32);

impl TelSpan {
    const EMPTY: Self = Self {
        name: EMPTY_TEL_NAME,
        ty: TermId(0),
        body: TermId(0),
        start: 0,
        len: 0,
        body_bvar: 0,
        arity: 0,
        body_flags: 0,
        done: false,
    };
}

#[derive(Clone, Debug, Default)]
pub(super) struct TelCache {
    slots: Vec<TelSpan>,
    pool: Vec<TelParam>,
    held: usize,
}

impl TelCache {
    pub(super) const fn new() -> Self {
        Self {
            slots: Vec::new(),
            pool: Vec::new(),
            held: 0,
        }
    }

    #[inline]
    fn slot(name: NameId) -> usize {
        index(hash1(u64::from(name.0))) & TEL_CACHE_SLOTS.wrapping_sub(1)
    }

    #[inline]
    pub(super) fn get_by_name(&self, name: NameId) -> Option<TelSpan> {
        let &entry = self.slots.get(Self::slot(name))?;
        (entry.name == name).then_some(entry)
    }

    #[inline]
    pub(super) fn get(&self, name: NameId, ty: TermId) -> Option<TelSpan> {
        let &entry = self.slots.get(Self::slot(name))?;
        (entry.name == name && entry.ty == ty).then_some(entry)
    }

    #[inline]
    pub(super) fn param(&self, span: TelSpan, at: usize) -> Option<TelParam> {
        if at >= index(span.len) {
            return None;
        }
        self.pool.get(index(span.start).wrapping_add(at)).copied()
    }

    #[inline]
    pub(super) fn param_at(&self, at: usize) -> Option<TelParam> {
        self.pool.get(at).copied()
    }

    #[cfg(test)]
    pub(super) fn ensure(
        &mut self,
        terms: &Terms<'_>,
        name: NameId,
        ty: TermId,
        need: usize,
    ) -> Option<TelSpan> {
        self.ensure_with_arity(terms, name, ty, need, 0)
    }

    pub(super) fn ensure_with_arity(
        &mut self,
        terms: &Terms<'_>,
        name: NameId,
        ty: TermId,
        need: usize,
        arity: u32,
    ) -> Option<TelSpan> {
        self.ensure_with_arity_with(
            terms,
            name,
            ty,
            need,
            arity,
            (
                |pool: &mut Vec<TelParam>, more| pool.try_reserve(more).is_ok(),
                |slots: &mut Vec<TelSpan>, more| slots.try_reserve_exact(more).is_ok(),
            ),
        )
    }

    fn ensure_with_arity_with(
        &mut self,
        terms: &Terms<'_>,
        name: NameId,
        ty: TermId,
        need: usize,
        arity: u32,
        (reserve_pool, reserve_slots): (
            impl FnOnce(&mut Vec<TelParam>, usize) -> bool,
            impl FnOnce(&mut Vec<TelSpan>, usize) -> bool,
        ),
    ) -> Option<TelSpan> {
        if let Some(existing) = self.get(name, ty)
            && (index(existing.len) >= need
                || existing.done
                || index(existing.len) >= TEL_MAX_PARAMS)
        {
            return Some(existing);
        }
        let existing = self.get(name, ty);
        let limit = need.min(TEL_MAX_PARAMS);
        let start_len = existing.map_or(0, |s| index(s.len));
        let extra = limit.saturating_sub(start_len);
        let orig_pool_len = self.pool.len();
        let tail_extend =
            existing.is_some_and(|s| index(s.start).saturating_add(index(s.len)) == orig_pool_len);
        let required = if tail_extend { extra } else { limit };
        if orig_pool_len.saturating_add(required) > TEL_CACHE_PARAMS {
            return existing;
        }
        let copy_range = match existing {
            Some(_) if tail_extend => None,
            Some(old) => {
                let old_start = index(old.start);
                let old_end = old_start.saturating_add(index(old.len));
                if old_end > orig_pool_len {
                    return existing;
                }
                Some(old_start..old_end)
            }
            None => None,
        };
        let (start, mut body) = match existing {
            Some(old) if tail_extend => (old.start, old.body),
            Some(old) => {
                let Ok(new_start) = u32::try_from(orig_pool_len) else {
                    return existing;
                };
                (new_start, old.body)
            }
            None => {
                let Ok(new_start) = u32::try_from(orig_pool_len) else {
                    return None;
                };
                (new_start, ty)
            }
        };
        if self.slots.is_empty()
            && (!reserve_slots(&mut self.slots, TEL_CACHE_SLOTS)
                || self.slots.capacity() < TEL_CACHE_SLOTS)
        {
            return existing;
        }
        if self.pool.capacity().saturating_sub(orig_pool_len) < required
            && (!reserve_pool(&mut self.pool, required)
                || self.pool.capacity().saturating_sub(orig_pool_len) < required)
        {
            return existing;
        }
        if let Some(range) = copy_range {
            if self.pool.capacity().saturating_sub(orig_pool_len) < range.len() {
                return existing;
            }
            self.pool.extend_from_within(range);
        }
        let mut count = start_len;
        let mut info = terms.get(body);
        while count < limit && matches!(info.node, Node::Pi(..)) {
            if self.pool.len() >= self.pool.capacity() {
                self.pool.truncate(orig_pool_len);
                return existing;
            }
            let Some((inner, inner_info)) = self.push_tel_param(terms, body, info) else {
                break;
            };
            (body, info) = (inner, inner_info);
            count = count.wrapping_add(1);
        }
        if count == 0 {
            self.pool.truncate(orig_pool_len);
            return None;
        }
        let Ok(len) = u32::try_from(count) else {
            self.pool.truncate(orig_pool_len);
            return None;
        };
        let span = Self::finish_tel_span(name, ty, (body, info), start, len, arity);
        if self.slots.is_empty() {
            if self.slots.capacity() < TEL_CACHE_SLOTS {
                self.pool.truncate(orig_pool_len);
                return existing;
            }
            self.slots.resize(TEL_CACHE_SLOTS, TelSpan::EMPTY);
        }
        if let Some(slot) = self.slots.get_mut(Self::slot(name)) {
            if slot.name == EMPTY_TEL_NAME {
                self.held = self.held.saturating_add(1);
            }
            *slot = span;
        }
        Some(span)
    }

    #[inline]
    fn push_tel_param<'t>(
        &mut self,
        terms: &'t Terms<'_>,
        pi: TermId,
        pi_info: &Term,
    ) -> Option<(TermId, &'t Term)> {
        let Node::Pi(domain, inner) = pi_info.node else {
            return None;
        };
        if self.pool.len() == self.pool.capacity() {
            return None;
        }
        let dom_info = terms.get(domain);
        let inner_info = terms.get(inner);
        let mut flags = 0_u8;
        if inner_info.uses_bound() {
            flags |= TelParam::DEPENDS;
        }
        let mut bvar = 0_u32;
        if let Node::BVar(idx) = dom_info.node {
            flags |= TelParam::BVAR;
            bvar = idx;
        } else if dom_info.closed() {
            flags |= TelParam::CLOSED;
            if dom_info.params() == 0 {
                flags |= TelParam::ZERO_PARAMS;
            }
        } else if fits_small_template(terms, domain, FIT_SIZE) {
            flags |= TelParam::SMALL_FIT;
            if dom_info.size() <= FIT_SIZE {
                flags |= TelParam::TINY;
            }
        }
        if pi_info.closed() && pi_info.params() == 0 {
            flags |= TelParam::PI_ZERO_PARAMS;
        }
        self.pool.push(TelParam {
            pi,
            domain,
            bvar,
            flags,
        });
        Some((inner, inner_info))
    }

    const fn finish_tel_span(
        name: NameId,
        ty: TermId,
        (body, body_info): (TermId, &Term),
        start: u32,
        len: u32,
        arity: u32,
    ) -> TelSpan {
        let done = !matches!(body_info.node, Node::Pi(..));
        let mut body_flags = 0_u8;
        let mut body_bvar = 0_u32;
        if let Node::BVar(idx) = body_info.node {
            body_flags |= TEL_BODY_BVAR;
            body_bvar = idx;
        } else if body_info.closed() && body_info.params() == 0 {
            body_flags |= TEL_BODY_ZERO_PARAMS;
        }
        TelSpan {
            name,
            ty,
            body,
            start,
            len,
            body_bvar,
            arity,
            body_flags,
            done,
        }
    }

    pub(super) fn clear(&mut self) {
        self.slots.clear();
        self.pool.clear();
        self.held = 0;
    }

    #[cfg(test)]
    pub(super) const fn held(&self) -> usize {
        self.held
    }

    pub(super) const fn size(&self) -> usize {
        self.slots
            .len()
            .saturating_mul(core::mem::size_of::<TelSpan>())
            .saturating_add(
                self.pool
                    .len()
                    .saturating_mul(core::mem::size_of::<TelParam>()),
            )
    }
}

const SHARED_APP_SIZE: u32 = 8;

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
    anchor: &mut Option<ProjAnchor>,
) -> Res<Val> {
    let (node, closed, shared_app, range) = {
        let terms = &host.heap_ref().terms;
        let info = terms.get(term);
        let shared = matches!(info.node, Node::App(..))
            && info.size() > SHARED_APP_SIZE
            && !info.closed()
            && terms.shared(term, info);
        (info.node, info.closed(), shared, terms.range(term, info))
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
            eval_app_vars(host, f, x, root, vars, anchor)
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
                let scope = if range > DEEP {
                    let (base, from) = match *anchor {
                        Some(a) if a.len <= vars.len() => (a.chain, a.len),
                        _ => (0, 0),
                    };
                    if let Some(a) = *anchor
                        && a.len >= vars.len()
                        && let Ok(rewind) = u32::try_from(a.len.wrapping_sub(vars.len()))
                    {
                        host.heap_ref().chain_scope(root, a.chain, rewind)?
                    } else if let Some(tail) = vars.get(from..)
                        && let Some(chain) = host.heap_and_args().0.extend_chain(base, tail)?
                    {
                        *anchor = Some(ProjAnchor {
                            chain,
                            len: vars.len(),
                        });
                        host.heap_ref().chain_scope(root, chain, 0)?
                    } else if let Some(a) = *anchor
                        && a.len <= vars.len()
                    {
                        let mut scope = host.heap_ref().chain_scope(root, a.chain, 0)?;
                        for &v in vars.get(a.len..).unwrap_or_default() {
                            host.heap_and_args().0.extend(&mut scope, v)?;
                        }
                        scope
                    } else {
                        let mut frame = host.heap_ref().root_frame(root)?;
                        for &v in vars {
                            host.heap_and_args().0.grow(&mut frame, v)?;
                        }
                        *frame.scope()
                    }
                } else {
                    let start = vars.len().saturating_sub(index(range));
                    let slice = vars.get(start..).unwrap_or(vars);
                    let mut frame = host.heap_ref().root_frame(root)?;
                    for &v in slice {
                        host.heap_and_args().0.grow(&mut frame, v)?;
                    }
                    *frame.scope()
                };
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
    anchor: &mut Option<ProjAnchor>,
) -> Res<Val> {
    host.tick_op(TickOp::Enter)?;
    let (mut head, mut last, mut base) = (f, x, None);
    let res = (|| {
        loop {
            let arg = eval_in_vars(host, last, root, vars, anchor)?;
            let before = {
                let (_, args) = host.heap_and_args();
                let before = args.len();
                try_push(args, arg)?;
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
        let value = eval_in_vars(host, head, root, vars, anchor)?;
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
        let computed = eval_in_vars(
            host,
            meta.domain,
            entry.root,
            vars_prefix,
            &mut entry.anchor,
        )?;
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
            let at = eval_in_vars(host, entry.body, entry.root, &entry.vars, &mut entry.anchor)?;
            return walk_from(host, query, at, field);
        };
        if entry.vals_len() >= PROJ_CACHE_VALS {
            let at = eval_in_vars(host, entry.body, entry.root, &entry.vars, &mut entry.anchor)?;
            return walk_from(host, query, at, field);
        }
        let dependent = host.heap_ref().terms.get(inner).uses_bound();
        let need_domain = field == idx || (strict && dependent);
        let (domain, dom_ticked) = if need_domain {
            let evaluated = eval_in_vars(host, dom, entry.root, &entry.vars, &mut entry.anchor)?;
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
            if let Ok(value) = maybe_val
                && try_push_pair(&mut entry.domains, domain, &mut entry.vars, value)
            {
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
        if !try_push_pair(&mut entry.domains, domain, &mut entry.vars, value) {
            return Err(Fail::Nodes.into());
        }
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
    if !meta.valid || host.heap_ref().app_arity(ty) != meta.params || index(idx) >= meta.fields {
        return Err(fail.into());
    }
    let strict = meta.guarded && check_prop(host, ty)?;
    let mut query = ProjQuery {
        name,
        idx,
        subject,
        strict,
        fail,
        fields: &[],
    };
    let (ctor, Some(proj)) = (meta.ctor, meta.proj) else {
        let at = host.val_op(ValOp::CtorPi(meta.ctor, levels, ty))?;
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
            Some(host.heap_ref().app_arg(ty, rev).ok_or(fail)?)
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
            return walk_from(host, &query, at, 0);
        }
        ProjSlot::Hit(entry) => entry,
        ProjSlot::Miss => {
            let mut vars = Vec::new();
            host.heap_ref().extend_args(ty, &mut vars)?;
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
                anchor: None,
            }
        }
    };
    query.fields = &proj.fields;
    let result = step_cached(host, &query, &mut entry);
    if entry.next > 0 || entry.strict_fail_dep.is_some() {
        let _ = host.tick_op(TickOp::Put(entry));
    }
    result
}

#[cfg(test)]
mod alloc_refusal_tests {
    use alloc::format;
    use alloc::vec::Vec;

    use super::{TelCache, try_push_pair_with, try_push_with};
    use crate::nbe::fail::{Code, Fail};
    use crate::nbe::model::script::{Made, Script, Session, Setup};
    use crate::nbe::value::Val;

    #[test]
    fn try_push_and_pair_refuse_atomically_on_oom() {
        let mut args: Vec<Val> = Vec::new();
        assert_eq!(
            try_push_with(&mut args, Val(1), |_, _| false),
            Err(Code::from(Fail::Nodes))
        );
        assert_eq!(args.len(), 0);
        assert_eq!(
            try_push_with(&mut args, Val(1), |buf, n| buf.try_reserve_exact(n).is_ok()),
            Ok(())
        );
        assert_eq!(args.as_slice(), &[Val(1)]);

        let mut domains: Vec<Val> = Vec::new();
        let mut vars: Vec<Val> = Vec::new();
        let mut calls = 0_usize;
        assert!(!try_push_pair_with(
            &mut domains,
            Val(10),
            &mut vars,
            Val(20),
            |buf, n| {
                calls = calls.saturating_add(1);
                calls == 1 && buf.try_reserve_exact(n).is_ok()
            }
        ));
        assert_eq!(domains.len(), 0);
        assert_eq!(vars.len(), 0);

        let mut domains2: Vec<Val> = Vec::new();
        let mut vars2: Vec<Val> = Vec::new();
        assert!(try_push_pair_with(
            &mut domains2,
            Val(10),
            &mut vars2,
            Val(20),
            |buf, n| buf.try_reserve_exact(n).is_ok()
        ));
        assert_eq!(domains2.as_slice(), &[Val(10)]);
        assert_eq!(vars2.as_slice(), &[Val(20)]);
        assert!(!try_push_pair_with(
            &mut domains2,
            Val(30),
            &mut vars2,
            Val(40),
            |_, _| false
        ));
        assert_eq!(domains2.as_slice(), &[Val(10)]);
        assert_eq!(vars2.as_slice(), &[Val(20)]);
    }

    fn assert_tel_cache_empty(cache: &TelCache) {
        assert_eq!(cache.slots.len(), 0);
        assert_eq!(cache.pool.len(), 0);
        assert_eq!(cache.held(), 0);
        assert_eq!(cache.size(), 0);
    }

    #[test]
    fn cold_and_warm_tel_cache_oom_preserves_invariants_and_allows_checks() -> Made<()> {
        let script = Script::parse(
            "(axiom A () Type) (axiom a () A) (axiom f () (-> A A)) (axiom g () (-> A A A)) (def result () A (f a))",
        )?;
        let mut session = Session::open(&script, Setup::PLAIN).map_err(|e| format!("{e:?}"))?;
        session.run(&script).map_err(|e| format!("{e:?}"))?;
        let mut outcome: Made<()> = Ok(());
        session
            .checker
            .inside(&mut session.own.store, |core| {
                outcome = (|| -> Made<()> {
                    let f_name = core.names.lookup("f").ok_or("missing f")?;
                    let g_name = core.names.lookup("g").ok_or("missing g")?;
                    let f_ty = core.constant(f_name).ok_or("missing f const")?.ty;
                    let g_ty = core.constant(g_name).ok_or("missing g const")?.ty;
                    let terms = &core.heap.terms;
                    let ok_pool = |pool: &mut Vec<_>, n| pool.try_reserve_exact(n).is_ok();
                    let ok_slots = |slots: &mut Vec<_>, n| slots.try_reserve_exact(n).is_ok();

                    let mut cache = TelCache::new();
                    assert_eq!(
                        cache.ensure_with_arity_with(
                            terms,
                            f_name,
                            f_ty,
                            1,
                            0,
                            (ok_pool, |_, _| false),
                        ),
                        None
                    );
                    assert_tel_cache_empty(&cache);
                    assert_eq!(
                        cache.ensure_with_arity_with(
                            terms,
                            f_name,
                            f_ty,
                            1,
                            0,
                            (|_, _| false, ok_slots),
                        ),
                        None
                    );
                    assert_tel_cache_empty(&cache);

                    let g_one = cache
                        .ensure_with_arity_with(terms, g_name, g_ty, 1, 0, (ok_pool, ok_slots))
                        .ok_or("expected initial g span")?;
                    let pool_before = cache.pool.len();
                    let held_before = cache.held();
                    assert_eq!(g_one.len, 1);

                    let g_tail_refused = cache.ensure_with_arity_with(
                        terms,
                        g_name,
                        g_ty,
                        2,
                        0,
                        (|_, _| false, ok_slots),
                    );
                    assert_eq!(g_tail_refused, Some(g_one));
                    assert_eq!(cache.pool.len(), pool_before);
                    assert_eq!(cache.held(), held_before);

                    let f_ok = cache
                        .ensure_with_arity_with(terms, f_name, f_ty, 1, 0, (ok_pool, ok_slots))
                        .ok_or("expected f span")?;
                    assert_eq!(f_ok.len, 1);
                    let pool_reloc = cache.pool.len();
                    let held_reloc = cache.held();

                    let g_reloc_refused = cache.ensure_with_arity_with(
                        terms,
                        g_name,
                        g_ty,
                        2,
                        0,
                        (|_, _| false, ok_slots),
                    );
                    assert_eq!(g_reloc_refused, Some(g_one));
                    assert_eq!(cache.pool.len(), pool_reloc);
                    assert_eq!(cache.held(), held_reloc);

                    let g_two = cache
                        .ensure_with_arity_with(terms, g_name, g_ty, 2, 0, (ok_pool, ok_slots))
                        .ok_or("expected extended g span")?;
                    assert_eq!(g_two.len, 2);
                    assert!(cache.param(g_two, 0).is_some());
                    assert!(cache.param(g_two, 1).is_some());
                    Ok(())
                })();
            })
            .map_err(|e| format!("{e:?}"))?;
        outcome?;

        let mut again = Session::open(&script, Setup::PLAIN).map_err(|e| format!("{e:?}"))?;
        again.run(&script).map_err(|e| format!("{e:?}"))?;
        Ok(())
    }
}
