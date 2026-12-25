mod mirror;

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::io::{ErrorKind, Write};
use std::path::Path;
use std::process::{Command, Stdio};
use std::str::SplitAsciiWhitespace;

use proofseam_kcheck_core::check::{KernelError, TypeChecker};
use proofseam_kcheck_core::env::{
    Declaration, DeclarationHeader, Environment, ReducibilityHint, Safety,
};
use proofseam_kcheck_core::expr::{BinderInfo, Expr, ExprArena, ExprId, FVarId, Proof};
use proofseam_kcheck_core::level::{LevelArena, LevelId, NameId, NameTable};
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::policy::AxiomPolicy;

#[path = "support/xorshift.rs"]
mod xorshift;

use xorshift::{Xorshift32, assert_never_stalls};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

const GOLDEN_VECTORS: &str = include_str!("../vectors/whnf-boundary.ndjson");
const SEED_COUNT: u32 = 64;
const MAX_SEED_COUNT: u32 = 1024;
const HINT_TRAP_LEN: u32 = 24;
const HINT_PROBE_BUDGET: u64 = 10;

fn seed_count(default: u32) -> Result<u32> {
    assert!(default > 0 && default <= MAX_SEED_COUNT);
    match std::env::var("PROOFSEAM_KCHECK_SEEDS") {
        Ok(raw) => {
            let parsed = raw
                .trim()
                .parse::<u32>()
                .map_err(|err| format!("invalid PROOFSEAM_KCHECK_SEEDS={raw:?}: {err}"))?;
            if parsed == 0 || parsed > MAX_SEED_COUNT {
                return Err(format!(
                    "PROOFSEAM_KCHECK_SEEDS must be in 1..={MAX_SEED_COUNT}, got {parsed}"
                )
                .into());
            }
            Ok(parsed)
        }
        Err(std::env::VarError::NotPresent) => Ok(default),
        Err(err) => Err(format!("unreadable PROOFSEAM_KCHECK_SEEDS: {err}").into()),
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum RawLevel {
    Zero,
    Param(u32),
    Succ(Box<Self>),
    Max(Box<Self>, Box<Self>),
    IMax(Box<Self>, Box<Self>),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum RawHint {
    Irreducible,
    Regular(u32),
    Abbrev,
}

impl RawHint {
    const fn rank(self) -> (u8, u32) {
        match self {
            Self::Abbrev => (2, 0),
            Self::Regular(h) => (1, h),
            Self::Irreducible => (0, 0),
        }
    }

    const fn gt(self, other: Self) -> bool {
        let (a1, a2) = self.rank();
        let (b1, b2) = other.rank();
        b1 < a1 || (a1 == b1 && b2 < a2)
    }

    const fn to_kernel(self) -> ReducibilityHint {
        match self {
            Self::Irreducible => ReducibilityHint::Opaque,
            Self::Regular(h) => ReducibilityHint::Regular(h),
            Self::Abbrev => ReducibilityHint::Abbrev,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum RawExpr {
    BVar(u32),
    FVar(u32),
    Sort(RawLevel),
    App(Box<Self>, Box<Self>),
    Lam(Box<Self>, Box<Self>),
    Forall(Box<Self>, Box<Self>),
    Let(Box<Self>, Box<Self>, Box<Self>),
    MData(Box<Self>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct RawBinding {
    id: u32,
    hint: RawHint,
    value: RawExpr,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct RawTable {
    threshold: RawHint,
    bindings: Vec<RawBinding>,
}

impl RawTable {
    fn lookup(&self, id: u32) -> Option<(RawHint, &RawExpr)> {
        self.bindings
            .iter()
            .find(|binding| binding.id == id)
            .map(|binding| (binding.hint, &binding.value))
    }

    fn unfold(&self, id: u32) -> Option<&RawExpr> {
        let (hint, val) = self.lookup(id)?;
        hint.gt(self.threshold).then_some(val)
    }

    fn bound_ids(&self) -> BTreeSet<u32> {
        self.bindings.iter().map(|b| b.id).collect()
    }
}

impl RawExpr {
    fn strip_mdata(&self) -> &Self {
        let mut cur = self;
        while let Self::MData(inner) = cur {
            cur = inner;
        }
        cur
    }

    fn has_loose_bvar_ge(&self, cutoff: u32) -> bool {
        match self {
            Self::BVar(idx) => *idx >= cutoff,
            Self::FVar(_) | Self::Sort(_) => false,
            Self::App(f, a) => f.has_loose_bvar_ge(cutoff) || a.has_loose_bvar_ge(cutoff),
            Self::Lam(ty, body) | Self::Forall(ty, body) => {
                ty.has_loose_bvar_ge(cutoff) || body.has_loose_bvar_ge(cutoff.saturating_add(1))
            }
            Self::Let(ty, val, body) => {
                ty.has_loose_bvar_ge(cutoff)
                    || val.has_loose_bvar_ge(cutoff)
                    || body.has_loose_bvar_ge(cutoff.saturating_add(1))
            }
            Self::MData(inner) => inner.has_loose_bvar_ge(cutoff),
        }
    }

    fn lift_loose_bvars(&self, cutoff: u32, amount: u32) -> Self {
        match self {
            Self::BVar(idx) => {
                if *idx >= cutoff {
                    Self::BVar(idx.saturating_add(amount))
                } else {
                    Self::BVar(*idx)
                }
            }
            Self::FVar(id) => Self::FVar(*id),
            Self::Sort(lvl) => Self::Sort(lvl.clone()),
            Self::App(f, a) => Self::App(
                Box::new(f.lift_loose_bvars(cutoff, amount)),
                Box::new(a.lift_loose_bvars(cutoff, amount)),
            ),
            Self::Lam(ty, body) => Self::Lam(
                Box::new(ty.lift_loose_bvars(cutoff, amount)),
                Box::new(body.lift_loose_bvars(cutoff.saturating_add(1), amount)),
            ),
            Self::Forall(ty, body) => Self::Forall(
                Box::new(ty.lift_loose_bvars(cutoff, amount)),
                Box::new(body.lift_loose_bvars(cutoff.saturating_add(1), amount)),
            ),
            Self::Let(ty, val, body) => Self::Let(
                Box::new(ty.lift_loose_bvars(cutoff, amount)),
                Box::new(val.lift_loose_bvars(cutoff, amount)),
                Box::new(body.lift_loose_bvars(cutoff.saturating_add(1), amount)),
            ),
            Self::MData(inner) => Self::MData(Box::new(inner.lift_loose_bvars(cutoff, amount))),
        }
    }

    fn instantiate_at(&self, offset: u32, val: &Self) -> Self {
        match self {
            Self::BVar(idx) => match idx.cmp(&offset) {
                std::cmp::Ordering::Less => Self::BVar(*idx),
                std::cmp::Ordering::Equal => val.lift_loose_bvars(0, offset),
                std::cmp::Ordering::Greater => Self::BVar(idx.saturating_sub(1)),
            },
            Self::FVar(id) => Self::FVar(*id),
            Self::Sort(lvl) => Self::Sort(lvl.clone()),
            Self::App(f, a) => Self::App(
                Box::new(f.instantiate_at(offset, val)),
                Box::new(a.instantiate_at(offset, val)),
            ),
            Self::Lam(ty, body) => Self::Lam(
                Box::new(ty.instantiate_at(offset, val)),
                Box::new(body.instantiate_at(offset.saturating_add(1), val)),
            ),
            Self::Forall(ty, body) => Self::Forall(
                Box::new(ty.instantiate_at(offset, val)),
                Box::new(body.instantiate_at(offset.saturating_add(1), val)),
            ),
            Self::Let(ty, v, body) => Self::Let(
                Box::new(ty.instantiate_at(offset, val)),
                Box::new(v.instantiate_at(offset, val)),
                Box::new(body.instantiate_at(offset.saturating_add(1), val)),
            ),
            Self::MData(inner) => Self::MData(Box::new(inner.instantiate_at(offset, val))),
        }
    }

    fn collect_arities(&self, arities: &mut BTreeMap<u32, u32>) {
        self.collect_arities_with(0, arities);
    }

    fn collect_arities_with(&self, applied: u32, arities: &mut BTreeMap<u32, u32>) {
        match self {
            Self::FVar(id) => {
                let entry = arities.entry(*id).or_insert(0);
                if applied > *entry {
                    *entry = applied;
                }
            }
            Self::BVar(_) | Self::Sort(_) => {}
            Self::App(f, a) => {
                f.collect_arities_with(applied.saturating_add(1), arities);
                a.collect_arities_with(0, arities);
            }
            Self::Lam(ty, body) | Self::Forall(ty, body) => {
                ty.collect_arities_with(0, arities);
                body.collect_arities_with(0, arities);
            }
            Self::Let(ty, val, body) => {
                ty.collect_arities_with(0, arities);
                val.collect_arities_with(0, arities);
                body.collect_arities_with(0, arities);
            }
            Self::MData(inner) => inner.collect_arities_with(applied, arities),
        }
    }

    fn lam_arity(&self) -> u32 {
        match self.strip_mdata() {
            Self::Lam(_, body) => 1_u32.saturating_add(body.lam_arity()),
            Self::Let(_, _, body) => body.lam_arity(),
            _ => 0,
        }
    }
}

fn ref_is_whnf(table: &RawTable, expr: &RawExpr) -> bool {
    match expr {
        RawExpr::Sort(_) | RawExpr::BVar(_) | RawExpr::Lam(_, _) | RawExpr::Forall(_, _) => true,
        RawExpr::FVar(id) => table.unfold(*id).is_none(),
        RawExpr::App(f, _) => !matches!(f.as_ref(), RawExpr::Lam(_, _)) && ref_is_whnf(table, f),
        RawExpr::Let(_, _, _) | RawExpr::MData(_) => false,
    }
}

fn ref_whnf_fuel(table: &RawTable, fuel: u32, expr: &RawExpr) -> Option<RawExpr> {
    let rem = fuel.checked_sub(1)?;
    match expr.strip_mdata() {
        RawExpr::Let(_, val, body) => ref_whnf_fuel(table, rem, &body.instantiate_at(0, val)),
        RawExpr::FVar(id) => table.unfold(*id).map_or_else(
            || Some(RawExpr::FVar(*id)),
            |val| ref_whnf_fuel(table, rem, val),
        ),
        RawExpr::App(f, a) => match ref_whnf_fuel(table, rem, f)? {
            RawExpr::Lam(_, body) => ref_whnf_fuel(table, rem, &body.instantiate_at(0, a)),
            other => Some(RawExpr::App(Box::new(other), a.clone())),
        },
        other => Some(other.clone()),
    }
}

fn ref_is_def_eq_fuel(table: &RawTable, fuel: u32, lhs: &RawExpr, rhs: &RawExpr) -> bool {
    if fuel == 0 {
        return false;
    }
    if lhs.strip_mdata() == rhs.strip_mdata() {
        return true;
    }
    matches!(
        (ref_whnf_fuel(table, fuel, lhs), ref_whnf_fuel(table, fuel, rhs)),
        (Some(x), Some(y)) if x == y
    )
}

struct Tokens<'a>(SplitAsciiWhitespace<'a>);

impl<'a> Tokens<'a> {
    fn word(&mut self) -> Result<&'a str> {
        self.0.next().ok_or_else(|| "truncated vector".into())
    }

    fn number(&mut self) -> Result<u32> {
        Ok(self.word()?.parse()?)
    }

    fn level(&mut self) -> Result<RawLevel> {
        match self.word()? {
            "zero" => Ok(RawLevel::Zero),
            "param" => Ok(RawLevel::Param(self.number()?)),
            "succ" => Ok(RawLevel::Succ(Box::new(self.level()?))),
            "max" => Ok(RawLevel::Max(
                Box::new(self.level()?),
                Box::new(self.level()?),
            )),
            "imax" => Ok(RawLevel::IMax(
                Box::new(self.level()?),
                Box::new(self.level()?),
            )),
            tag => Err(format!("unknown level {tag}").into()),
        }
    }

    fn hint(&mut self) -> Result<RawHint> {
        match self.word()? {
            "irred" => Ok(RawHint::Irreducible),
            "reg" => Ok(RawHint::Regular(self.number()?)),
            "abbrev" => Ok(RawHint::Abbrev),
            tag => Err(format!("unknown hint {tag}").into()),
        }
    }

    fn expr(&mut self) -> Result<RawExpr> {
        match self.word()? {
            "b" => Ok(RawExpr::BVar(self.number()?)),
            "f" => Ok(RawExpr::FVar(self.number()?)),
            "sort" => Ok(RawExpr::Sort(self.level()?)),
            "meta" => Ok(RawExpr::MData(Box::new(self.expr()?))),
            "app" => Ok(RawExpr::App(Box::new(self.expr()?), Box::new(self.expr()?))),
            "lam" => Ok(RawExpr::Lam(Box::new(self.expr()?), Box::new(self.expr()?))),
            "pi" => Ok(RawExpr::Forall(
                Box::new(self.expr()?),
                Box::new(self.expr()?),
            )),
            "let" => Ok(RawExpr::Let(
                Box::new(self.expr()?),
                Box::new(self.expr()?),
                Box::new(self.expr()?),
            )),
            tag => Err(format!("unknown expr {tag}").into()),
        }
    }

    fn table(&mut self) -> Result<RawTable> {
        let threshold = self.hint()?;
        let count = self.number()?;
        let mut bindings = Vec::with_capacity(usize::try_from(count)?);
        for _ in 0..count {
            let id = self.number()?;
            let hint = self.hint()?;
            let value = self.expr()?;
            bindings.push(RawBinding { id, hint, value });
        }
        Ok(RawTable {
            threshold,
            bindings,
        })
    }
}

struct Session {
    declared: Vec<(u32, BTreeSet<u32>, Declaration)>,
    names: NameTable,
    levels: LevelArena,
    exprs: ExprArena,
    env: Environment,
    bound: BTreeSet<u32>,
    fvars: BTreeMap<u32, FVarId>,
    fvar_types: Vec<ExprId>,
}

impl Session {
    fn new(table: &RawTable, exprs_to_scan: &[&RawExpr], limits: Limits) -> Result<Self> {
        let bound = table.bound_ids();
        let mut arities = BTreeMap::new();
        for binding in &table.bindings {
            let entry = arities.entry(binding.id).or_insert(0);
            let lam_a = binding.value.lam_arity();
            if lam_a > *entry {
                *entry = lam_a;
            }
            binding.value.collect_arities(&mut arities);
        }
        for expr in exprs_to_scan {
            expr.collect_arities(&mut arities);
        }
        for binding in &table.bindings {
            if let RawExpr::FVar(target) = binding.value.strip_mdata()
                && let Some(&target_arity) = arities.get(target)
            {
                let entry = arities.entry(binding.id).or_insert(0);
                if target_arity > *entry {
                    *entry = target_arity;
                }
            }
        }
        let mut session = Self {
            declared: Vec::new(),
            names: NameTable::new(),
            levels: LevelArena::new(),
            exprs: ExprArena::new(),
            env: Environment::with_limits(AxiomPolicy::strict(), limits),
            bound,
            fvars: BTreeMap::new(),
            fvar_types: Vec::new(),
        };
        let mut next_fvar = 0_u32;
        for (&raw_id, &arity) in &arities {
            if !session.bound.contains(&raw_id) {
                let ty = session.fn_ty(arity)?;
                session.fvars.insert(raw_id, FVarId(next_fvar));
                session.fvar_types.push(ty);
                next_fvar = next_fvar
                    .checked_add(1)
                    .ok_or(KernelError::ArenaExhausted)?;
            }
        }
        for binding in &table.bindings {
            let arity = arities.get(&binding.id).copied().unwrap_or(0);
            let ty = session.fn_ty(arity)?;
            let value = session.lower_expr(&binding.value)?;
            let name = format!("d_{}", binding.id);
            let header = DeclarationHeader {
                name: name.clone(),
                level_params: Vec::new(),
                ty,
            };
            let decl = if binding.hint.gt(table.threshold) {
                Declaration::Definition {
                    header,
                    value,
                    hints: binding.hint.to_kernel(),
                    safety: Safety::Safe,
                    all: vec![name],
                }
            } else {
                Declaration::Opaque {
                    header,
                    value,
                    is_unsafe: false,
                    all: vec![name],
                }
            };
            session.env.insert(decl.clone())?;
            let mut uses = BTreeMap::new();
            binding.value.collect_arities(&mut uses);
            let uses = uses
                .into_keys()
                .filter(|id| session.bound.contains(id))
                .collect();
            session.declared.push((binding.id, uses, decl));
        }
        Ok(session)
    }

    fn sort1(&mut self) -> Result<ExprId> {
        let zero = self.levels.zero();
        let one = self.levels.succ(zero).ok_or(KernelError::ArenaExhausted)?;
        Ok(self.exprs.sort(one).ok_or(KernelError::ArenaExhausted)?)
    }

    fn fn_ty(&mut self, arity: u32) -> Result<ExprId> {
        let base = self.sort1()?;
        let mut ty = base;
        for _ in 0..arity {
            ty = self
                .exprs
                .forall(NameId(0), base, ty, BinderInfo::Default)
                .ok_or(KernelError::ArenaExhausted)?;
        }
        Ok(ty)
    }

    fn lower_level(&mut self, level: &RawLevel) -> Result<LevelId> {
        let node = match level {
            RawLevel::Zero => return Ok(self.levels.zero()),
            RawLevel::Param(id) => self.levels.param(NameId(*id)),
            RawLevel::Succ(inner) => {
                let a = self.lower_level(inner)?;
                self.levels.succ(a)
            }
            RawLevel::Max(lhs, rhs) => {
                let a = self.lower_level(lhs)?;
                let b = self.lower_level(rhs)?;
                self.levels.max(a, b)
            }
            RawLevel::IMax(lhs, rhs) => {
                let a = self.lower_level(lhs)?;
                let b = self.lower_level(rhs)?;
                self.levels.imax(a, b)
            }
        };
        Ok(node.ok_or(KernelError::ArenaExhausted)?)
    }

    fn lower_expr(&mut self, expr: &RawExpr) -> Result<ExprId> {
        let node = match expr {
            RawExpr::BVar(idx) => self.exprs.bvar(*idx),
            RawExpr::FVar(id) => {
                if self.bound.contains(id) {
                    let name = self
                        .names
                        .intern(&format!("d_{id}"))
                        .ok_or(KernelError::ArenaExhausted)?;
                    self.exprs.const_expr(name, &[])
                } else {
                    let fvar = *self.fvars.get(id).ok_or("unregistered fvar")?;
                    self.exprs.fvar(fvar)
                }
            }
            RawExpr::Sort(lvl) => {
                let l = self.lower_level(lvl)?;
                self.exprs.sort(l)
            }
            RawExpr::App(f, a) => {
                let fn_expr = self.lower_expr(f)?;
                let arg_expr = self.lower_expr(a)?;
                self.exprs.app(fn_expr, arg_expr)
            }
            RawExpr::Lam(ty, body) => {
                let t = self.lower_expr(ty)?;
                let b = self.lower_expr(body)?;
                self.exprs.lam(NameId(0), t, b, BinderInfo::Default)
            }
            RawExpr::Forall(ty, body) => {
                let t = self.lower_expr(ty)?;
                let b = self.lower_expr(body)?;
                self.exprs.forall(NameId(0), t, b, BinderInfo::Default)
            }
            RawExpr::Let(ty, val, body) => {
                let t = self.lower_expr(ty)?;
                let v = self.lower_expr(val)?;
                let b = self.lower_expr(body)?;
                self.exprs.let_expr(NameId(0), t, v, b, false)
            }
            RawExpr::MData(inner) => {
                let e = self.lower_expr(inner)?;
                self.exprs.mdata(e)
            }
        };
        Ok(node.ok_or(KernelError::ArenaExhausted)?)
    }

    fn checker(&mut self) -> Result<TypeChecker<'_>> {
        let mut tc = TypeChecker::new(
            &self.env,
            &mut self.names,
            &mut self.levels,
            &mut self.exprs,
        );
        for (idx, &ty) in self.fvar_types.iter().enumerate() {
            let allocated = tc
                .lctx_mut()
                .push_cdecl(NameId(0), ty, BinderInfo::Default)
                .ok_or(KernelError::ArenaExhausted)?;
            assert_eq!(allocated, FVarId(u32::try_from(idx)?));
        }
        Ok(tc)
    }

    fn mirrored_equal(&mut self, lhs: ExprId, rhs: ExprId) -> Result<Option<bool>> {
        let ty = {
            let mut tc = self.checker()?;
            match (tc.infer_type(lhs), tc.infer_type(rhs)) {
                (Ok(ty), Ok(other)) if tc.is_def_eq(ty, other) == Ok(true) => ty,
                _ => return Ok(None),
            }
        };
        let mut locals = BTreeMap::new();
        let mut accepted = Vec::new();
        for (idx, &ty) in self.fvar_types.iter().enumerate() {
            let id = u32::try_from(idx)?;
            let name = format!("local_{id}");
            let known = self
                .names
                .intern(&name)
                .ok_or(KernelError::ArenaExhausted)?;
            locals.insert(FVarId(id), known);
            accepted.push(axiom(&name, ty));
        }
        let mut waiting = self.declared.clone();
        let mut ready = BTreeSet::new();
        while !waiting.is_empty() {
            let Some(at) = waiting
                .iter()
                .position(|(_, uses, _)| uses.is_subset(&ready))
            else {
                return Ok(None);
            };
            let (id, _, decl) = waiting.remove(at);
            ready.insert(id);
            accepted.push(decl);
        }
        let prop = self
            .exprs
            .sort(self.levels.zero())
            .ok_or(KernelError::ArenaExhausted)?;
        let predicate = self
            .exprs
            .forall(NameId(0), ty, prop, BinderInfo::Default)
            .ok_or(KernelError::ArenaExhausted)?;
        let mut claim = |at| -> Result<ExprId> {
            let var = self.exprs.bvar(0).ok_or(KernelError::ArenaExhausted)?;
            let body = self.exprs.app(var, at).ok_or(KernelError::ArenaExhausted)?;
            Ok(self
                .exprs
                .forall(NameId(0), predicate, body, BinderInfo::Default)
                .ok_or(KernelError::ArenaExhausted)?)
        };
        let (given, wanted) = (claim(rhs)?, claim(lhs)?);
        accepted.push(axiom("witness", given));
        let witness = self
            .names
            .intern("witness")
            .ok_or(KernelError::ArenaExhausted)?;
        let value = self
            .exprs
            .const_expr(witness, &[])
            .ok_or(KernelError::ArenaExhausted)?;
        let candidate = Declaration::Theorem {
            header: DeclarationHeader {
                name: "probe".into(),
                level_params: Vec::new(),
                ty: wanted,
            },
            value: Proof::Term(value),
            all: vec!["probe".into()],
        };
        let source = mirror::Source {
            names: &self.names,
            levels: &self.levels,
            exprs: &self.exprs,
            locals: &locals,
        };
        let policy = AxiomPolicy::custom(accepted.iter().map(|decl| String::from(decl.name())));
        let verdict = match mirror::admit(&source, &accepted, &candidate, &policy, Limits::DEFAULT)
        {
            Ok(verdict) => verdict,
            Err(KernelError::TypeMismatch { .. }) => return Ok(None),
            Err(err) => return Err(err.into()),
        };
        assert!(
            matches!(verdict, Ok(()) | Err(KernelError::TypeMismatch { .. })),
            "unexpected mirrored verdict {verdict:?}"
        );
        Ok(Some(verdict.is_ok()))
    }

    fn strip_spine_mdata(&mut self, expr: ExprId) -> Result<ExprId> {
        match self.exprs.get(expr).ok_or(KernelError::InvalidExpr)? {
            Expr::MData { expr: inner } => self.strip_spine_mdata(inner),
            Expr::App { fn_expr, arg_expr } => {
                let head = self.strip_spine_mdata(fn_expr)?;
                Ok(self
                    .exprs
                    .app(head, arg_expr)
                    .ok_or(KernelError::ArenaExhausted)?)
            }
            _ => Ok(expr),
        }
    }
}

fn axiom(name: &str, ty: ExprId) -> Declaration {
    Declaration::Axiom {
        header: DeclarationHeader {
            name: name.into(),
            level_params: Vec::new(),
            ty,
        },
        is_unsafe: false,
    }
}

fn eval_whnf_with_steps(
    table: &RawTable,
    expr: &RawExpr,
    expected: Option<&RawExpr>,
    max_steps: u64,
) -> Result<(std::result::Result<ExprId, KernelError>, Option<ExprId>)> {
    let limits = Limits {
        max_steps,
        ..Limits::DEFAULT
    };
    let mut scan = vec![expr];
    if let Some(exp) = expected {
        scan.push(exp);
    }
    let mut session = Session::new(table, &scan, limits)?;
    let lowered = session.lower_expr(expr)?;
    let exp_id = expected.map(|e| session.lower_expr(e)).transpose()?;
    let res = session.checker()?.whnf(lowered);
    Ok((res, exp_id))
}

fn run_hint_probe(
    lhs: RawHint,
    rhs: RawHint,
    max_steps: u64,
) -> Result<std::result::Result<bool, KernelError>> {
    let limits = Limits {
        max_steps,
        ..Limits::DEFAULT
    };
    let mut names = NameTable::new();
    let mut levels = LevelArena::new();
    let mut exprs = ExprArena::new();
    let mut env = Environment::with_limits(AxiomPolicy::strict(), limits);
    let zero = levels.zero();
    let one = levels.succ(zero).ok_or(KernelError::ArenaExhausted)?;
    let sort0 = exprs.sort(zero).ok_or(KernelError::ArenaExhausted)?;
    let sort1 = exprs.sort(one).ok_or(KernelError::ArenaExhausted)?;
    let mut prev = sort0;
    for i in 0..=HINT_TRAP_LEN {
        let name = format!("trap_{i}");
        let header = DeclarationHeader {
            name: name.clone(),
            level_params: Vec::new(),
            ty: sort1,
        };
        env.insert(Declaration::Definition {
            header,
            value: prev,
            hints: ReducibilityHint::Abbrev,
            safety: Safety::Safe,
            all: vec![name.clone()],
        })?;
        let id = names.intern(&name).ok_or(KernelError::ArenaExhausted)?;
        prev = exprs
            .const_expr(id, &[])
            .ok_or(KernelError::ArenaExhausted)?;
    }
    let rhs_name = "probe_rhs";
    env.insert(Declaration::Definition {
        header: DeclarationHeader {
            name: rhs_name.into(),
            level_params: Vec::new(),
            ty: sort1,
        },
        value: prev,
        hints: rhs.to_kernel(),
        safety: Safety::Safe,
        all: vec![rhs_name.into()],
    })?;
    let rhs_id = names.intern(rhs_name).ok_or(KernelError::ArenaExhausted)?;
    let rhs_const = exprs
        .const_expr(rhs_id, &[])
        .ok_or(KernelError::ArenaExhausted)?;
    let lhs_name = "probe_lhs";
    env.insert(Declaration::Definition {
        header: DeclarationHeader {
            name: lhs_name.into(),
            level_params: Vec::new(),
            ty: sort1,
        },
        value: rhs_const,
        hints: lhs.to_kernel(),
        safety: Safety::Safe,
        all: vec![lhs_name.into()],
    })?;
    let lhs_id = names.intern(lhs_name).ok_or(KernelError::ArenaExhausted)?;
    let lhs_const = exprs
        .const_expr(lhs_id, &[])
        .ok_or(KernelError::ArenaExhausted)?;
    let mut tc = TypeChecker::new(&env, &mut names, &mut levels, &mut exprs);
    Ok(tc.is_def_eq(lhs_const, rhs_const))
}

fn check_hint_pair(lhs: RawHint, rhs: RawHint, expected: bool) -> Result<()> {
    assert_eq!(lhs.gt(rhs), expected);
    let tight = run_hint_probe(lhs, rhs, HINT_PROBE_BUDGET)?;
    if expected {
        assert_eq!(tight, Ok(true), "expected {lhs:?} > {rhs:?} within budget");
    } else {
        assert_eq!(
            tight,
            Err(KernelError::StepLimitExceeded),
            "expected {lhs:?} <= {rhs:?} to exceed tight budget"
        );
    }
    let full = run_hint_probe(lhs, rhs, Limits::DEFAULT.max_steps)?;
    assert_eq!(full, Ok(true), "hint probe terms must always be defeq");
    Ok(())
}

fn replay_whnf_row(verdict: &str, tag: &str, tokens: &mut Tokens<'_>) -> Result<Option<bool>> {
    let table = tokens.table()?;
    let fuel = tokens.number()?;
    let expr = tokens.expr()?;
    let mut mirrored = None;
    match verdict {
        "ok" => {
            let expected = tokens.expr()?;
            assert_eq!(ref_whnf_fuel(&table, fuel, &expr), Some(expected.clone()));
            assert!(ref_is_whnf(&table, &expected));
            let mut session = Session::new(&table, &[&expr, &expected], Limits::DEFAULT)?;
            let e_id = session.lower_expr(&expr)?;
            let exp_id = session.lower_expr(&expected)?;
            let actual = session.checker()?.whnf(e_id)?;
            if tag == "mdata-spine" {
                let stripped = session.strip_spine_mdata(actual)?;
                assert_eq!(stripped, exp_id);
                assert!(session.checker()?.is_def_eq(actual, exp_id)?);
            } else {
                assert_eq!(actual, exp_id, "whnf mismatch for {tag}");
            }
            assert_eq!(session.checker()?.whnf(actual)?, actual);
            if !expr.has_loose_bvar_ge(0) && !expected.has_loose_bvar_ge(0) {
                assert!(session.checker()?.is_def_eq(e_id, exp_id)?);
                assert!(session.checker()?.is_def_eq(exp_id, e_id)?);
                mirrored = session.mirrored_equal(e_id, exp_id)?;
                assert_ne!(mirrored, Some(false), "{tag}");
            }
        }
        "exhausted" => {
            assert_eq!(ref_whnf_fuel(&table, fuel, &expr), None);
            let (res, _) = eval_whnf_with_steps(&table, &expr, None, u64::from(fuel))?;
            assert_eq!(
                res,
                Err(KernelError::StepLimitExceeded),
                "expected step exhaustion at fuel={fuel} for {tag}"
            );
            let (unrestricted, _) =
                eval_whnf_with_steps(&table, &expr, None, Limits::DEFAULT.max_steps)?;
            assert!(
                unrestricted.is_ok(),
                "exhausted case should reduce with default limits"
            );
        }
        other => return Err(format!("unknown whnf verdict {other}").into()),
    }
    Ok(mirrored)
}

fn replay_defeq_row(verdict: &str, tag: &str, tokens: &mut Tokens<'_>) -> Result<Option<bool>> {
    let expected = verdict.parse::<bool>()?;
    let table = tokens.table()?;
    let fuel = tokens.number()?;
    let lhs = tokens.expr()?;
    let rhs = tokens.expr()?;
    assert_eq!(ref_is_def_eq_fuel(&table, fuel, &lhs, &rhs), expected);
    let mut session = Session::new(&table, &[&lhs, &rhs], Limits::DEFAULT)?;
    let l_id = session.lower_expr(&lhs)?;
    let r_id = session.lower_expr(&rhs)?;
    let forward = session.checker()?.is_def_eq(l_id, r_id)?;
    let backward = session.checker()?.is_def_eq(r_id, l_id)?;
    assert_eq!(forward, expected, "defeq mismatch for {tag}");
    assert_eq!(backward, expected, "defeq asymmetry for {tag}");
    let mirrored = session.mirrored_equal(l_id, r_id)?;
    if let Some(mirrored) = mirrored {
        assert_eq!(mirrored, expected, "mirrored defeq mismatch for {tag}");
    }
    assert!(session.checker()?.is_def_eq(l_id, l_id)?);
    assert!(session.checker()?.is_def_eq(r_id, r_id)?);
    if lhs.strip_mdata() == rhs.strip_mdata() {
        let zero_limits = Limits {
            max_steps: 0,
            ..Limits::DEFAULT
        };
        let mut zero_session = Session::new(&table, &[&lhs, &rhs], zero_limits)?;
        let zl = zero_session.lower_expr(&lhs)?;
        let zr = zero_session.lower_expr(&rhs)?;
        assert_eq!(zero_session.checker()?.is_def_eq(zl, zr), Ok(true));
        assert_eq!(zero_session.checker()?.is_def_eq(zr, zl), Ok(true));
    }
    Ok(mirrored)
}

fn replay_exhaust_row(verdict: &str, tag: &str, tokens: &mut Tokens<'_>) -> Result<()> {
    assert_eq!(verdict, "boundary", "unexpected exhaust verdict {verdict}");
    let table = tokens.table()?;
    let low_fuel = tokens.number()?;
    let high_fuel = tokens.number()?;
    let expr = tokens.expr()?;
    let expected = tokens.expr()?;
    assert_eq!(ref_whnf_fuel(&table, low_fuel, &expr), None);
    assert_eq!(
        ref_whnf_fuel(&table, high_fuel, &expr),
        Some(expected.clone())
    );
    let (full, full_exp) =
        eval_whnf_with_steps(&table, &expr, Some(&expected), Limits::DEFAULT.max_steps)?;
    assert_eq!(full?, full_exp.ok_or("missing expected id")?);
    let (zero, _) = eval_whnf_with_steps(&table, &expr, None, 0)?;
    assert_eq!(zero, Err(KernelError::StepLimitExceeded));
    let cap = u64::from(high_fuel).saturating_mul(16).saturating_add(32);
    let mut exact_min = None;
    for budget in 1..=cap {
        let (res, exp_id) = eval_whnf_with_steps(&table, &expr, Some(&expected), budget)?;
        match res {
            Ok(id) => {
                assert_eq!(id, exp_id.ok_or("missing expected id")?);
                exact_min = Some(budget);
                break;
            }
            Err(KernelError::StepLimitExceeded) => {}
            Err(other) => return Err(format!("unexpected error for {tag}: {other}").into()),
        }
    }
    let min_steps = exact_min.ok_or("failed to find step boundary")?;
    assert!(
        min_steps >= 2,
        "non-normal term {tag} must consume >=2 steps"
    );
    let (below, _) = eval_whnf_with_steps(&table, &expr, None, min_steps.saturating_sub(1))?;
    assert_eq!(below, Err(KernelError::StepLimitExceeded));
    if matches!(tag, "delta-chain" | "delta-beta" | "seeded-delta") {
        assert!(
            min_steps > u64::from(low_fuel),
            "unbatched chain {tag} min_steps={min_steps} should exceed low_fuel={low_fuel}"
        );
    }
    Ok(())
}

fn parse_row(row: &str) -> Result<(&str, &str, &str, &str)> {
    let body = row
        .strip_prefix("[\"")
        .and_then(|s| s.strip_suffix("\"]"))
        .ok_or_else(|| format!("malformed row: {row}"))?;
    let (domain, rest) = body
        .split_once("\",\"")
        .ok_or_else(|| format!("missing domain: {row}"))?;
    let (verdict, rest) = rest
        .split_once("\",\"")
        .ok_or_else(|| format!("missing verdict: {row}"))?;
    let (tag, payload) = rest
        .split_once("\",\"")
        .ok_or_else(|| format!("missing tag: {row}"))?;
    for (label, field) in [
        ("domain", domain),
        ("verdict", verdict),
        ("tag", tag),
        ("payload", payload),
    ] {
        if field.is_empty() || field.contains('"') || field.contains('\\') {
            return Err(format!("invalid {label} field in row: {row}").into());
        }
    }
    Ok((domain, verdict, tag, payload))
}

fn validate_tag(domain: &str, verdict: &str, tag: &str) -> Result<()> {
    let valid = match (domain, verdict) {
        ("whnf", "ok") => matches!(
            tag,
            "beta" | "combined" | "delta" | "mdata" | "mdata-spine" | "neutral" | "redex" | "zeta"
        ),
        ("whnf", "exhausted") => tag == "exhaust",
        ("defeq", "true") => matches!(
            tag,
            "beta" | "beta-zeta" | "delta" | "mdata" | "refl" | "zeta"
        ),
        ("defeq", "false") => matches!(tag, "delta" | "neq"),
        ("hint", "true" | "false") => matches!(tag, "grid" | "seeded"),
        ("exhaust", "boundary") => matches!(
            tag,
            "beta-chain" | "delta-beta" | "delta-chain" | "seeded-delta" | "spine" | "zeta-chain"
        ),
        _ => false,
    };
    if !valid {
        return Err(format!("unexpected tag {tag:?} for ({domain}, {verdict})").into());
    }
    Ok(())
}

fn check_vectors(rows: &str) -> Result<()> {
    assert!(!rows.is_empty(), "empty vector fixture");
    let mut seen = BTreeSet::new();
    let mut counts: BTreeMap<(&str, &str), u32> = BTreeMap::new();
    let mut mirrored = BTreeMap::new();
    for line in rows.lines() {
        let (domain, verdict, tag, payload) = parse_row(line)?;
        validate_tag(domain, verdict, tag)?;
        assert!(
            seen.insert((domain, verdict, tag, payload)),
            "duplicate vector: {line}"
        );
        let mut tokens = Tokens(payload.split_ascii_whitespace());
        match domain {
            "whnf" | "defeq" => {
                let found = if domain == "whnf" {
                    replay_whnf_row(verdict, tag, &mut tokens)?
                } else {
                    replay_defeq_row(verdict, tag, &mut tokens)?
                };
                let entry = mirrored.entry((domain, found)).or_insert(0_u32);
                *entry = entry.saturating_add(1);
            }
            "hint" => {
                let expected = verdict.parse::<bool>()?;
                let lhs = tokens.hint()?;
                let rhs = tokens.hint()?;
                check_hint_pair(lhs, rhs, expected)?;
            }
            "exhaust" => replay_exhaust_row(verdict, tag, &mut tokens)?,
            other => return Err(format!("unknown domain {other}").into()),
        }
        assert_eq!(tokens.0.next(), None, "trailing tokens: {line}");
        let entry = counts.entry((domain, verdict)).or_insert(0);
        *entry = entry.saturating_add(1);
    }
    assert_eq!(
        counts,
        BTreeMap::from([
            (("defeq", "false"), 36),
            (("defeq", "true"), 44),
            (("exhaust", "boundary"), 12),
            (("hint", "false"), 30),
            (("hint", "true"), 18),
            (("whnf", "exhausted"), 6),
            (("whnf", "ok"), 173),
        ])
    );
    assert_eq!(
        mirrored,
        BTreeMap::from([
            (("defeq", None), 1),
            (("defeq", Some(false)), 35),
            (("defeq", Some(true)), 44),
            (("whnf", None), 10),
            (("whnf", Some(true)), 169),
        ])
    );
    Ok(())
}

fn live_oracle() -> Result<Option<String>> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let build = match Command::new("lake")
        .current_dir(&dir)
        .args(["build", "proofseam.kcheck.whnfconformance"])
        .status()
    {
        Ok(status) => status,
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(None),
        Err(err) => return Err(err.into()),
    };
    assert!(
        build.success(),
        "Lean whnfconformance build failed: {build}"
    );
    let mut child = Command::new("lake")
        .current_dir(dir)
        .args(["env", "lean", "--stdin"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    child.stdin.take().ok_or("missing Lean stdin")?.write_all(
        b"import proofseam.kcheck.whnfconformance\n#eval (Proofseam.KCheck.WhnfConformance.boundaryVectors 174).forM IO.println\n",
    )?;
    let output = child.wait_with_output()?;
    let rows = String::from_utf8(output.stdout)?;
    assert!(output.status.success(), "Lean whnf oracle failed: {rows}");
    Ok(Some(rows))
}

#[test]
fn lean_whnf_boundary_vectors() -> Result<()> {
    check_vectors(GOLDEN_VECTORS)
}

#[test]
fn lean_whnf_boundary_oracle_sync() -> Result<()> {
    if let Some(live) = live_oracle()? {
        assert_eq!(
            live, GOLDEN_VECTORS,
            "whnf-boundary.ndjson drifted from live Lean oracle"
        );
    }
    Ok(())
}

struct Rng(Xorshift32);

impl Rng {
    const fn new(seed: u32) -> Self {
        let mut s = seed.wrapping_add(0x9e37_79b9);
        s ^= s >> 16;
        s = s.wrapping_mul(0x85eb_ca6b);
        s ^= s >> 13;
        s = s.wrapping_mul(0xc2b2_ae35);
        s ^= s >> 16;
        Self(Xorshift32::new(s | 1))
    }

    const fn next(&mut self) -> u32 {
        self.0.next()
    }

    fn below(&mut self, bound: u32) -> u32 {
        self.next().checked_rem(bound).unwrap_or(0)
    }

    fn hint(&mut self) -> RawHint {
        match self.below(5) {
            0 => RawHint::Irreducible,
            1 => RawHint::Abbrev,
            _ => RawHint::Regular(self.below(12)),
        }
    }
}

#[test]
fn no_seed_stalls_the_whnf_generator() {
    let unmixed = 0_u32.wrapping_sub(0x9e37_79b9);
    for seed in (0..4_096).chain([unmixed, u32::MAX]) {
        let mut rng = Rng::new(seed);
        assert_never_stalls(&format!("seed {seed}"), || u64::from(rng.next()));
    }
}

#[derive(Default)]
struct Coverage {
    beta: u32,
    zeta_expr: u32,
    zeta_ldecl: u32,
    delta_unfolded: u32,
    delta_blocked: u32,
    hint_true: u32,
    hint_false: u32,
    mdata: u32,
    stuck_neutral: u32,
    step_exhaustion: u32,
    defeq_true: u32,
    defeq_false: u32,
    defeq_refl: u32,
    defeq_symm: u32,
    defeq_trans: u32,
    defeq_congr: u32,
    whnf_idempotent: u32,
}

fn raw_ty0() -> RawExpr {
    RawExpr::Sort(RawLevel::Succ(Box::new(RawLevel::Zero)))
}

fn raw_id_lam() -> RawExpr {
    RawExpr::Lam(Box::new(raw_ty0()), Box::new(RawExpr::BVar(0)))
}

fn raw_k_lam() -> RawExpr {
    RawExpr::Lam(
        Box::new(raw_ty0()),
        Box::new(RawExpr::Lam(
            Box::new(raw_ty0()),
            Box::new(RawExpr::BVar(1)),
        )),
    )
}

fn raw_ki_lam() -> RawExpr {
    RawExpr::Lam(
        Box::new(raw_ty0()),
        Box::new(RawExpr::Lam(
            Box::new(raw_ty0()),
            Box::new(RawExpr::BVar(0)),
        )),
    )
}

fn wrap_raw_mdata(depth: u32, mut expr: RawExpr) -> RawExpr {
    for _ in 0..depth {
        expr = RawExpr::MData(Box::new(expr));
    }
    expr
}

fn check_differential_whnf(
    table: &RawTable,
    expr: &RawExpr,
    cov: &mut Coverage,
) -> Result<RawExpr> {
    let expected = ref_whnf_fuel(table, 32, expr).ok_or("reference whnf exhausted")?;
    assert!(ref_is_whnf(table, &expected));
    let mut session = Session::new(table, &[expr, &expected], Limits::DEFAULT)?;
    let e_id = session.lower_expr(expr)?;
    let exp_id = session.lower_expr(&expected)?;
    let actual = session.checker()?.whnf(e_id)?;
    assert_eq!(actual, exp_id);
    assert_eq!(session.checker()?.whnf(actual)?, actual);
    cov.whnf_idempotent = cov.whnf_idempotent.saturating_add(1);
    if !expr.has_loose_bvar_ge(0) && !expected.has_loose_bvar_ge(0) {
        assert!(session.checker()?.is_def_eq(e_id, exp_id)?);
        assert!(session.checker()?.is_def_eq(exp_id, e_id)?);
        assert_ne!(session.mirrored_equal(e_id, exp_id)?, Some(false));
        cov.defeq_true = cov.defeq_true.saturating_add(1);
        cov.defeq_symm = cov.defeq_symm.saturating_add(1);
    }
    Ok(expected)
}

fn run_beta_zeta_mdata_neutral(rng: &mut Rng, cov: &mut Coverage) -> Result<()> {
    let empty = RawTable {
        threshold: RawHint::Irreducible,
        bindings: Vec::new(),
    };
    let lhs_arg = RawExpr::FVar(1_u32.saturating_add(rng.below(3)));
    let rhs_arg = RawExpr::FVar(1_u32.saturating_add(rng.below(3)));
    let unary_fn = RawExpr::FVar(4_u32.saturating_add(rng.below(2)));
    let binary_fn = RawExpr::FVar(8);
    let mdata_depth = 1_u32.saturating_add(rng.below(3));

    let beta_term = if rng.below(2) == 0 {
        RawExpr::App(
            Box::new(RawExpr::App(
                Box::new(raw_k_lam()),
                Box::new(lhs_arg.clone()),
            )),
            Box::new(rhs_arg),
        )
    } else {
        RawExpr::App(
            Box::new(RawExpr::App(
                Box::new(raw_ki_lam()),
                Box::new(lhs_arg.clone()),
            )),
            Box::new(rhs_arg),
        )
    };
    check_differential_whnf(&empty, &beta_term, cov)?;
    cov.beta = cov.beta.saturating_add(1);

    let zeta_term = RawExpr::Let(
        Box::new(raw_ty0()),
        Box::new(lhs_arg.clone()),
        Box::new(RawExpr::Let(
            Box::new(raw_ty0()),
            Box::new(RawExpr::App(
                Box::new(unary_fn.clone()),
                Box::new(RawExpr::BVar(0)),
            )),
            Box::new(RawExpr::App(
                Box::new(RawExpr::App(
                    Box::new(binary_fn),
                    Box::new(RawExpr::BVar(1)),
                )),
                Box::new(RawExpr::BVar(0)),
            )),
        )),
    );
    check_differential_whnf(&empty, &zeta_term, cov)?;
    cov.zeta_expr = cov.zeta_expr.saturating_add(1);

    let mdata_term = wrap_raw_mdata(
        mdata_depth,
        RawExpr::App(
            Box::new(wrap_raw_mdata(1, raw_id_lam())),
            Box::new(wrap_raw_mdata(1, lhs_arg.clone())),
        ),
    );
    check_differential_whnf(&empty, &mdata_term, cov)?;
    let wrapped_atom = wrap_raw_mdata(mdata_depth, lhs_arg.clone());
    let zero_limits = Limits {
        max_steps: 0,
        ..Limits::DEFAULT
    };
    let mut zero_session = Session::new(&empty, &[&wrapped_atom, &lhs_arg], zero_limits)?;
    let wrapped_id = zero_session.lower_expr(&wrapped_atom)?;
    let atom_id = zero_session.lower_expr(&lhs_arg)?;
    assert_eq!(
        zero_session.checker()?.is_def_eq(wrapped_id, atom_id),
        Ok(true)
    );
    cov.mdata = cov.mdata.saturating_add(1);

    let neutral_term = RawExpr::App(
        Box::new(unary_fn),
        Box::new(RawExpr::App(Box::new(raw_id_lam()), Box::new(lhs_arg))),
    );
    let neutral_res = check_differential_whnf(&empty, &neutral_term, cov)?;
    assert_eq!(neutral_res, neutral_term);
    cov.stuck_neutral = cov.stuck_neutral.saturating_add(1);
    Ok(())
}

fn run_ldecl_zeta_check(rng: &mut Rng, cov: &mut Coverage) -> Result<()> {
    let mut names = NameTable::new();
    let mut levels = LevelArena::new();
    let mut exprs = ExprArena::new();
    let env = Environment::new(AxiomPolicy::strict());
    let zero = levels.zero();
    let one = levels.succ(zero).ok_or(KernelError::ArenaExhausted)?;
    let sort1 = exprs.sort(one).ok_or(KernelError::ArenaExhausted)?;
    let fn_ty = exprs
        .forall(NameId(0), sort1, sort1, BinderInfo::Default)
        .ok_or(KernelError::ArenaExhausted)?;
    let base = exprs.fvar(FVarId(0)).ok_or(KernelError::ArenaExhausted)?;
    let func = exprs.fvar(FVarId(1)).ok_or(KernelError::ArenaExhausted)?;
    let ldecl_expr = exprs.fvar(FVarId(2)).ok_or(KernelError::ArenaExhausted)?;
    let chain_expr = exprs.fvar(FVarId(3)).ok_or(KernelError::ArenaExhausted)?;
    let applied = exprs.app(func, base).ok_or(KernelError::ArenaExhausted)?;
    let target = if rng.below(2) == 0 { base } else { applied };
    let wrapped = exprs.mdata(target).ok_or(KernelError::ArenaExhausted)?;
    let mut tc = TypeChecker::new(&env, &mut names, &mut levels, &mut exprs);
    assert_eq!(
        tc.lctx_mut()
            .push_cdecl(NameId(0), sort1, BinderInfo::Default),
        Some(FVarId(0))
    );
    assert_eq!(
        tc.lctx_mut()
            .push_cdecl(NameId(0), fn_ty, BinderInfo::Default),
        Some(FVarId(1))
    );
    assert_eq!(
        tc.lctx_mut().push_ldecl(NameId(0), sort1, wrapped, false),
        Some(FVarId(2))
    );
    assert_eq!(
        tc.lctx_mut()
            .push_ldecl(NameId(0), sort1, ldecl_expr, false),
        Some(FVarId(3))
    );
    assert_eq!(tc.whnf(ldecl_expr)?, target);
    assert_eq!(tc.whnf(chain_expr)?, target);
    assert!(tc.is_def_eq(chain_expr, target)?);
    assert!(tc.is_def_eq(target, chain_expr)?);
    cov.zeta_ldecl = cov.zeta_ldecl.saturating_add(1);
    Ok(())
}

fn run_delta_and_hint_checks(rng: &mut Rng, cov: &mut Coverage) -> Result<()> {
    let thresh_h = rng.below(6);
    let thresh = RawHint::Regular(thresh_h);
    let hi_hint = if rng.below(2) == 0 {
        RawHint::Abbrev
    } else {
        RawHint::Regular(thresh_h.saturating_add(1).saturating_add(rng.below(4)))
    };
    let lo_hint = if rng.below(2) == 0 {
        RawHint::Irreducible
    } else {
        RawHint::Regular(rng.below(thresh_h.saturating_add(1)))
    };
    let atom_arg = RawExpr::FVar(1_u32.saturating_add(rng.below(3)));
    let unary_fn = RawExpr::FVar(4_u32.saturating_add(rng.below(2)));
    let body = RawExpr::App(Box::new(unary_fn), Box::new(atom_arg));
    let table = RawTable {
        threshold: thresh,
        bindings: vec![
            RawBinding {
                id: 20,
                hint: hi_hint,
                value: body.clone(),
            },
            RawBinding {
                id: 21,
                hint: lo_hint,
                value: body.clone(),
            },
        ],
    };
    let res_hi = check_differential_whnf(&table, &RawExpr::FVar(20), cov)?;
    assert_eq!(res_hi, body);
    cov.delta_unfolded = cov.delta_unfolded.saturating_add(1);

    let res_lo = check_differential_whnf(&table, &RawExpr::FVar(21), cov)?;
    assert_eq!(res_lo, RawExpr::FVar(21));
    cov.delta_blocked = cov.delta_blocked.saturating_add(1);

    let hint_a = rng.hint();
    let hint_b = rng.hint();
    let hint_c = rng.hint();
    let ab = hint_a.gt(hint_b);
    let ba = hint_b.gt(hint_a);
    let bc = hint_b.gt(hint_c);
    let ac = hint_a.gt(hint_c);
    check_hint_pair(hint_a, hint_b, ab)?;
    check_hint_pair(hint_b, hint_a, ba)?;
    check_hint_pair(hint_a, hint_a, false)?;
    assert!(!(ab && ba));
    if ab && bc {
        assert!(ac);
        check_hint_pair(hint_a, hint_c, true)?;
    }
    for verdict in [ab, ba] {
        if verdict {
            cov.hint_true = cov.hint_true.saturating_add(1);
        } else {
            cov.hint_false = cov.hint_false.saturating_add(1);
        }
    }
    Ok(())
}

fn run_defeq_laws_and_exhaustion(rng: &mut Rng, cov: &mut Coverage) -> Result<()> {
    let x_id = 1_u32.saturating_add(rng.below(3));
    let y_id = 1_u32.saturating_add(x_id.checked_rem(3).unwrap_or(0));
    let x = RawExpr::FVar(x_id);
    let y = RawExpr::FVar(y_id);
    let f = RawExpr::FVar(4_u32.saturating_add(rng.below(2)));
    let table = RawTable {
        threshold: RawHint::Irreducible,
        bindings: vec![
            RawBinding {
                id: 30,
                hint: RawHint::Regular(3),
                value: RawExpr::App(Box::new(raw_id_lam()), Box::new(x.clone())),
            },
            RawBinding {
                id: 31,
                hint: RawHint::Regular(2),
                value: RawExpr::Let(
                    Box::new(raw_ty0()),
                    Box::new(x.clone()),
                    Box::new(RawExpr::BVar(0)),
                ),
            },
        ],
    };
    let e_a = RawExpr::MData(Box::new(RawExpr::FVar(30)));
    let e_b = RawExpr::FVar(31);
    let e_c = x.clone();
    let app_a = RawExpr::App(Box::new(f.clone()), Box::new(e_a.clone()));
    let app_c = RawExpr::App(Box::new(f.clone()), Box::new(e_c.clone()));
    let app_y = RawExpr::App(Box::new(f), Box::new(y.clone()));
    let lam_a = RawExpr::Lam(Box::new(raw_ty0()), Box::new(e_a.clone()));
    let lam_c = RawExpr::Lam(Box::new(raw_ty0()), Box::new(e_c.clone()));
    let pi_a = RawExpr::Forall(Box::new(raw_ty0()), Box::new(e_a.clone()));
    let pi_c = RawExpr::Forall(Box::new(raw_ty0()), Box::new(e_c.clone()));

    let all = [
        &e_a, &e_b, &e_c, &y, &app_a, &app_c, &app_y, &lam_a, &lam_c, &pi_a, &pi_c,
    ];
    let mut session = Session::new(&table, &all, Limits::DEFAULT)?;
    let id_a = session.lower_expr(&e_a)?;
    let id_b = session.lower_expr(&e_b)?;
    let id_c = session.lower_expr(&e_c)?;
    let id_y = session.lower_expr(&y)?;
    let id_app_a = session.lower_expr(&app_a)?;
    let id_app_c = session.lower_expr(&app_c)?;
    let id_app_y = session.lower_expr(&app_y)?;
    let id_lam_a = session.lower_expr(&lam_a)?;
    let id_lam_c = session.lower_expr(&lam_c)?;
    let id_pi_a = session.lower_expr(&pi_a)?;
    let id_pi_c = session.lower_expr(&pi_c)?;

    assert!(session.checker()?.is_def_eq(id_a, id_a)?);
    assert!(session.checker()?.is_def_eq(id_c, id_c)?);
    cov.defeq_refl = cov.defeq_refl.saturating_add(2);

    assert!(session.checker()?.is_def_eq(id_a, id_b)?);
    assert!(session.checker()?.is_def_eq(id_b, id_c)?);
    assert!(session.checker()?.is_def_eq(id_a, id_c)?);
    assert!(session.checker()?.is_def_eq(id_c, id_a)?);
    cov.defeq_trans = cov.defeq_trans.saturating_add(1);
    cov.defeq_symm = cov.defeq_symm.saturating_add(1);
    cov.defeq_true = cov.defeq_true.saturating_add(3);

    assert!(session.checker()?.is_def_eq(id_app_a, id_app_c)?);
    assert!(session.checker()?.is_def_eq(id_lam_a, id_lam_c)?);
    assert!(session.checker()?.is_def_eq(id_pi_a, id_pi_c)?);
    assert!(!session.checker()?.is_def_eq(id_c, id_y)?);
    assert!(!session.checker()?.is_def_eq(id_y, id_c)?);
    assert!(!session.checker()?.is_def_eq(id_app_a, id_app_y)?);
    cov.defeq_congr = cov.defeq_congr.saturating_add(4);
    cov.defeq_false = cov.defeq_false.saturating_add(3);

    let chain_len = 3_u32.saturating_add(rng.below(4));
    let mut bindings = Vec::new();
    for i in 0..chain_len {
        let next = if i.saturating_add(1) == chain_len {
            x.clone()
        } else {
            RawExpr::FVar(100_u32.saturating_add(i).saturating_add(1))
        };
        bindings.push(RawBinding {
            id: 100_u32.saturating_add(i),
            hint: RawHint::Regular(2),
            value: next,
        });
    }
    let chain_table = RawTable {
        threshold: RawHint::Irreducible,
        bindings,
    };
    let head = RawExpr::FVar(100);
    assert_eq!(ref_whnf_fuel(&chain_table, chain_len, &head), None);
    assert_eq!(
        ref_whnf_fuel(&chain_table, chain_len.saturating_add(1), &head),
        Some(x.clone())
    );
    let (tight, _) = eval_whnf_with_steps(&chain_table, &head, None, u64::from(chain_len))?;
    assert_eq!(tight, Err(KernelError::StepLimitExceeded));
    let (full, exp_id) =
        eval_whnf_with_steps(&chain_table, &head, Some(&x), Limits::DEFAULT.max_steps)?;
    assert_eq!(full?, exp_id.ok_or("missing expected id")?);
    cov.step_exhaustion = cov.step_exhaustion.saturating_add(1);
    Ok(())
}

#[test]
fn whnf_defeq_differential_multi_seed() -> Result<()> {
    let seeds = seed_count(SEED_COUNT)?;
    let mut executed_seeds = 0_u32;
    let mut cov = Coverage::default();
    for seed_idx in 0..seeds {
        let seed = 0x5748_4e46_u32.wrapping_add(seed_idx.wrapping_mul(0x9e37_79b9));
        let mut rng = Rng::new(seed);
        for _ in 0..4 {
            run_beta_zeta_mdata_neutral(&mut rng, &mut cov)?;
            run_delta_and_hint_checks(&mut rng, &mut cov)?;
            run_defeq_laws_and_exhaustion(&mut rng, &mut cov)?;
        }
        for _ in 0..2 {
            run_ldecl_zeta_check(&mut rng, &mut cov)?;
        }
        executed_seeds = executed_seeds.saturating_add(1);
    }
    assert!(executed_seeds > 0 && executed_seeds == seeds);
    assert!(cov.beta >= seeds.saturating_mul(4));
    assert!(cov.zeta_expr >= seeds.saturating_mul(4));
    assert!(cov.zeta_ldecl >= seeds.saturating_mul(2));
    assert!(cov.delta_unfolded >= seeds.saturating_mul(4));
    assert!(cov.delta_blocked >= seeds.saturating_mul(4));
    assert!(cov.hint_true >= seeds.saturating_mul(2));
    assert!(cov.hint_false >= seeds.saturating_mul(2));
    assert!(cov.mdata >= seeds.saturating_mul(4));
    assert!(cov.stuck_neutral >= seeds.saturating_mul(4));
    assert!(cov.step_exhaustion >= seeds.saturating_mul(4));
    assert!(cov.defeq_true >= seeds.saturating_mul(8));
    assert!(cov.defeq_false >= seeds.saturating_mul(8));
    assert!(cov.defeq_refl >= seeds.saturating_mul(8));
    assert!(cov.defeq_symm >= seeds.saturating_mul(8));
    assert!(cov.defeq_trans >= seeds.saturating_mul(4));
    assert!(cov.defeq_congr >= seeds.saturating_mul(8));
    assert!(cov.whnf_idempotent >= seeds.saturating_mul(16));
    Ok(())
}
