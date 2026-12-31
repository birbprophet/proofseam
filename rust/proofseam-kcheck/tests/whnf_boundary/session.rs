use std::collections::{BTreeMap, BTreeSet};

use proofseam_kcheck_core::check::{KernelError, TypeChecker};
use proofseam_kcheck_core::env::{Declaration, DeclarationHeader, Environment, Safety};
use proofseam_kcheck_core::expr::{BinderInfo, Expr, ExprArena, ExprId, FVarId, Proof};
use proofseam_kcheck_core::level::{LevelArena, LevelId, NameId, NameTable};
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::policy::AxiomPolicy;

use super::raw::{RawExpr, RawLevel, RawTable};
use super::{Result, mirror};

pub(crate) struct Session {
    pub(crate) declared: Vec<(u32, BTreeSet<u32>, Declaration)>,
    pub(crate) names: NameTable,
    pub(crate) levels: LevelArena,
    pub(crate) exprs: ExprArena,
    pub(crate) env: Environment,
    pub(crate) bound: BTreeSet<u32>,
    pub(crate) fvars: BTreeMap<u32, FVarId>,
    pub(crate) fvar_types: Vec<ExprId>,
}

impl Session {
    pub(crate) fn new(
        table: &RawTable,
        exprs_to_scan: &[&RawExpr],
        limits: Limits,
    ) -> Result<Self> {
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

    pub(crate) fn sort1(&mut self) -> Result<ExprId> {
        let zero = self.levels.zero();
        let one = self.levels.succ(zero).ok_or(KernelError::ArenaExhausted)?;
        Ok(self.exprs.sort(one).ok_or(KernelError::ArenaExhausted)?)
    }

    pub(crate) fn fn_ty(&mut self, arity: u32) -> Result<ExprId> {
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

    pub(crate) fn lower_level(&mut self, level: &RawLevel) -> Result<LevelId> {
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

    pub(crate) fn lower_expr(&mut self, expr: &RawExpr) -> Result<ExprId> {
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

    pub(crate) fn checker(&mut self) -> Result<TypeChecker<'_>> {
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

    pub(crate) fn mirrored_equal(&mut self, lhs: ExprId, rhs: ExprId) -> Result<Option<bool>> {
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

    pub(crate) fn strip_spine_mdata(&mut self, expr: ExprId) -> Result<ExprId> {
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

pub(crate) fn axiom(name: &str, ty: ExprId) -> Declaration {
    Declaration::Axiom {
        header: DeclarationHeader {
            name: name.into(),
            level_params: Vec::new(),
            ty,
        },
        is_unsafe: false,
    }
}

pub(crate) fn eval_whnf_with_steps(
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
