use std::collections::BTreeMap;

use proofseam_kcheck_core::check::KernelError;
use proofseam_kcheck_core::env::{Declaration, DeclarationHeader};
use proofseam_kcheck_core::expr::{Expr, ExprArena, ExprId, FVarId};
use proofseam_kcheck_core::level::{LevelArena, NameId, NameTable};
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::nbe::{Checker, Switches, Terms};
use proofseam_kcheck_core::policy::AxiomPolicy;

pub type Verdict = Result<(), KernelError>;

pub struct Source<'a> {
    pub names: &'a NameTable,
    pub levels: &'a LevelArena,
    pub exprs: &'a ExprArena,
    pub locals: &'a BTreeMap<FVarId, NameId>,
}

struct Translation<'a> {
    source: &'a Source<'a>,
    terms: Terms,
    done: BTreeMap<ExprId, ExprId>,
}

impl Translation<'_> {
    fn term(&mut self, expr: ExprId) -> Result<ExprId, KernelError> {
        if let Some(&known) = self.done.get(&expr) {
            return Ok(known);
        }
        let node = self
            .source
            .exprs
            .get(expr)
            .ok_or(KernelError::InvalidExpr)?;
        let made = match node {
            Expr::BVar(idx) => self.terms.bvar(idx),
            Expr::FVar(id) => {
                let name = *self
                    .source
                    .locals
                    .get(&id)
                    .ok_or(KernelError::UnknownFVar { fvar: id })?;
                self.terms.const_expr(self.source.levels, name, &[])
            }
            Expr::Sort(level) => self.terms.sort(self.source.levels, level),
            Expr::Const { name, levels } => {
                let args = self
                    .source
                    .exprs
                    .get_levels(levels)
                    .ok_or(KernelError::InvalidExpr)?;
                self.terms.const_expr(self.source.levels, name, args)
            }
            Expr::App { fn_expr, arg_expr } => {
                let function = self.term(fn_expr)?;
                let arg = self.term(arg_expr)?;
                self.terms.application(function, arg)
            }
            Expr::Lam { ty, body, .. } => {
                let ty = self.term(ty)?;
                let body = self.term(body)?;
                self.terms.lam(ty, body)
            }
            Expr::Forall { ty, body, .. } => {
                let ty = self.term(ty)?;
                let body = self.term(body)?;
                self.terms.forall(ty, body)
            }
            Expr::Let { ty, val, body, .. } => {
                let ty = self.term(ty)?;
                let value = self.term(val)?;
                let body = self.term(body)?;
                self.terms.let_expr(ty, value, body)
            }
            Expr::MData { expr } => Some(self.term(expr)?),
            Expr::Lit(_) | Expr::Proj { .. } => return Err(KernelError::InvalidExpr),
        };
        let made = made.ok_or(KernelError::ArenaExhausted)?;
        self.done.insert(expr, made);
        Ok(made)
    }

    fn header(&mut self, header: &DeclarationHeader) -> Result<DeclarationHeader, KernelError> {
        Ok(DeclarationHeader {
            ty: self.term(header.ty)?,
            ..header.clone()
        })
    }

    fn declaration(&mut self, decl: &Declaration) -> Result<Declaration, KernelError> {
        let mut decl = decl.clone();
        let own = self.header(decl.header())?;
        match &mut decl {
            Declaration::Axiom { header, .. } => *header = own,
            Declaration::Definition { header, value, .. }
            | Declaration::Theorem { header, value, .. }
            | Declaration::Opaque { header, value, .. } => {
                *header = own;
                *value = self.term(*value)?;
            }
            _ => return Err(KernelError::InvalidExpr),
        }
        Ok(decl)
    }
}

pub fn admit(
    source: &Source<'_>,
    accepted: &[Declaration],
    candidate: &Declaration,
    policy: &AxiomPolicy,
    limits: Limits,
) -> Result<Verdict, KernelError> {
    let run = |switches| -> Result<Verdict, KernelError> {
        let mut names = source.names.clone();
        let mut levels = source.levels.clone();
        let terms = Terms::source(limits.max_nodes, limits.max_nodes, &levels)
            .ok_or(KernelError::ArenaExhausted)?;
        let mut translation = Translation {
            source,
            terms,
            done: BTreeMap::new(),
        };
        let mut checker = Checker::new(&mut names, policy.clone(), limits, switches, false)?;
        for decl in accepted {
            let decl = translation.declaration(decl)?;
            checker.admit(&mut names, &mut levels, &mut translation.terms, &[decl])?;
        }
        let decl = translation.declaration(candidate)?;
        Ok(checker.admit(&mut names, &mut levels, &mut translation.terms, &[decl]))
    };
    let cached = run(Switches::ALL)?;
    let plain = run(Switches::NONE)?;
    assert_eq!(
        cached.is_ok(),
        plain.is_ok(),
        "caches change the verdict: {cached:?} against {plain:?}"
    );
    Ok(cached)
}
