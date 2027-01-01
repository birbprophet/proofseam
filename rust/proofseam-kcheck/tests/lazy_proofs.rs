use std::error::Error;

use proofseam_kcheck_core::check::{KernelError, TypeChecker, check_and_insert_decl};
use proofseam_kcheck_core::env::{Declaration, DeclarationHeader, Environment};
use proofseam_kcheck_core::expr::{
    BinderInfo, ConstArgsId, ExportId, ExportNode, Expr, ExprArena, ExprId, Proof,
};
use proofseam_kcheck_core::level::{LevelArena, LevelId, NameId, NameTable};
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::policy::AxiomPolicy;

#[path = "lazy_proofs/rollback_and_marks.rs"]
mod rollback_and_marks;
#[path = "support/snapshot.rs"]
mod snapshot;

use snapshot::Snapshot;

type Result<T> = std::result::Result<T, Box<dyn Error>>;

const ROUNDS: u32 = 400;

struct Rng(u64);

impl Rng {
    fn below(&mut self, bound: usize) -> usize {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        usize::try_from(self.0.wrapping_shr(33))
            .ok()
            .and_then(|n| n.checked_rem(bound))
            .unwrap_or(0)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Term {
    Var(u32),
    Prop,
    Theorem(usize),
    App(Box<Self>, Box<Self>),
    Lam(Box<Self>, Box<Self>),
    Pi(Box<Self>, Box<Self>),
    Let(Box<Self>, Box<Self>, Box<Self>),
}

fn boxed(term: &Term) -> Box<Term> {
    Box::new(term.clone())
}

struct Side {
    env: Environment,
    names: NameTable,
    levels: LevelArena,
    exprs: ExprArena,
    theorems: Vec<NameId>,
    empty: ConstArgsId,
    memo: Vec<(Term, ExportId)>,
}

impl Side {
    fn new() -> Result<Self> {
        let mut exprs = ExprArena::new();
        let empty = exprs.intern_levels(&[]).ok_or("levels")?;
        Ok(Self {
            env: Environment::with_limits(AxiomPolicy::strict(), Limits::DEFAULT),
            names: NameTable::new(),
            levels: LevelArena::new(),
            exprs,
            theorems: Vec::new(),
            empty,
            memo: Vec::new(),
        })
    }

    fn constant(&self, at: usize) -> Result<NameId> {
        Ok(*self.theorems.get(at).ok_or("unknown theorem")?)
    }

    fn eager(&mut self, term: &Term) -> Result<ExprId> {
        let (name, info) = (NameId(0), BinderInfo::Default);
        let built = match term {
            Term::Var(index) => self.exprs.bvar(*index),
            Term::Prop => self.exprs.sort(LevelId(0)),
            Term::Theorem(at) => {
                let name = self.constant(*at)?;
                self.exprs.const_expr(name, &[])
            }
            Term::App(function, arg) => {
                let (function, arg) = (self.eager(function)?, self.eager(arg)?);
                self.exprs.app(function, arg)
            }
            Term::Lam(ty, body) => {
                let (ty, body) = (self.eager(ty)?, self.eager(body)?);
                self.exprs.lam(name, ty, body, info)
            }
            Term::Pi(ty, body) => {
                let (ty, body) = (self.eager(ty)?, self.eager(body)?);
                self.exprs.forall(name, ty, body, info)
            }
            Term::Let(ty, value, body) => {
                let (ty, value) = (self.eager(ty)?, self.eager(value)?);
                let body = self.eager(body)?;
                self.exprs.let_expr(name, ty, value, body, false)
            }
        };
        Ok(built.ok_or("arena")?)
    }

    fn export(&mut self, term: &Term, rng: &mut Rng) -> Result<ExportId> {
        if rng.below(4) != 0
            && let Some((_, known)) = self.memo.iter().find(|(known, _)| known == term)
        {
            return Ok(*known);
        }
        let node = match term {
            Term::Var(index) => ExportNode::BVar(*index),
            Term::Prop => ExportNode::Sort(LevelId(0)),
            Term::Theorem(at) => ExportNode::Const(self.constant(*at)?, self.empty),
            Term::App(function, arg) => {
                ExportNode::App(self.export(function, rng)?, self.export(arg, rng)?)
            }
            Term::Lam(ty, body) => ExportNode::Lam(self.export(ty, rng)?, self.export(body, rng)?),
            Term::Pi(ty, body) => {
                ExportNode::Forall(self.export(ty, rng)?, self.export(body, rng)?)
            }
            Term::Let(ty, value, body) => ExportNode::Let(
                self.export(ty, rng)?,
                self.export(value, rng)?,
                self.export(body, rng)?,
            ),
        };
        let mut id = self.exprs.push_export(node).ok_or("export")?;
        if rng.below(6) == 0 {
            id = self
                .exprs
                .push_export(ExportNode::Alias(id))
                .ok_or("alias")?;
        }
        self.memo.push((term.clone(), id));
        Ok(id)
    }

    fn declare(
        &mut self,
        ty: ExprId,
        value: Proof,
    ) -> Result<std::result::Result<(), KernelError>> {
        let name = format!("t{}", self.theorems.len());
        let id = self.names.intern(&name).ok_or("name")?;
        let decl = Declaration::Theorem {
            header: DeclarationHeader {
                name: name.clone(),
                level_params: Vec::new(),
                ty,
            },
            value,
            all: vec![name],
        };
        let before = Snapshot::take(&self.env, &self.names, &self.levels, &self.exprs);
        let verdict = check_and_insert_decl(
            &mut self.env,
            &mut self.names,
            &mut self.levels,
            &mut self.exprs,
            decl,
        );
        if verdict.is_ok() {
            self.theorems.push(id);
        } else {
            before.assert_unchanged(
                &self.env,
                &self.names,
                &self.levels,
                &self.exprs,
                &format!("theorem {id:?}"),
            );
        }
        Ok(verdict)
    }

    fn unfold(&mut self, at: usize) -> Result<Term> {
        let mark = self.exprs.open_scope();
        let head = self.eager(&Term::Theorem(at))?;
        let mut checker = TypeChecker::new(
            &self.env,
            &mut self.names,
            &mut self.levels,
            &mut self.exprs,
        );
        let normal = checker.whnf(head)?;
        let shown = self.show(normal);
        self.exprs.close_scope(mark).ok_or("scope")?;
        shown
    }

    fn show(&self, id: ExprId) -> Result<Term> {
        let part = |id| self.show(id).map(Box::new);
        Ok(match self.exprs.get(id).ok_or("dangling id")? {
            Expr::BVar(index) => Term::Var(index),
            Expr::Sort(LevelId(0)) => Term::Prop,
            Expr::Const { name, .. } => {
                let known = self.theorems.iter().position(|&theorem| theorem == name);
                Term::Theorem(known.ok_or("foreign constant")?)
            }
            Expr::App { fn_expr, arg_expr } => Term::App(part(fn_expr)?, part(arg_expr)?),
            Expr::Lam { ty, body, .. } => Term::Lam(part(ty)?, part(body)?),
            Expr::Forall { ty, body, .. } => Term::Pi(part(ty)?, part(body)?),
            Expr::Let { ty, val, body, .. } => Term::Let(part(ty)?, part(val)?, part(body)?),
            other => return Err(format!("unexpected node {other:?}").into()),
        })
    }
}

fn body(rng: &mut Rng, arrows: &[u32], hyps: u32, lets: u32, fuel: usize) -> Result<Term> {
    let depth = hyps.saturating_add(lets);
    let prop = Term::Var(depth);
    let choice = if fuel == 0 { 0 } else { rng.below(6) };
    let mut next = |lets| body(rng, arrows, hyps, lets, fuel.saturating_sub(1));
    Ok(match choice {
        1 | 2 if !arrows.is_empty() => {
            let at = rng.below(arrows.len());
            let mut term = Term::App(Box::new(Term::Theorem(at)), boxed(&prop));
            for _ in 0..*arrows.get(at).ok_or("arrows")? {
                let arg = body(rng, arrows, hyps, lets, fuel.saturating_sub(1))?;
                term = Term::App(Box::new(term), Box::new(arg));
            }
            term
        }
        3 => {
            let identity = Term::Lam(boxed(&prop), Box::new(Term::Var(0)));
            Term::App(Box::new(identity), Box::new(next(lets)?))
        }
        4 => {
            let value = next(lets)?;
            let inner = next(lets.saturating_add(1))?;
            Term::Let(boxed(&prop), Box::new(value), Box::new(inner))
        }
        _ => {
            let spread = usize::try_from(depth)?;
            Term::Var(u32::try_from(rng.below(spread))?)
        }
    })
}

fn statement(hyps: u32) -> Term {
    let mut ty = Term::Var(hyps);
    for depth in (0..hyps).rev() {
        ty = Term::Pi(Box::new(Term::Var(depth)), Box::new(ty));
    }
    Term::Pi(Box::new(Term::Prop), Box::new(ty))
}

fn proof(rng: &mut Rng, arrows: &[u32], hyps: u32) -> Result<Term> {
    let mut value = body(rng, arrows, hyps, 0, 3)?;
    for depth in (0..hyps).rev() {
        value = Term::Lam(Box::new(Term::Var(depth)), Box::new(value));
    }
    Ok(Term::Lam(Box::new(Term::Prop), Box::new(value)))
}

#[test]
fn deferred_proofs_match_eager_proofs() -> Result<()> {
    let mut rng = Rng(83);
    let (mut accepted, mut forged, mut unfolded) = (0_u32, 0_u32, 0_u32);
    for round in 0..ROUNDS {
        let (mut eager, mut lazy) = (Side::new()?, Side::new()?);
        let mut arrows = Vec::new();
        let mut proofs: Vec<Term> = Vec::new();
        for _ in 0..12 {
            let hyps = u32::try_from(rng.below(3))?.saturating_add(1);
            let forge = rng.below(5);
            let value = match (forge, proofs.as_slice()) {
                (0, _) => Term::Lam(Box::new(Term::Prop), Box::new(Term::Var(0))),
                (1, [.., last]) => last.clone(),
                _ => proof(&mut rng, &arrows, hyps)?,
            };
            let ty = statement(hyps);
            let ready = (eager.eager(&ty)?, eager.eager(&value)?);
            let expected = eager.declare(ready.0, Proof::Term(ready.1))?;
            let exported = (lazy.export(&ty, &mut rng)?, lazy.export(&value, &mut rng)?);
            let ty = lazy.exprs.resolve_export(exported.0).ok_or("type")?;
            let actual = lazy.declare(ty, Proof::Export(exported.1))?;
            lazy.exprs.settle_exports();
            assert_eq!(actual.is_ok(), expected.is_ok(), "round={round} {value:?}");
            if expected.is_ok() {
                arrows.push(hyps);
                proofs.push(value);
                accepted = accepted.saturating_add(1);
            } else {
                forged = forged.saturating_add(1);
            }
            if !proofs.is_empty() {
                let at = rng.below(proofs.len());
                let shown = lazy.unfold(at)?;
                assert_eq!(shown, eager.unfold(at)?, "round={round}");
                assert_eq!(Some(&shown), proofs.get(at), "round={round}");
                unfolded = unfolded.saturating_add(1);
            }
        }
    }
    assert!(accepted > 1_000 && forged > 400 && unfolded > 2_000);
    Ok(())
}
