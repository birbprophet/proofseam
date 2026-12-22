use std::borrow::Cow;

use proofseam_kcheck_core::expr::{BinderInfo, ExprArena, ExprId};
use proofseam_kcheck_core::level::{LevelArena, LevelId, NameId};
use proofseam_kcheck_core::limits::Limits;
use proofseam_kcheck_core::nat::Nat;
use proofseam_kcheck_core::nbe::Terms;

use super::{ANONYMOUS, Engine};

pub enum Store {
    Tree(Box<ExprArena>),
    Shared(Box<Terms>),
}

const INFO: BinderInfo = BinderInfo::Default;

impl Store {
    pub fn new(engine: Engine, limits: Limits, levels: &LevelArena) -> Self {
        let shared = match engine {
            Engine::Current => None,
            Engine::Nbe(_, export) => Terms::source(export, limits.max_nodes, levels),
        };
        shared.map_or_else(
            || Self::Tree(Box::new(ExprArena::with_max_nodes(limits.max_nodes))),
            |terms| Self::Shared(Box::new(terms)),
        )
    }

    pub fn is_full(&self) -> bool {
        match self {
            Self::Tree(exprs) => exprs.is_full(),
            Self::Shared(terms) => terms.is_full(),
        }
    }

    pub fn is_closed(&self, expr: ExprId) -> bool {
        match self {
            Self::Tree(exprs) => exprs.is_closed(expr),
            Self::Shared(terms) => terms.is_closed(expr),
        }
    }

    pub fn bvar(&mut self, idx: u32) -> Option<ExprId> {
        match self {
            Self::Tree(exprs) => exprs.bvar(idx),
            Self::Shared(terms) => terms.bvar(idx),
        }
    }

    pub fn sort(&mut self, levels: &LevelArena, level: LevelId) -> Option<ExprId> {
        match self {
            Self::Tree(exprs) => exprs.sort(level),
            Self::Shared(terms) => terms.sort(levels, level),
        }
    }

    pub fn const_expr(
        &mut self,
        levels: &LevelArena,
        name: NameId,
        args: &[LevelId],
    ) -> Option<ExprId> {
        match self {
            Self::Tree(exprs) => exprs.const_expr(name, args),
            Self::Shared(terms) => terms.const_expr(levels, name, args),
        }
    }

    #[inline]
    pub fn app(&mut self, function: ExprId, arg: ExprId) -> Option<ExprId> {
        match self {
            Self::Tree(exprs) => exprs.app(function, arg),
            Self::Shared(terms) => terms.application(function, arg),
        }
    }

    pub fn lam(&mut self, ty: ExprId, body: ExprId) -> Option<ExprId> {
        match self {
            Self::Tree(exprs) => exprs.lam(ANONYMOUS, ty, body, INFO),
            Self::Shared(terms) => terms.lam(ty, body),
        }
    }

    pub fn forall(&mut self, ty: ExprId, body: ExprId) -> Option<ExprId> {
        match self {
            Self::Tree(exprs) => exprs.forall(ANONYMOUS, ty, body, INFO),
            Self::Shared(terms) => terms.forall(ty, body),
        }
    }

    pub fn let_expr(&mut self, ty: ExprId, value: ExprId, body: ExprId) -> Option<ExprId> {
        match self {
            Self::Tree(exprs) => exprs.let_expr(ANONYMOUS, ty, value, body, false),
            Self::Shared(terms) => terms.let_expr(ty, value, body),
        }
    }

    pub fn proj(&mut self, name: NameId, idx: u32, value: ExprId) -> Option<ExprId> {
        match self {
            Self::Tree(exprs) => exprs.proj(name, idx, value),
            Self::Shared(terms) => terms.proj(name, idx, value),
        }
    }

    pub fn nat_lit(&mut self, value: Nat) -> Option<ExprId> {
        match self {
            Self::Tree(exprs) => exprs.nat_lit(value),
            Self::Shared(terms) => terms.nat_lit(value),
        }
    }

    pub fn str_lit(&mut self, text: &str) -> Option<ExprId> {
        match self {
            Self::Tree(exprs) => exprs.intern_str(Cow::Borrowed(text)),
            Self::Shared(terms) => terms.str_lit(text),
        }
    }

    pub fn bytes_lit(&mut self, hex: &str) -> Option<ExprId> {
        match self {
            Self::Tree(exprs) => exprs.bytes_lit(Cow::Borrowed(hex)),
            Self::Shared(terms) => terms.bytes_lit(hex),
        }
    }

    #[cfg(test)]
    pub fn len(&self) -> usize {
        match self {
            Self::Tree(exprs) => exprs.len(),
            Self::Shared(terms) => terms.len(),
        }
    }

    #[cfg(test)]
    pub fn get(&self, expr: ExprId) -> Option<proofseam_kcheck_core::expr::Expr> {
        match self {
            Self::Tree(exprs) => exprs.get(expr),
            Self::Shared(_) => None,
        }
    }
}
