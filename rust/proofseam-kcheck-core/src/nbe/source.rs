use super::Fail;
use super::table::{hash2, index, pair};
use super::term::{APP, Node, TermId, Terms};
use crate::expr::ExprId;
use crate::level::{LevelArena, LevelId, NameId};
use crate::nat::Nat;

const fn id(term: TermId) -> ExprId {
    ExprId(term.0)
}

const fn term(expr: ExprId) -> TermId {
    TermId(expr.0)
}

impl Terms {
    #[must_use]
    pub fn source(max_export: u32, max_scratch: u32, levels: &LevelArena) -> Option<Self> {
        let mut terms = Self::new(max_export, max_scratch, true);
        terms.base(levels, Node::Sort(levels.zero())).ok()?;
        Some(terms)
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        self.base_len()
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.base_len() == 0
    }

    #[must_use]
    pub const fn is_full(&self) -> bool {
        self.base_len() >= self.capacity()
    }

    #[must_use]
    pub fn is_closed(&self, expr: ExprId) -> bool {
        self.owns(term(expr)) && self.get(term(expr)).closed()
    }

    pub(super) fn owns(&self, at: TermId) -> bool {
        at.is_base() && index(at.0) < self.base_len()
    }

    fn keep(&mut self, node: Node) -> Option<ExprId> {
        let known = match node {
            Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => self.owns(a) && self.owns(b),
            Node::Let(a, b, c) => self.owns(a) && self.owns(b) && self.owns(c),
            Node::Proj { value, .. } => self.owns(value),
            _ => true,
        };
        if !known {
            return None;
        }
        self.keep_with(node, |terms| terms.shape(node))
    }

    fn keep_with(
        &mut self,
        node: Node,
        describe: impl FnOnce(&mut Self) -> Result<super::term::Term, Fail>,
    ) -> Option<ExprId> {
        self.base_with(node, describe).ok().map(id)
    }

    pub fn bvar(&mut self, idx: u32) -> Option<ExprId> {
        self.keep(Node::BVar(idx))
    }

    pub fn sort(&mut self, levels: &LevelArena, level: LevelId) -> Option<ExprId> {
        self.base(levels, Node::Sort(level)).ok().map(id)
    }

    pub fn const_expr(
        &mut self,
        levels: &LevelArena,
        name: NameId,
        args: &[LevelId],
    ) -> Option<ExprId> {
        let args = self.level_list(args).ok()?;
        self.base(levels, Node::Const { name, levels: args })
            .ok()
            .map(id)
    }

    #[inline]
    pub fn application(&mut self, function: ExprId, arg: ExprId) -> Option<ExprId> {
        let (f, x) = (term(function), term(arg));
        let hash = hash2(pair(f.0, x.0), APP);
        if let Some(known) = self.find_base_app(hash, f, x) {
            return Some(ExprId(known));
        }
        self.keep(Node::App(f, x))
    }

    pub fn lam(&mut self, ty: ExprId, body: ExprId) -> Option<ExprId> {
        self.keep(Node::Lam(term(ty), term(body)))
    }

    pub fn forall(&mut self, ty: ExprId, body: ExprId) -> Option<ExprId> {
        self.keep(Node::Pi(term(ty), term(body)))
    }

    pub fn let_expr(&mut self, ty: ExprId, value: ExprId, body: ExprId) -> Option<ExprId> {
        self.keep(Node::Let(term(ty), term(value), term(body)))
    }

    pub fn proj(&mut self, name: NameId, idx: u32, value: ExprId) -> Option<ExprId> {
        self.keep(Node::Proj {
            name,
            idx,
            value: term(value),
        })
    }

    pub fn nat_lit(&mut self, value: Nat) -> Option<ExprId> {
        let value = self.base_nat(value).ok()?;
        self.keep(Node::Nat(value))
    }

    pub fn str_lit(&mut self, text: &str) -> Option<ExprId> {
        let text = self.string(text).ok()?;
        self.keep(Node::Str(text))
    }

    pub fn bytes_lit(&mut self, hex: &str) -> Option<ExprId> {
        if !crate::expr::is_byte_hex(hex) {
            return None;
        }
        let text = self.string(hex).ok()?;
        self.keep(Node::Bytes(text))
    }
}
