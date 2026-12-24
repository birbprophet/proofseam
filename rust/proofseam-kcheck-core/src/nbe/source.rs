use alloc::vec::Vec;

use super::table::index;
use super::term::{Node, Term, TermId, Terms};
use crate::expr::{ConstArgsId, ExportId, ExportNode, ExprId, LitId, Literal};
use crate::level::{LevelArena, LevelId};
use crate::nat::Nat;

#[derive(Clone, Copy, Debug)]
pub struct Binding {
    pub is_forall: bool,
    pub ty: u32,
    pub body: u32,
}

pub trait Records {
    fn application(&mut self, at: usize) -> Option<(u32, u32)>;
    fn binding(&mut self, at: usize) -> Option<Binding>;
}

impl Terms {
    #[must_use]
    pub fn source(max_export: u32, max_scratch: u32) -> Self {
        Self::new(max_export, max_scratch, true)
    }

    pub(super) fn owns(&self, at: TermId) -> bool {
        at.is_base() && index(at.0) < self.base_len()
    }

    #[must_use]
    pub const fn export_len(&self) -> usize {
        self.exported_len()
    }

    #[must_use]
    #[inline]
    pub fn export_id(&self, at: usize) -> Option<ExportId> {
        let id = u32::try_from(at).ok()?;
        (at < self.export_len()).then_some(ExportId(id))
    }

    #[must_use]
    pub fn resolve_export(&self, id: ExportId) -> Option<ExprId> {
        self.exported(id.0).map(|term| ExprId(term.0))
    }

    #[must_use]
    pub fn export_is_closed(&self, id: ExportId) -> bool {
        self.exported(id.0).is_some_and(|at| self.get(at).closed())
    }

    #[inline]
    fn export(&mut self, term: Term) -> Option<ExportId> {
        if self.export_len() >= self.capacity() {
            return None;
        }
        let id = u32::try_from(self.export_len()).ok()?;
        self.append(term).ok()?;
        Some(ExportId(id))
    }

    fn keep(&mut self, node: Node) -> Option<ExportId> {
        let known = match node {
            Node::App(a, b) | Node::Lam(a, b) | Node::Pi(a, b) => self.refer(a) && self.refer(b),
            Node::Let(a, b, c) => self.refer(a) && self.refer(b) && self.refer(c),
            Node::Proj { value, .. } => self.refer(value),
            _ => true,
        };
        if !known {
            return None;
        }
        let term = self.shape(node).ok()?;
        self.export(term)
    }

    #[inline]
    pub fn push_app(&mut self, function: ExportId, arg: ExportId) -> Option<ExportId> {
        self.keep(Node::App(self.exported(function.0)?, self.exported(arg.0)?))
    }

    #[inline]
    pub fn append_run(&mut self, most: usize, records: &mut impl Records) -> Option<usize> {
        let room = self.capacity().saturating_sub(self.export_len());
        let most = most.min(room);
        if self.has_exports() {
            return self.append_mapped(most, records);
        }
        let mut base = self.lend_base();
        let count = if self.follows_copies() {
            self.append_base::<true>(&mut base, most, records)
        } else {
            self.append_base::<false>(&mut base, most, records)
        };
        self.return_base(base);
        count
    }

    fn append_base<const FOLLOW: bool>(
        &mut self,
        base: &mut Vec<Term>,
        most: usize,
        records: &mut impl Records,
    ) -> Option<usize> {
        if FOLLOW {
            self.follow_to(base)?;
        }
        for count in 0..most {
            let term = if let Some((f, x)) = records.application(base.len()) {
                self.applied::<FOLLOW>(base, f, x)
            } else if let Some(binding) = records.binding(base.len()) {
                self.bound_term::<FOLLOW>(base, binding)
            } else {
                return Some(count);
            };
            base.push(term?);
        }
        Some(most)
    }

    #[inline(never)]
    fn append_mapped(&mut self, most: usize, records: &mut impl Records) -> Option<usize> {
        for count in 0..most {
            let at = self.export_len();
            if let Some((f, x)) = records.application(at) {
                self.push_app(ExportId(f), ExportId(x))?;
            } else if let Some(found) = records.binding(at) {
                let (ty, body) = (ExportId(found.ty), ExportId(found.body));
                if found.is_forall {
                    self.push_forall(ty, body)?;
                } else {
                    self.push_lam(ty, body)?;
                }
            } else {
                return Some(count);
            }
        }
        Some(most)
    }

    pub fn push_lam(&mut self, ty: ExportId, body: ExportId) -> Option<ExportId> {
        self.keep(Node::Lam(self.exported(ty.0)?, self.exported(body.0)?))
    }

    pub fn push_forall(&mut self, ty: ExportId, body: ExportId) -> Option<ExportId> {
        self.keep(Node::Pi(self.exported(ty.0)?, self.exported(body.0)?))
    }

    pub fn push_export(&mut self, levels: &LevelArena, node: ExportNode) -> Option<ExportId> {
        let node = match node {
            ExportNode::App(function, arg) => return self.push_app(function, arg),
            ExportNode::Lam(ty, body) => return self.push_lam(ty, body),
            ExportNode::Forall(ty, body) => return self.push_forall(ty, body),
            ExportNode::Alias(inner) => {
                if self.export_len() >= self.capacity() {
                    return None;
                }
                let id = u32::try_from(self.export_len()).ok()?;
                self.alias(inner.0)?;
                return Some(ExportId(id));
            }
            ExportNode::Sort(level) => {
                let term = self.describe(levels, Node::Sort(level)).ok()?;
                return self.export(term);
            }
            ExportNode::Const(name, ConstArgsId(args)) => {
                let node = Node::Const { name, levels: args };
                let term = self.describe(levels, node).ok()?;
                return self.export(term);
            }
            ExportNode::BVar(idx) => Node::BVar(idx),
            ExportNode::Let(ty, value, body) => Node::Let(
                self.exported(ty.0)?,
                self.exported(value.0)?,
                self.exported(body.0)?,
            ),
            ExportNode::Proj(name, idx, value) => Node::Proj {
                name,
                idx,
                value: self.exported(value.0)?,
            },
            ExportNode::Lit(Literal::Nat(id)) => Node::Nat(id.0),
            ExportNode::Lit(Literal::Str(id)) => Node::Str(id.0),
            ExportNode::Lit(Literal::Bytes(id)) => Node::Bytes(id.0),
        };
        self.keep(node)
    }

    pub fn intern_levels(&mut self, args: &[LevelId]) -> Option<ConstArgsId> {
        self.level_list(args).ok().map(ConstArgsId)
    }

    pub fn intern_nat(&mut self, value: Nat) -> Option<Literal> {
        let id = self.base_nat(value).ok()?;
        Some(Literal::Nat(LitId(id)))
    }

    pub fn intern_text(&mut self, text: &str) -> Option<LitId> {
        self.string(text).ok().map(LitId)
    }
}
