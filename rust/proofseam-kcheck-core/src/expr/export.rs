use alloc::vec::Vec;

use super::{BinderInfo, ConstArgsId, Expr, ExprArena, ExprId, Literal, index_of};
use crate::level::{LevelId, NameId};

const UNSEEN: u32 = u32::MAX;
const SEEN: u32 = UNSEEN - 1;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ExportId(pub(crate) u32);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Proof {
    Term(ExprId),
    Export(ExportId),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExportNode {
    BVar(u32),
    Sort(LevelId),
    Const(NameId, ConstArgsId),
    App(ExportId, ExportId),
    Lam(ExportId, ExportId),
    Forall(ExportId, ExportId),
    Let(ExportId, ExportId, ExportId),
    Lit(Literal),
    Proj(NameId, u32, ExportId),
    Alias(ExportId),
}

const _: () = assert!(core::mem::size_of::<ExportNode>() <= 16);

impl ExportNode {
    const fn children(self) -> [Option<ExportId>; 3] {
        match self {
            Self::BVar(_) | Self::Sort(_) | Self::Const(..) | Self::Lit(_) => [None; 3],
            Self::App(a, b) | Self::Lam(a, b) | Self::Forall(a, b) => [Some(a), Some(b), None],
            Self::Let(a, b, c) => [Some(a), Some(b), Some(c)],
            Self::Proj(_, _, a) | Self::Alias(a) => [Some(a), None, None],
        }
    }
}

#[derive(Clone, Debug)]
struct Record {
    node: ExportNode,
    loose: u32,
    state: u32,
}

#[derive(Clone, Debug, Default)]
pub struct ExportStore {
    records: Vec<Record>,
    settled: usize,
    session: Vec<ExportId>,
    demanded: Vec<ExportId>,
}

impl ExportStore {
    fn get(&self, id: ExportId) -> Option<&Record> {
        self.records.get(index_of(id.0)?)
    }

    fn loose(&self, id: ExportId) -> Option<u32> {
        self.get(id).map(|record| record.loose)
    }

    #[inline]
    fn binder_loose(&self, ty: ExportId, body: ExportId) -> Option<u32> {
        let body = self.loose(body)?;
        let bound = if body == u32::MAX {
            body
        } else {
            body.saturating_sub(1)
        };
        Some(self.loose(ty)?.max(bound))
    }

    fn state(&self, id: ExportId) -> Option<u32> {
        self.get(id).map(|record| record.state)
    }

    fn set_state(&mut self, id: ExportId, state: u32) -> Option<()> {
        self.records.get_mut(index_of(id.0)?)?.state = state;
        Some(())
    }

    fn term(&self, id: ExportId) -> Option<ExprId> {
        self.state(id).filter(|&term| term < SEEN).map(ExprId)
    }

    fn push_blocked(&self, node: ExportNode, stack: &mut Vec<ExportId>) -> bool {
        let before = stack.len();
        for child in node.children().into_iter().flatten() {
            if self.term(child).is_none() {
                stack.push(child);
            }
        }
        stack.len() != before
    }

    pub(super) fn commit_session(&mut self) {
        self.session.clear();
        self.demanded.clear();
    }

    pub(super) fn end_session(&mut self, base: usize) -> Option<()> {
        while let Some(id) = self.session.pop() {
            if index_of(self.state(id)?)? >= base {
                self.set_state(id, SEEN)?;
            }
        }
        Some(())
    }
}

impl ExprArena {
    #[must_use]
    pub const fn export_len(&self) -> usize {
        self.export.records.len()
    }

    #[must_use]
    pub fn export_id(&self, index: usize) -> Option<ExportId> {
        let id = u32::try_from(index).ok()?;
        (index < self.export_len()).then_some(ExportId(id))
    }

    #[must_use]
    pub fn export_is_closed(&self, id: ExportId) -> bool {
        self.export.loose(id) == Some(0)
    }

    #[inline]
    pub fn push_app(&mut self, function: ExportId, arg: ExportId) -> Option<ExportId> {
        let loose = self.export.loose(function)?.max(self.export.loose(arg)?);
        self.push_record(ExportNode::App(function, arg), loose)
    }

    #[inline]
    pub fn push_lam(&mut self, ty: ExportId, body: ExportId) -> Option<ExportId> {
        let loose = self.export.binder_loose(ty, body)?;
        self.push_record(ExportNode::Lam(ty, body), loose)
    }

    #[inline]
    pub fn push_forall(&mut self, ty: ExportId, body: ExportId) -> Option<ExportId> {
        let loose = self.export.binder_loose(ty, body)?;
        self.push_record(ExportNode::Forall(ty, body), loose)
    }

    pub fn push_export(&mut self, node: ExportNode) -> Option<ExportId> {
        let store = &self.export;
        let loose = match node {
            ExportNode::App(function, arg) => return self.push_app(function, arg),
            ExportNode::Lam(ty, body) => return self.push_lam(ty, body),
            ExportNode::Forall(ty, body) => return self.push_forall(ty, body),
            ExportNode::BVar(idx) => idx.saturating_add(1),
            ExportNode::Sort(_) => 0,
            ExportNode::Const(_, levels) => {
                self.get_levels(levels)?;
                0
            }
            ExportNode::Lit(literal) => {
                match literal {
                    Literal::Nat(id) => self.get_nat_lit(id).map(|_| ())?,
                    Literal::Str(id) | Literal::Bytes(id) => self.get_str_lit(id).map(|_| ())?,
                }
                0
            }
            ExportNode::Let(ty, val, body) => store.loose(val)?.max(store.binder_loose(ty, body)?),
            ExportNode::Proj(_, _, inner) | ExportNode::Alias(inner) => store.loose(inner)?,
        };
        self.push_record(node, loose)
    }

    #[inline]
    fn push_record(&mut self, node: ExportNode, loose: u32) -> Option<ExportId> {
        let id = u32::try_from(self.export.records.len()).ok()?;
        if self.scope.is_some() || id.checked_add(1)? > self.max_nodes {
            return None;
        }
        self.export.records.push(Record {
            node,
            loose,
            state: UNSEEN,
        });
        Some(ExportId(id))
    }

    #[inline]
    fn intern_export(&mut self, node: ExportNode) -> Option<ExprId> {
        let name = NameId(0);
        let binder_info = BinderInfo::Default;
        let term = |id| self.export.term(id);
        let expr = match node {
            ExportNode::BVar(idx) => Expr::BVar(idx),
            ExportNode::Sort(level) => Expr::Sort(level),
            ExportNode::Const(name, levels) => Expr::Const { name, levels },
            ExportNode::App(function, arg) => Expr::App {
                fn_expr: term(function)?,
                arg_expr: term(arg)?,
            },
            ExportNode::Lam(ty, body) => Expr::Lam {
                name,
                ty: term(ty)?,
                body: term(body)?,
                binder_info,
            },
            ExportNode::Forall(ty, body) => Expr::Forall {
                name,
                ty: term(ty)?,
                body: term(body)?,
                binder_info,
            },
            ExportNode::Let(ty, val, body) => Expr::Let {
                name,
                ty: term(ty)?,
                val: term(val)?,
                body: term(body)?,
                non_dep: false,
            },
            ExportNode::Lit(literal) => Expr::Lit(literal),
            ExportNode::Proj(type_name, idx, inner) => Expr::Proj {
                type_name,
                idx,
                struct_expr: term(inner)?,
            },
            ExportNode::Alias(inner) => return term(inner),
        };
        self.intern_expr(expr)
    }

    fn decode(&mut self, id: ExportId) -> Option<()> {
        let record = self.export.get(id)?;
        let (node, state) = (record.node, record.state);
        if state < SEEN {
            return Some(());
        }
        let term = self.intern_export(node)?;
        if term.0 >= SEEN {
            return None;
        }
        self.export.set_state(id, term.0)?;
        if self.scope.is_some() {
            self.export.session.push(id);
            if state == SEEN {
                self.export.demanded.push(id);
            }
        }
        Some(())
    }

    pub fn resolve_export(&mut self, root: ExportId) -> Option<ExprId> {
        if let Some(term) = self.export.term(root) {
            return Some(term);
        }
        let mut stack = Vec::from([root]);
        while let Some(&id) = stack.last() {
            if self.export.term(id).is_none() {
                let node = self.export.get(id)?.node;
                if self.export.push_blocked(node, &mut stack) {
                    continue;
                }
                self.decode(id)?;
            }
            stack.pop();
        }
        self.export.term(root)
    }

    pub fn resolve_body(&mut self, root: ExportId) -> Option<ExprId> {
        let end = index_of(root.0)?.checked_add(1)?;
        for index in self.export.settled..end {
            let id = ExportId(u32::try_from(index).ok()?);
            if self.decode(id).is_none() {
                self.resolve_export(id)?;
            }
        }
        self.export.settled = self.export.settled.max(end);
        self.resolve_export(root)
    }

    pub const fn settle_exports(&mut self) {
        self.export.settled = self.export.records.len();
    }

    pub(crate) fn proof_term(&mut self, proof: Proof) -> Option<ExprId> {
        match proof {
            Proof::Term(term) => Some(term),
            Proof::Export(id) => self.resolve_body(id),
        }
    }

    pub(crate) fn keep_demanded(&mut self) -> Option<()> {
        while let Some(id) = self.export.demanded.pop() {
            self.resolve_export(id)?;
        }
        Some(())
    }
}
