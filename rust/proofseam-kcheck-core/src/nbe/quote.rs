use alloc::vec::Vec;

use super::fail::{Fail, Res};
use super::state::{Core, Mode, Side, Word};
use super::table::{Memo, pair, split};
use super::term::{Node, TermId};
use super::value::{Cell, Val};
use crate::level::{LevelId, NameId};

const MAP_LIMIT: usize = 1 << 20;

struct Map(Memo);

impl Map {
    const fn new() -> Self {
        Self(Memo::new(MAP_LIMIT, true))
    }

    #[inline]
    fn find(&self, term: TermId, place: u32) -> Option<TermId> {
        let known = self.0.get(pair(place, term.0))?;
        Some(TermId(split(known).1))
    }

    #[inline]
    fn note(&mut self, term: TermId, place: u32, result: TermId) {
        self.0.set(pair(place, term.0), pair(0, result.0));
    }
}

impl Core {
    pub(super) fn local_term(&mut self, at: Val) -> Res<TermId> {
        let level = self.heap.level(at);
        self.make(Node::FVar { id: at.0, level })
    }

    pub(super) fn quote(&mut self, at: Val) -> Res<TermId> {
        let known = self.caches.get(Side::Quote, at);
        if known != Val::NONE {
            return Ok(TermId(known.0));
        }
        self.tick()?;
        self.enter()?;
        let vars = self.heap.vars_len();
        let result = self.quote_cell(at)?;
        self.heap.vars.truncate(vars);
        self.leave();
        self.caches.set(Side::Quote, at, Val(result.0));
        Ok(result)
    }

    fn quote_cell(&mut self, at: Val) -> Res<TermId> {
        let node = match self.heap.cell(at) {
            Cell::App(f, a) => {
                let f = self.quote(f)?;
                let a = self.quote(a)?;
                return self.heap.terms.app(f, a);
            }
            Cell::Const { name, levels } => Node::Const { name, levels },
            Cell::Sort(level) => Node::Sort(level),
            Cell::Local { .. } => return self.local_term(at),
            Cell::Nat(id) => Node::Nat(id),
            Cell::Str(id) => Node::Str(id),
            Cell::Bytes(id) => Node::Bytes(id),
            Cell::Proj { name, idx, value } => Node::Proj {
                name,
                idx,
                value: self.quote(value)?,
            },
            cell @ (Cell::Lam { .. } | Cell::Pi { .. } | Cell::PiOf(_)) => {
                let domain = self.domain(at)?;
                let local = self.open_with(&[at], domain)?;
                let body = self.codomain(at, local)?;
                let body = self.quote(body)?;
                let body = self.abstracted(body, &[local.0])?;
                let ty = self.quote(domain)?;
                if matches!(cell, Cell::Lam { .. }) {
                    Node::Lam(ty, body)
                } else {
                    Node::Pi(ty, body)
                }
            }
            Cell::Thunk { .. } | Cell::Void => return Err(Fail::Invalid.into()),
        };
        self.make(node)
    }

    pub(super) fn abstracted(&mut self, term: TermId, locals: &[u32]) -> Res<TermId> {
        self.abstract_at(term, locals, 0, &mut Map::new())
    }

    fn abstract_at(
        &mut self,
        term: TermId,
        locals: &[u32],
        depth: u32,
        memo: &mut Map,
    ) -> Res<TermId> {
        if !self.heap.terms.get(term).has_local() {
            return Ok(term);
        }
        let next = depth.checked_add(1).ok_or(Fail::Nodes)?;
        if let Some(known) = memo.find(term, next) {
            return Ok(known);
        }
        self.tick()?;
        self.enter()?;
        let node = match self.node(term) {
            Node::FVar { id, .. } => match locals.iter().rev().position(|&l| l == id) {
                Some(at) => {
                    let at = u32::try_from(at).map_err(|_| Fail::Nodes)?;
                    Node::BVar(depth.checked_add(at).ok_or(Fail::Nodes)?)
                }
                None => self.node(term),
            },
            Node::App(f, x) => Node::App(
                self.abstract_at(f, locals, depth, memo)?,
                self.abstract_at(x, locals, depth, memo)?,
            ),
            Node::Proj { name, idx, value } => Node::Proj {
                name,
                idx,
                value: self.abstract_at(value, locals, depth, memo)?,
            },
            Node::Lam(ty, body) => Node::Lam(
                self.abstract_at(ty, locals, depth, memo)?,
                self.abstract_at(body, locals, next, memo)?,
            ),
            Node::Pi(ty, body) => Node::Pi(
                self.abstract_at(ty, locals, depth, memo)?,
                self.abstract_at(body, locals, next, memo)?,
            ),
            Node::Let(ty, value, body) => Node::Let(
                self.abstract_at(ty, locals, depth, memo)?,
                self.abstract_at(value, locals, depth, memo)?,
                self.abstract_at(body, locals, next, memo)?,
            ),
            node => node,
        };
        self.leave();
        let result = self.make(node)?;
        memo.note(term, next, result);
        Ok(result)
    }

    pub(super) fn open_term(&mut self, term: TermId) -> Res<Val> {
        let scope = self.heap.scope(0)?;
        self.eval(term, &scope)
    }

    pub(super) fn reduce(&mut self, term: TermId) -> Res<TermId> {
        if matches!(
            self.node(term),
            Node::Pi(..) | Node::Lam(..) | Node::Sort(_)
        ) {
            return Ok(term);
        }
        let at = self.open_term(term)?;
        let value = self.whnf(at, Mode::Full)?;
        self.quote(value)
    }

    pub(super) fn type_of(&mut self, term: TermId) -> Res<TermId> {
        let scope = self.heap.scope(0)?;
        let ty = self.check(term, &scope, false)?.ty;
        self.quote(ty)
    }

    pub(super) fn imported(&mut self, term: TermId) -> Res<TermId> {
        self.import_at(term, &mut Map::new())
    }

    fn import_at(&mut self, term: TermId, memo: &mut Map) -> Res<TermId> {
        if !term.is_base() {
            return Ok(term);
        }
        if let Some(known) = memo.find(term, 1) {
            return Ok(known);
        }
        self.tick()?;
        self.enter()?;
        let node = match self.node(term) {
            Node::App(a, b) => Node::App(self.import_at(a, memo)?, self.import_at(b, memo)?),
            Node::Lam(a, b) => Node::Lam(self.import_at(a, memo)?, self.import_at(b, memo)?),
            Node::Pi(a, b) => Node::Pi(self.import_at(a, memo)?, self.import_at(b, memo)?),
            Node::Let(a, b, c) => Node::Let(
                self.import_at(a, memo)?,
                self.import_at(b, memo)?,
                self.import_at(c, memo)?,
            ),
            Node::Proj { name, idx, value } => Node::Proj {
                name,
                idx,
                value: self.import_at(value, memo)?,
            },
            node => node,
        };
        self.leave();
        let result = self.make(node)?;
        memo.note(term, 1, result);
        Ok(result)
    }

    pub(super) fn declared_type(&mut self, term: TermId) -> Res<TermId> {
        let (head, args) = self.unwind(term);
        let Node::Const { name, levels } = self.node(head) else {
            return Err(Fail::Invalid.into());
        };
        let root = self.const_root(name, levels)?;
        let ty = self.constant(name).ok_or(Fail::Unknown(name))?.ty;
        let ty = self.imported(ty)?;
        let mut ty = self.instantiate_at(ty, None, root, 0, &mut Map::new())?;
        for arg in args {
            ty = self.reduce(ty)?;
            let Node::Pi(_, body) = self.node(ty) else {
                return Err(Fail::Invalid.into());
            };
            ty = self.instantiated(body, arg)?;
        }
        Ok(ty)
    }

    pub(super) fn sort_term(&mut self, term: TermId) -> Res<LevelId> {
        let scope = self.heap.scope(0)?;
        Ok(self.check_sort(term, &scope, false)?.0)
    }

    pub(super) fn equal(&mut self, a: TermId, b: TermId) -> Res<bool> {
        let left = self.open_term(a)?;
        let right = self.open_term(b)?;
        self.conv(left, right)
    }

    pub(super) fn instantiated(&mut self, body: TermId, value: TermId) -> Res<TermId> {
        if !self.heap.terms.get(value).closed() {
            return Err(Fail::Loose.into());
        }
        self.instantiate_at(body, Some(value), 0, 0, &mut Map::new())
    }

    fn instantiate_at(
        &mut self,
        term: TermId,
        value: Option<TermId>,
        root: u32,
        depth: u32,
        memo: &mut Map,
    ) -> Res<TermId> {
        let info = *self.heap.terms.get(term);
        if (value.is_none() || info.range() <= depth) && (root == 0 || info.params() == 0) {
            return Ok(term);
        }
        let next = depth.checked_add(1).ok_or(Fail::Nodes)?;
        if let Some(known) = memo.find(term, next) {
            return Ok(known);
        }
        self.tick()?;
        self.enter()?;
        let mut at =
            |core: &mut Self, term, depth| core.instantiate_at(term, value, root, depth, memo);
        let node = match info.node {
            Node::BVar(idx) if idx < depth => info.node,
            Node::BVar(idx) if idx == depth => {
                self.leave();
                return value.ok_or_else(|| Fail::Invalid.into());
            }
            Node::BVar(idx) => Node::BVar(idx.checked_sub(1).ok_or(Fail::Invalid)?),
            Node::App(f, x) => Node::App(at(self, f, depth)?, at(self, x, depth)?),
            Node::Proj { name, idx, value } => Node::Proj {
                name,
                idx,
                value: at(self, value, depth)?,
            },
            Node::Lam(ty, body) => Node::Lam(at(self, ty, depth)?, at(self, body, next)?),
            Node::Pi(ty, body) => Node::Pi(at(self, ty, depth)?, at(self, body, next)?),
            Node::Let(ty, bound, body) => Node::Let(
                at(self, ty, depth)?,
                at(self, bound, depth)?,
                at(self, body, next)?,
            ),
            Node::Sort(level) => Node::Sort(self.level_at(level, root)?),
            Node::Const { name, levels } => Node::Const {
                name,
                levels: self.list_at(levels, root)?,
            },
            node => node,
        };
        self.leave();
        let result = self.make(node)?;
        memo.note(term, next, result);
        Ok(result)
    }

    pub(super) fn var(&mut self, ty: TermId) -> Res<TermId> {
        let written = ty;
        let ty = self.open_term(ty)?;
        let level = self.heap.level(ty).max(self.fresh_level);
        let local = self.heap.local(level, ty)?;
        self.var_types.insert(local.0, written);
        self.fresh_level = level.checked_add(1).ok_or(Fail::Nodes)?;
        self.local_term(local)
    }

    pub(super) fn var_type(&self, var: TermId) -> Res<TermId> {
        let Node::FVar { id, .. } = self.node(var) else {
            return Err(Fail::Invalid.into());
        };
        self.var_types
            .get(&id)
            .copied()
            .ok_or_else(|| Fail::Invalid.into())
    }

    pub(super) fn bound(&mut self, vars: &[TermId], body: TermId, lambda: bool) -> Res<TermId> {
        let mut ids = Vec::with_capacity(vars.len());
        for &var in vars {
            let Node::FVar { id, .. } = self.node(var) else {
                return Err(Fail::Invalid.into());
            };
            ids.push(id);
        }
        let mut body = self.abstracted(body, &ids)?;
        for &var in vars.iter().rev() {
            ids.pop();
            let ty = self.var_type(var)?;
            let ty = self.abstracted(ty, &ids)?;
            body = self.make(if lambda {
                Node::Lam(ty, body)
            } else {
                Node::Pi(ty, body)
            })?;
        }
        Ok(body)
    }

    pub(super) fn app(&mut self, f: TermId, x: TermId) -> Res<TermId> {
        self.heap.terms.app(f, x)
    }

    pub(super) fn apps(&mut self, mut head: TermId, args: &[TermId]) -> Res<TermId> {
        for &arg in args {
            head = self.app(head, arg)?;
        }
        Ok(head)
    }

    pub(super) fn con(&mut self, name: NameId, levels: &[LevelId]) -> Res<TermId> {
        let levels = self.heap.terms.level_list(levels)?;
        self.make(Node::Const { name, levels })
    }

    pub(super) fn word_app(&mut self, word: Word, args: &[TermId]) -> Res<TermId> {
        let head = self.con(self.word(word), &[])?;
        self.apps(head, args)
    }

    pub(super) fn unwind(&self, mut term: TermId) -> (TermId, Vec<TermId>) {
        let mut args = Vec::new();
        while let Node::App(f, x) = self.node(term) {
            args.push(x);
            term = f;
        }
        args.reverse();
        (term, args)
    }
}
