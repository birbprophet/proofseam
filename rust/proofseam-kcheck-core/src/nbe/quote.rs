use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use super::heap::Clos;
use super::term::{Node, TermId};
use super::{Core, Fail, Mode, Res, Word};
use crate::level::{LevelId, NameId};

const SMALL: u32 = 12;

type Map = BTreeMap<(TermId, u32), TermId>;

impl Core {
    pub(super) fn local_term(&self, id: u32) -> Res<TermId> {
        Ok(self.heap.local(id).ok_or(Fail::Invalid)?.term)
    }

    pub(super) fn quote(&mut self, at: Clos) -> Res<TermId> {
        if let Some(id) = at.as_local() {
            return self.local_term(id);
        }
        self.quote_at(at.term, at.env, 0)
    }

    pub(super) fn solid(&mut self, at: Clos) -> Res<Clos> {
        if at.env == 0 || at.as_local().is_some() {
            return Ok(at);
        }
        let key = at.key();
        if let Some(known) = self.caches.quote.get(key, 0) {
            return self.heap.close(TermId(known), 0);
        }
        let term = self.quote(at)?;
        self.caches.quote.set(key, 0, term.0);
        self.heap.close(term, 0)
    }

    pub(super) fn settle(&mut self, at: Clos) -> Res<Clos> {
        if at.as_local().is_none() && self.heap.terms.get(at.term).has_binder() {
            return Ok(at);
        }
        self.solid(at)
    }

    #[inline]
    fn quote_at(&mut self, term: TermId, env: u32, depth: u32) -> Res<TermId> {
        let info = self.heap.terms.get(term);
        if !info.reaches(depth) && !info.delayed() && (env == 0 || info.params() == 0) {
            return Ok(term);
        }
        if let Node::BVar(idx) = info.node {
            let Some(outer) = idx.checked_sub(depth) else {
                return Ok(term);
            };
            let entry = self.heap.lookup(env, outer)?;
            if let Some(id) = entry.as_local() {
                return self.local_term(id);
            }
            if entry.env == 0 && self.heap.terms.get(entry.term).solid() {
                return Ok(entry.term);
            }
            return Ok(self.solid(entry)?.term);
        }
        self.quote_open(term, env, depth)
    }

    #[inline(never)]
    fn quote_open(&mut self, term: TermId, env: u32, depth: u32) -> Res<TermId> {
        let info = *self.heap.terms.get(term);
        if !info.reaches(depth) && !info.delayed() && self.heap.root_of(env) == 0 {
            return Ok(term);
        }
        if info.size() <= SMALL {
            self.tick()?;
            return self.quote_node(term, env, depth);
        }
        let key = Clos { term, env }.key();
        if let Some(known) = self.caches.quote.get(key, u64::from(depth)) {
            return Ok(TermId(known));
        }
        self.tick()?;
        self.enter()?;
        let result = self.quote_node(term, env, depth);
        self.leave();
        let result = result?;
        self.caches.quote.set(key, u64::from(depth), result.0);
        Ok(result)
    }

    fn quote_node(&mut self, term: TermId, env: u32, depth: u32) -> Res<TermId> {
        let next = depth.checked_add(1).ok_or(Fail::Nodes)?;
        let node = match self.node(term) {
            Node::Sort(level) => Node::Sort(self.level_at(level, env)?),
            Node::Const { name, levels } => Node::Const {
                name,
                levels: self.list_at(levels, env)?,
            },
            Node::App(f, x) => {
                let f = self.quote_at(f, env, depth)?;
                let x = self.quote_at(x, env, depth)?;
                return self.heap.terms.app(f, x);
            }
            Node::Proj { name, idx, value } => Node::Proj {
                name,
                idx,
                value: self.quote_at(value, env, depth)?,
            },
            Node::TypeOf(inner) => {
                if depth != 0 {
                    return Err(Fail::Invalid);
                }
                let subject = self.heap.close(inner, env)?;
                let ty = self.infer(subject, false)?;
                return self.quote(ty);
            }
            Node::Lam(ty, body) | Node::Pi(ty, body)
                if depth == 0 && self.heap.terms.get(term).delayed() =>
            {
                let domain = self.heap.close(ty, env)?;
                let level = self
                    .heap
                    .level(Clos { term, env })
                    .max(self.heap.level(domain));
                let id = self.new_local(level, domain)?;
                let inner = self.bind(env, body, Clos::local(id))?;
                let inner = self.heap.close(body, inner)?;
                let inner = self.quote(inner)?;
                let body = self.abstracted(inner, &[id])?;
                let ty = self.quote(domain)?;
                if matches!(self.node(term), Node::Lam(..)) {
                    Node::Lam(ty, body)
                } else {
                    Node::Pi(ty, body)
                }
            }
            Node::Lam(ty, body) => Node::Lam(
                self.quote_at(ty, env, depth)?,
                self.quote_at(body, env, next)?,
            ),
            Node::Pi(ty, body) => Node::Pi(
                self.quote_at(ty, env, depth)?,
                self.quote_at(body, env, next)?,
            ),
            Node::Let(ty, value, body) => Node::Let(
                self.quote_at(ty, env, depth)?,
                self.quote_at(value, env, depth)?,
                self.quote_at(body, env, next)?,
            ),
            Node::BVar(_) | Node::FVar { .. } | Node::Nat(_) | Node::Str(_) | Node::Bytes(_) => {
                return Ok(term);
            }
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
        if let Some(&known) = memo.get(&(term, depth)) {
            return Ok(known);
        }
        self.tick()?;
        self.enter()?;
        let next = depth.checked_add(1).ok_or(Fail::Nodes)?;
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
            Node::TypeOf(_) => return Err(Fail::Invalid),
            node => node,
        };
        self.leave();
        let result = self.make(node)?;
        memo.insert((term, depth), result);
        Ok(result)
    }

    pub(super) fn open_term(&self, term: TermId) -> Res<Clos> {
        self.heap.close(term, 0)
    }

    pub(super) fn reduce(&mut self, term: TermId) -> Res<TermId> {
        let at = self.open_term(term)?;
        let value = self.whnf(at, Mode::Full)?;
        self.quote(value)
    }

    pub(super) fn type_of(&mut self, term: TermId, check: bool) -> Res<TermId> {
        let at = self.open_term(term)?;
        let ty = self.infer(at, check)?;
        self.quote(ty)
    }

    pub(super) fn sort_term(&mut self, term: TermId) -> Res<LevelId> {
        let at = self.open_term(term)?;
        self.sort_of(at, true)
    }

    pub(super) fn equal(&mut self, a: TermId, b: TermId) -> Res<bool> {
        let left = self.open_term(a)?;
        let right = self.open_term(b)?;
        self.conv(left, right)
    }

    pub(super) fn instantiated(&mut self, body: TermId, value: TermId) -> Res<TermId> {
        let entry = self.open_term(value)?;
        let env = self.bind(0, body, entry)?;
        let at = self.heap.close(body, env)?;
        self.quote(at)
    }

    pub(super) fn var(&mut self, ty: TermId) -> Res<TermId> {
        let ty = self.open_term(ty)?;
        let level = self.heap.level(ty).max(self.fresh_level);
        let id = self.new_local(level, ty)?;
        self.fresh_level = level.checked_add(1).ok_or(Fail::Nodes)?;
        self.local_term(id)
    }

    pub(super) fn var_type(&mut self, var: TermId) -> Res<TermId> {
        let Node::FVar { id, .. } = self.node(var) else {
            return Err(Fail::Invalid);
        };
        let ty = self.heap.local(id).ok_or(Fail::Invalid)?.ty;
        self.quote(ty)
    }

    pub(super) fn bound(&mut self, vars: &[TermId], body: TermId, lambda: bool) -> Res<TermId> {
        let mut ids = Vec::with_capacity(vars.len());
        for &var in vars {
            let Node::FVar { id, .. } = self.node(var) else {
                return Err(Fail::Invalid);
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
