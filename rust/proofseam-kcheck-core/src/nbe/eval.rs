mod level_dag;
mod shared;

use super::fail::{Fail, Res};
use super::recall::{Found, Key};
use super::state::{Core, Side};
use super::table::{hash_pair, index, pair, split};
use super::tally::{Event, hit};
use super::term::{Node, Term, TermId};
use super::value::{Cell, Scope, Shape, Val};
use crate::level::{LevelId, NameId};

impl Core<'_> {
    #[inline]
    pub(super) fn eval(&mut self, term: TermId, scope: &Scope) -> Res<Val> {
        let info = self.heap.terms.get(term);
        if let Node::BVar(idx) = info.node {
            return self.heap.lookup(scope, idx);
        }
        if info.closed() {
            if scope.root() == 0 || info.params() == 0 {
                let known = self.fixed.get(term);
                if known != Val::NONE {
                    return Ok(known);
                }
            }
            return self.eval_closed(term, scope);
        }
        self.eval_node(term, scope)
    }

    #[inline]
    pub(super) fn eval_branch(&mut self, term: TermId, scope: &Scope) -> Res<Val> {
        if self.heap.terms.get(term).closed() {
            self.eval_closed(term, scope)
        } else {
            self.eval_node(term, scope)
        }
    }

    fn rooted_key(&self, term: TermId, scope: &Scope) -> Option<u64> {
        (scope.root() != 0 && self.heap.terms.get(term).params() != 0)
            .then(|| pair(term.0, scope.root()))
    }

    fn store_closed(&mut self, term: TermId, key: Option<u64>, value: Val) {
        if let Some(key) = key {
            self.caches.rooted.set(key, pair(0, value.0));
        } else if self.caches.enabled(7) {
            self.fixed.set(term, value);
        }
    }

    fn eval_closed(&mut self, term: TermId, scope: &Scope) -> Res<Val> {
        let key = self.rooted_key(term, scope);
        if let Some(known) = key.and_then(|k| self.caches.rooted.get(k)) {
            return Ok(Val(split(known).1));
        }
        let value = self.eval_node(term, scope)?;
        self.store_closed(term, key, value);
        Ok(value)
    }

    fn charge_node(&mut self, term: TermId) -> Res<Node> {
        self.tick()?;
        let node = self.node(term);
        hit(match node {
            Node::App(..) => Event::EvalApp,
            Node::Lam(..) => Event::EvalLam,
            Node::Pi(..) => Event::EvalPi,
            Node::Let(..) => Event::EvalLet,
            Node::Proj { .. } => Event::EvalProj,
            _ => Event::EvalLeaf,
        });
        Ok(node)
    }

    #[inline(never)]
    fn eval_node(&mut self, term: TermId, scope: &Scope) -> Res<Val> {
        let value = match self.charge_node(term)? {
            Node::App(f, x) => return self.eval_shared_app(term, f, x, scope),
            Node::Lam(..) => self.heap.close(Shape::Lam, term, scope)?,
            Node::Pi(..) => self.heap.close(Shape::Pi, term, scope)?,
            Node::Const { name, levels } => {
                let levels = self.list_at(levels, scope.root())?;
                self.heap.make(Cell::Const { name, levels })?
            }
            Node::Sort(level) => {
                let level = self.level_at(level, scope.root())?;
                self.sort(level)?
            }
            Node::Proj { name, idx, value }
                if !shared::eligible(self, term)
                    && !matches!(self.node(value), Node::Let(..) | Node::Proj { .. }) =>
            {
                return self.eval_projection(name, idx, value, scope);
            }
            Node::Let(..) | Node::Proj { .. } => {
                return shared::spine(self, term, scope, shared::Entry::Charged);
            }
            Node::Nat(id) => self.heap.make(Cell::Nat(id))?,
            Node::Str(id) => self.heap.make(Cell::Str(id))?,
            Node::Bytes(id) => self.heap.make(Cell::Bytes(id))?,
            Node::FVar { id, .. } => match self.heap.cell(Val(id)) {
                Cell::Local { .. } => Val(id),
                _ => return Err(Fail::Invalid.into()),
            },
            Node::BVar(idx) => self.heap.lookup(scope, idx)?,
        };
        Ok(value)
    }

    fn eval_projection(
        &mut self,
        name: NameId,
        idx: u32,
        value: TermId,
        scope: &Scope,
    ) -> Res<Val> {
        self.enter()?;
        let outer = self.outer_eval_frames;
        let result = if outer < index(self.limits.max_nodes) {
            self.outer_eval_frames = outer.saturating_add(1);
            self.eval(value, scope)
        } else {
            Err(Fail::Nodes.into())
        };
        self.outer_eval_frames = outer;
        let result = result.and_then(|value| self.heap.make(Cell::Proj { name, idx, value }));
        self.leave();
        result
    }

    #[inline]
    fn eval_shared_app(&mut self, term: TermId, f: TermId, x: TermId, scope: &Scope) -> Res<Val> {
        if !shared::eligible(self, term) {
            return self.eval_app(f, x, scope);
        }
        hit(Event::EvalShared);
        let mut key = Key::EMPTY;
        self.heap.key(term, scope, &mut key)?;
        let known = self.caches.recall.find(&key).value;
        if known != Val::NONE {
            hit(Event::EvalSharedHit);
            return Ok(known);
        }
        let value = self.eval_app(f, x, scope)?;
        if self.caches.enabled(7) {
            let found = Found {
                value,
                ty: Val::NONE,
            };
            self.caches
                .recall
                .store(&key, found, self.caches.pending.is_some());
        }
        Ok(value)
    }

    #[inline]
    pub(super) fn leaf(&self, term: TermId, scope: &Scope) -> Val {
        self.leaf_of(self.heap.terms.get(term), term, scope)
    }

    #[inline]
    pub(super) fn leaf_of(&self, info: &Term, term: TermId, scope: &Scope) -> Val {
        if let Node::BVar(idx) = info.node {
            return self.heap.peek(scope, idx);
        }
        if info.closed() && (scope.root() == 0 || info.params() == 0) {
            return self.fixed.get(term);
        }
        Val::NONE
    }

    fn eval_app(&mut self, f: TermId, x: TermId, scope: &Scope) -> Res<Val> {
        self.enter()?;
        let base = self.args.len();
        let result = (|| {
            let (mut head, mut last) = (f, x);
            let live = self.heap.current(scope);
            let info = loop {
                let own = self.heap.terms.get(last);
                let mut arg = match own.node {
                    Node::BVar(idx) if live => self.heap.read(scope, idx),
                    _ => self.leaf_of(own, last, scope),
                };
                if arg == Val::NONE {
                    arg = if own.closed() {
                        self.eval_closed(last, scope)?
                    } else {
                        self.eval_node(last, scope)?
                    };
                }
                self.args.push(arg);
                self.stride(self.args.len().wrapping_sub(base))?;
                let info = self.heap.terms.get(head);
                match info.node {
                    Node::App(f, x) if !info.closed() => (head, last) = (f, x),
                    _ => break info,
                }
            };
            let redex = matches!(info.node, Node::BVar(_));
            let mut value = self.leaf_of(info, head, scope);
            if value == Val::NONE {
                value = self.eval_branch(head, scope)?;
            }
            if redex && matches!(self.heap.cell(value), Cell::Lam { .. }) {
                value = self.beta(value, base)?;
            }
            self.wrap(value, base)
        })();
        self.args.truncate(base);
        self.leave();
        result
    }

    pub(super) fn beta(&mut self, function: Val, base: usize) -> Res<Val> {
        let mut head = function;
        while self.args.len() > base
            && let Cell::Lam { term, .. } = self.heap.cell(head)
        {
            self.tick()?;
            let start = self.heap.vars_len();
            let result = (|| {
                let mut frame = self.heap.frame(head)?;
                let mut body = term;
                while self.args.len() > base
                    && let Node::Lam(_, inner) = self.node(body)
                {
                    let arg = self.args.pop().ok_or(Fail::Invalid)?;
                    self.heap.grow(&mut frame, arg)?;
                    body = inner;
                }
                self.eval(body, frame.scope())
            })();
            self.heap.truncate_vars(start);
            head = result?;
        }
        Ok(head)
    }

    pub(super) fn wrap(&mut self, head: Val, base: usize) -> Res<Val> {
        if self.args.len() > base && matches!(self.heap.cell(head), Cell::App { .. }) {
            self.pay(self.arity(head))?;
        }
        let args = self.args.get(base..).unwrap_or_default();
        let value = self.heap.apply(head, args)?;
        self.args.truncate(base);
        Ok(value)
    }

    pub(super) fn applied(&mut self, function: Val, arg: Val) -> Res<Val> {
        let base = self.args.len();
        self.args.push(arg);
        self.wrap(function, base)
    }

    pub(super) fn body_with(&mut self, at: Val, value: Val) -> Res<Val> {
        let (Cell::Lam { term, .. } | Cell::Pi { term, .. }) = self.heap.cell(at) else {
            return Err(Fail::Invalid.into());
        };
        let binder = self.node(term);
        let (Node::Lam(_, body) | Node::Pi(_, body)) = binder else {
            return Err(Fail::Invalid.into());
        };
        let start = self.heap.vars_len();
        let result = (|| {
            let scope = self.heap.opened(at)?;
            let scope = self.heap.bind(&scope, value)?;
            if matches!(binder, Node::Pi(..)) && matches!(self.node(body), Node::Let(..)) {
                shared::spine(self, body, &scope, shared::Entry::Codomain)
            } else {
                self.eval(body, &scope)
            }
        })();
        self.heap.truncate_vars(start);
        result
    }

    pub(super) fn domain(&mut self, at: Val) -> Res<Val> {
        let lambda = match self.heap.cell(at) {
            Cell::PiOf(lambda) => lambda,
            _ => at,
        };
        let (Cell::Lam { term, .. } | Cell::Pi { term, .. }) = self.heap.cell(lambda) else {
            return Err(Fail::Invalid.into());
        };
        let (Node::Lam(ty, _) | Node::Pi(ty, _)) = self.node(term) else {
            return Err(Fail::Invalid.into());
        };
        let scope = self.heap.opened(lambda)?;
        self.eval(ty, &scope)
    }

    pub(super) fn uses_bound(&self, at: Val) -> bool {
        match self.heap.cell(at) {
            Cell::Lam { term, .. } | Cell::Pi { term, .. } => match self.node(term) {
                Node::Lam(_, body) | Node::Pi(_, body) => self.heap.terms.get(body).uses_bound(),
                _ => true,
            },
            _ => true,
        }
    }

    pub(super) fn codomain(&mut self, at: Val, value: Val) -> Res<Val> {
        match self.heap.cell(at) {
            Cell::Pi { .. } | Cell::Lam { .. } => self.body_with(at, value),
            Cell::PiOf(lambda) => {
                let known = self.caches.get(Side::Body, lambda);
                if known != Val::NONE {
                    return Ok(known);
                }
                let body = self.codomain(lambda, value)?;
                self.infer(body)
            }
            _ => Err(Fail::Invalid.into()),
        }
    }

    pub(super) fn level_at(&mut self, level: LevelId, root: u32) -> Res<LevelId> {
        if root == 0 {
            return Ok(level);
        }
        if let Some(known) = self.caches.levels.get(pair(level.0, root)) {
            return Ok(LevelId(split(known).1));
        }
        let (params, list) = self.heap.root_parts(root).ok_or(Fail::Invalid)?;
        self.spend(u64::try_from(self.library.params(params)?.len()).unwrap_or(u64::MAX))?;
        let (names, args) = (self.library.params(params)?, self.heap.terms.levels(list));
        let req = (level, root, self.caches.enabled(5));
        level_dag::subst(&mut self.levels, &mut self.caches.levels, req, names, args)
    }

    pub(super) fn list_at(&mut self, list: u32, root: u32) -> Res<u32> {
        if list == 0 || root == 0 {
            return Ok(list);
        }
        let key = pair(list, root);
        if let Some(known) = self.caches.lists.get(key) {
            return Ok(split(known).1);
        }
        let mut levels = core::mem::take(&mut self.list_buffer);
        levels.clear();
        for at in 0..self.heap.terms.levels(list).len() {
            let level = *self.heap.terms.levels(list).get(at).ok_or(Fail::Invalid)?;
            levels.push(self.level_at(level, root)?);
        }
        let value = self.heap.terms.level_list(&levels)?;
        self.list_buffer = levels;
        self.caches.lists.set(key, pair(0, value));
        Ok(value)
    }

    #[inline]
    pub(super) fn const_root(&mut self, name: NameId, list: u32) -> Res<u32> {
        let hash = hash_pair(name.0, list);
        if let Some(root) = self.caches.rooting.get(hash, name.0, list) {
            return Ok(root);
        }
        let root = self.find_root(name, list)?;
        if self.caches.enabled(5) && self.library.place(name).is_some_and(|at| at < self.visible) {
            self.caches.rooting.set(hash, name.0, list, root);
        }
        Ok(root)
    }

    #[inline(never)]
    fn find_root(&mut self, name: NameId, list: u32) -> Res<u32> {
        let constant = *self.constant(name).ok_or(Fail::Unknown(name))?;
        let levels = self.heap.terms.levels(list);
        if levels.len() != constant.arity {
            self.fault = u32::try_from(levels.len()).unwrap_or(u32::MAX);
            return Err(Fail::Arity(name, self.fault).into());
        }
        if list == 0 {
            return Ok(0);
        }
        let names = self.params(constant.params)?;
        if names.len() != levels.len() {
            return Err(Fail::Invalid.into());
        }
        if levels.iter().any(|&level| self.levels.get(level).is_none()) {
            return Err(Fail::Invalid.into());
        }
        let identity = levels.iter().zip(names).all(|(&level, &name)| {
            self.levels.get(level) == Some(crate::level::Level::Param(name))
        });
        if identity {
            return Ok(0);
        }
        self.root(constant.params, list)
    }
}

#[cfg(test)]
mod eval_level_dag_test;
#[cfg(test)]
mod eval_shared_test;
