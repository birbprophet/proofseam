use super::fail::{Fail, Res};
use super::recall::Key;
use super::state::{Core, Side};
use super::table::{index, pair, split};
use super::tally::{Event, hit};
use super::term::{Node, Term, TermId};
use super::value::{Cell, Scope, Shape, Val};
use crate::level::{LevelId, NameId};

const LARGE: u32 = 8;

impl Core {
    #[inline]
    pub(super) fn eval(&mut self, term: TermId, scope: &Scope) -> Res<Val> {
        let info = self.heap.terms.get(term);
        if let Node::BVar(idx) = info.node {
            return self.heap.lookup(scope, idx);
        }
        if info.closed() {
            if scope.root == 0 || info.params() == 0 {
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

    fn eval_closed(&mut self, term: TermId, scope: &Scope) -> Res<Val> {
        if scope.root == 0 || self.heap.terms.get(term).params() == 0 {
            let value = self.eval_node(term, scope)?;
            if self.caches.enabled(7) {
                self.fixed.set(term, value);
            }
            return Ok(value);
        }
        let key = pair(term.0, scope.root);
        if let Some(known) = self.caches.rooted.get(key) {
            return Ok(Val(split(known).1));
        }
        let value = self.eval_node(term, scope)?;
        self.caches.rooted.set(key, pair(0, value.0));
        Ok(value)
    }

    #[inline(never)]
    fn eval_node(&mut self, term: TermId, scope: &Scope) -> Res<Val> {
        self.tick()?;
        let info = self.heap.terms.get(term);
        hit(match info.node {
            Node::App(..) => Event::EvalApp,
            Node::Lam(..) => Event::EvalLam,
            Node::Pi(..) => Event::EvalPi,
            Node::Let(..) => Event::EvalLet,
            Node::Proj { .. } => Event::EvalProj,
            _ => Event::EvalLeaf,
        });
        let value = match info.node {
            Node::App(f, x) => {
                if info.size() > LARGE && info.shared() && !info.closed() {
                    return self.eval_shared(term, f, x, scope);
                }
                return self.eval_app(f, x, scope);
            }
            Node::Lam(..) => self.heap.close(Shape::Lam, term, scope)?,
            Node::Pi(..) => self.heap.close(Shape::Pi, term, scope)?,
            Node::Const { name, levels } => {
                let levels = self.list_at(levels, scope.root)?;
                self.heap.make(Cell::Const { name, levels })?
            }
            Node::Sort(level) => {
                let level = self.level_at(level, scope.root)?;
                self.sort(level)?
            }
            Node::Let(_, value, body) => {
                let base = self.heap.vars_len();
                self.enter()?;
                let value = self.eval(value, scope)?;
                let inner = self.heap.bind(scope, value)?;
                let result = self.eval(body, &inner)?;
                self.leave();
                self.heap.vars.truncate(base);
                result
            }
            Node::Proj { name, idx, value } => {
                self.enter()?;
                let value = self.eval(value, scope)?;
                self.leave();
                self.heap.make(Cell::Proj { name, idx, value })?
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

    fn eval_shared(&mut self, term: TermId, f: TermId, x: TermId, scope: &Scope) -> Res<Val> {
        hit(Event::EvalShared);
        let mut key = Key::EMPTY;
        self.heap.key(term, scope, &mut key)?;
        let known = self.caches.recalled(&key).value;
        if known != Val::NONE {
            hit(Event::EvalSharedHit);
            return Ok(known);
        }
        let value = self.eval_app(f, x, scope)?;
        self.caches.recall(&key, value, Val::NONE);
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
        if info.closed() && (scope.root == 0 || info.params() == 0) {
            return self.fixed.get(term);
        }
        Val::NONE
    }

    fn eval_app(&mut self, f: TermId, x: TermId, scope: &Scope) -> Res<Val> {
        self.enter()?;
        let base = self.spine.len();
        let (mut head, mut last) = (f, x);
        let mut info = self.heap.terms.get(head);
        while let Node::App(f, x) = info.node
            && !info.closed()
        {
            self.spine.push(last);
            last = x;
            head = f;
            info = self.heap.terms.get(head);
        }
        let mut redex = matches!(info.node, Node::BVar(_));
        let mut value = self.leaf_of(info, head, scope);
        if value == Val::NONE {
            value = self.eval_branch(head, scope)?;
        }
        loop {
            let own = self.heap.terms.get(last);
            let mut arg = self.leaf_of(own, last, scope);
            if arg == Val::NONE {
                arg = if own.closed() {
                    self.eval_closed(last, scope)?
                } else {
                    self.eval_node(last, scope)?
                };
            }
            if redex && matches!(self.heap.cell(value), Cell::Lam { .. }) {
                let args = self.args.len();
                while self.spine.len() > base {
                    let at = base.wrapping_add(self.args.len().wrapping_sub(args));
                    let Some(&next) = self.spine.get(at) else {
                        break;
                    };
                    let next = self.eval(next, scope)?;
                    self.args.push(next);
                }
                self.args.push(arg);
                self.spine.truncate(base);
                value = self.beta(value, args)?;
                value = self.wrap(value, args)?;
                break;
            }
            redex = false;
            value = self.heap.app(value, arg)?;
            if self.spine.len() == base {
                break;
            }
            last = self.spine.pop().ok_or(Fail::Invalid)?;
        }
        self.leave();
        Ok(value)
    }

    pub(super) fn beta(&mut self, function: Val, base: usize) -> Res<Val> {
        let mut head = function;
        while self.args.len() > base
            && let Cell::Lam { term, .. } = self.heap.cell(head)
        {
            self.tick()?;
            let start = self.heap.vars_len();
            let mut scope = self.heap.opened(head)?;
            let mut body = term;
            while self.args.len() > base
                && let Node::Lam(_, inner) = self.node(body)
            {
                let arg = self.args.pop().ok_or(Fail::Invalid)?;
                self.heap.extend(&mut scope, arg)?;
                body = inner;
            }
            head = self.eval(body, &scope)?;
            self.heap.vars.truncate(start);
        }
        Ok(head)
    }

    pub(super) fn wrap(&mut self, head: Val, base: usize) -> Res<Val> {
        let mut value = head;
        while self.args.len() > base {
            let arg = self.args.pop().ok_or(Fail::Invalid)?;
            value = self.heap.app(value, arg)?;
        }
        Ok(value)
    }

    pub(super) fn body_with(&mut self, at: Val, value: Val) -> Res<Val> {
        let (Cell::Lam { term, .. } | Cell::Pi { term, .. }) = self.heap.cell(at) else {
            return Err(Fail::Invalid.into());
        };
        let (Node::Lam(_, body) | Node::Pi(_, body)) = self.node(term) else {
            return Err(Fail::Invalid.into());
        };
        let start = self.heap.vars_len();
        let scope = self.heap.opened(at)?;
        let scope = self.heap.bind(&scope, value)?;
        let result = self.eval(body, &scope)?;
        self.heap.vars.truncate(start);
        Ok(result)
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
                Node::Lam(_, body) | Node::Pi(_, body) => self.heap.terms.get(body).uses(0),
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
        let key = pair(level.0, root);
        if let Some(known) = self.caches.levels.get(key) {
            return Ok(LevelId(split(known).1));
        }
        let (params, list) = self.heap.root_parts(root).ok_or(Fail::Invalid)?;
        let names = self.param_names.get(index(params)).ok_or(Fail::Invalid)?;
        let cost = u64::try_from(names.len()).unwrap_or(u64::MAX);
        self.spend(cost)?;
        let names = self.param_names.get(index(params)).ok_or(Fail::Invalid)?;
        let args = self.heap.terms.levels(list);
        let value = self
            .levels
            .subst_params(level, names, args)
            .ok_or(Fail::Nodes)?;
        self.caches.levels.set(key, pair(0, value.0));
        Ok(value)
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

    pub(super) fn const_root(&mut self, name: NameId, list: u32) -> Res<u32> {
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
