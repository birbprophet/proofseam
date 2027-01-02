mod level_dag;
mod shared;

use super::constant::{Form, bit_set};
use super::fail::{Fail, Res};
use super::machine::{Next, Pick};
use super::recall::{Found, Key};
#[cfg(feature = "verify-caches")]
use super::state::audit::{Claim, Site};
use super::state::{Core, Mode, STRIDE_BITS, Side};
use super::table::{index, pair};
use super::tally::{Event, hit};
use super::term::{Node, Term, TermId};
use super::value::{Cell, FLAT_APP_LIMIT, SHORT_APP, Scope, Shape, Val};
use crate::level::{LevelId, NameId};

const _: () = assert!(SHORT_APP < 1 << STRIDE_BITS);
const BROAD_APP: usize = 24;
const _: () = assert!(BROAD_APP <= FLAT_APP_LIMIT);

impl Core<'_> {
    #[inline]
    pub(super) fn eval(&mut self, term: TermId, scope: &Scope) -> Res<Val> {
        let outside;
        let info = if let Some(info) = self.heap.terms.base().get(index(term.0)) {
            info
        } else {
            outside = self.heap.terms.outside(term);
            &outside
        };
        match info.node() {
            Node::BVar(idx) => Ok(self.heap.lookup(scope, idx)?),
            _ if info.closed() => self.closed_value(term, info, scope),
            Node::App(f, x, _) => self.eval_open_app(term, info, f, x, scope),
            _ => self.eval_node(term, scope),
        }
    }

    #[inline]
    fn closed_value(&mut self, term: TermId, info: &Term, scope: &Scope) -> Res<Val> {
        let root = scope.root();
        if root == 0 || info.params() == 0 {
            let known = self.fixed.get(term);
            if known != Val::NONE {
                return Ok(known);
            }
        } else if let Some(known) = self.caches.rooted.find(pair(term.0, root)) {
            return Ok(Val(known));
        }
        self.eval_closed(term, info, scope)
    }

    fn rooted_key(&self, term: TermId, scope: &Scope) -> Option<u64> {
        Self::known_key(term, self.heap.terms.get(term), scope)
    }

    #[inline]
    fn known_key(term: TermId, info: &Term, scope: &Scope) -> Option<u64> {
        (scope.root() != 0 && info.params() != 0).then(|| pair(term.0, scope.root()))
    }

    fn store_closed(&mut self, term: TermId, key: Option<u64>, value: Val) {
        if let Some(key) = key {
            self.caches.rooted.keep(key, value.0);
        } else if self.caches.enabled(7) {
            self.fixed.set(term, value);
        }
    }

    #[inline(never)]
    fn eval_closed(&mut self, term: TermId, info: &Term, scope: &Scope) -> Res<Val> {
        let key = Self::known_key(term, info, scope);
        let value = match info.node() {
            Node::Const { name, levels } => {
                self.charge(info.node())?;
                self.constant_at(name, levels, scope)?
            }
            Node::App(f, x, _) => self.eval_spine(f, x, scope, true)?,
            _ => self.eval_node(term, scope)?,
        };
        self.store_closed(term, key, value);
        Ok(value)
    }

    #[inline]
    fn constant_at(&mut self, name: NameId, levels: u32, scope: &Scope) -> Res<Val> {
        let levels = self.list_at(levels, scope.root())?;
        self.heap.make(Cell::Const { name, levels })
    }

    fn charge_node(&mut self, term: TermId) -> Res<Node> {
        let node = self.node(term);
        self.charge(node)?;
        Ok(node)
    }

    #[inline]
    fn charge(&mut self, node: Node) -> Res<()> {
        self.tick()?;
        hit(match node {
            Node::App(..) => Event::EvalApp,
            Node::Lam(..) => Event::EvalLam,
            Node::Pi(..) => Event::EvalPi,
            Node::Let(..) => Event::EvalLet,
            Node::Proj { .. } => Event::EvalProj,
            _ => Event::EvalLeaf,
        });
        Ok(())
    }

    #[inline(never)]
    fn eval_node(&mut self, term: TermId, scope: &Scope) -> Res<Val> {
        let info = *self.heap.terms.get(term);
        if let Node::App(f, x, _) = info.node() {
            return self.eval_open_app(term, &info, f, x, scope);
        }
        self.charge(info.node())?;
        let value = match info.node() {
            Node::App(..) => return Err(Fail::Invalid.into()),
            Node::Lam(..) => self.heap.close_of(Shape::Lam, term, &info, scope)?,
            Node::Pi(..) => self.heap.close_of(Shape::Pi, term, &info, scope)?,
            Node::Const { name, levels } => self.constant_at(name, levels, scope)?,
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
    fn eval_open_app(
        &mut self,
        term: TermId,
        info: &Term,
        f: TermId,
        x: TermId,
        scope: &Scope,
    ) -> Res<Val> {
        if shared::eligible_as(self, term, info) {
            return self.eval_shared_open_app(term, info, f, x, scope);
        }
        self.eval_spine(f, x, scope, true)
    }

    #[inline(never)]
    fn eval_shared_open_app(
        &mut self,
        term: TermId,
        info: &Term,
        f: TermId,
        x: TermId,
        scope: &Scope,
    ) -> Res<Val> {
        self.tick()?;
        hit(Event::EvalApp);
        hit(Event::EvalShared);
        if !shared::fits_inline(&self.heap, term, info) {
            return shared::eval_far_app(self, term, f, x, scope);
        }
        let mut key = Key::EMPTY;
        if !self.heap.key_near(term, info, scope, &mut key)? {
            return self.eval_spine(f, x, scope, false);
        }
        let known = self.caches.recall.find(&key).value;
        if known != Val::NONE {
            hit(Event::EvalSharedHit);
            #[cfg(feature = "verify-caches")]
            self.audit(Site::RecallValue, &Claim::Value(term, scope, known));
            return Ok(known);
        }
        let value = self.eval_spine(f, x, scope, false)?;
        if self.caches.enabled(7) {
            let found = Found {
                value,
                ty: Val::NONE,
            };
            let pending = self.caches.pending.is_some();
            self.caches.recall.store(&key, found, pending);
        }
        Ok(value)
    }

    #[inline]
    pub(super) fn leaf(&self, term: TermId, scope: &Scope) -> Val {
        self.leaf_of(self.heap.terms.get(term), term, scope)
    }

    #[inline]
    pub(super) fn leaf_of(&self, info: &Term, term: TermId, scope: &Scope) -> Val {
        if let Node::BVar(idx) = info.node() {
            return self.heap.peek(scope, idx);
        }
        if info.closed() && (scope.root() == 0 || info.params() == 0) {
            return self.fixed.get(term);
        }
        Val::NONE
    }

    #[inline]
    fn charge_app(&mut self, charge: bool) -> Res<()> {
        if charge {
            self.tick()?;
            hit(Event::EvalApp);
        }
        Ok(())
    }

    #[inline]
    pub(super) fn eval_app(&mut self, f: TermId, x: TermId, scope: &Scope) -> Res<Val> {
        self.eval_spine(f, x, scope, false)
    }

    #[inline]
    const fn opens(&self, head: &Term) -> bool {
        !head.closed() || self.hurried()
    }

    #[inline(never)]
    fn eval_spine(&mut self, f: TermId, x: TermId, scope: &Scope, charge: bool) -> Res<Val> {
        if !self.heap.current(scope) {
            return self.stale_spine(f, x, scope, charge);
        }
        let terms = self.heap.terms.base();
        let Some(head_info) = terms.get(index(f.0)) else {
            return self.outside_spine(f, x, scope, charge);
        };
        if let Node::App(f2, x2, _) = head_info.node()
            && self.opens(head_info)
        {
            let Some(f2_info) = terms.get(index(f2.0)) else {
                return self.wide_outside(f2, x2, x, scope, charge);
            };
            if let Node::App(_, _, _) = f2_info.node()
                && self.opens(f2_info)
            {
                return self.wide_spine(f, x, scope, charge);
            }
            return self.pair_spine((f2, f2_info), x2, x, scope, charge);
        }
        self.unary_spine((f, head_info), x, scope, charge)
    }

    #[inline(never)]
    fn unary_spine(
        &mut self,
        (f, head_info): (TermId, &Term),
        x: TermId,
        scope: &Scope,
        charge: bool,
    ) -> Res<Val> {
        self.charge_app(charge)?;
        self.enter()?;
        let result = (|| {
            let terms = self.heap.terms.base();
            let erased = match head_info.node() {
                Node::Const { name, .. } => bit_set(self.pmask(name), 0),
                _ => false,
            };
            let arg = if erased {
                self.heap.erased()?
            } else {
                self.eval_arg(x, scope, terms)?
            };
            let (value, redex) = self.eval_head(f, head_info, scope)?;
            match self.heap.cell(value) {
                Cell::Lam { .. } if redex => self.spill(value, &[arg], true),
                Cell::App { .. } | Cell::AppStep { .. } => self.spill(value, &[arg], false),
                Cell::Const { name, .. }
                    if !matches!(head_info.node(), Node::Const { .. })
                        && bit_set(self.pmask(name), 0) =>
                {
                    let erased_arg = self.heap.erased()?;
                    Ok(self.heap.app(value, erased_arg)?)
                }
                _ => Ok(self.heap.app(value, arg)?),
            }
        })();
        self.leave();
        result
    }

    #[inline(never)]
    fn pair_spine(
        &mut self,
        (f2, f2_info): (TermId, &Term),
        x2: TermId,
        x: TermId,
        scope: &Scope,
        charge: bool,
    ) -> Res<Val> {
        self.charge_app(charge)?;
        self.enter()?;
        let result = (|| {
            let terms = self.heap.terms.base();
            let pmask = match f2_info.node() {
                Node::Const { name, .. } => self.pmask(name),
                _ => 0,
            };
            let first = if pmask & 2 != 0 {
                self.heap.erased()?
            } else {
                self.eval_arg(x, scope, terms)?
            };
            let second = if pmask & 1 != 0 {
                self.heap.erased()?
            } else {
                self.eval_arg(x2, scope, terms)?
            };
            let (value, redex) = self.eval_head(f2, f2_info, scope)?;
            match self.heap.cell(value) {
                Cell::Lam { .. } if redex => self.spill(value, &[first, second], true),
                Cell::App { .. } | Cell::AppStep { .. } => {
                    self.spill(value, &[first, second], false)
                }
                Cell::Const { name, .. }
                    if !matches!(f2_info.node(), Node::Const { .. }) && self.pmask(name) != 0 =>
                {
                    let mask = self.pmask(name);
                    let first = if mask & 2 != 0 {
                        self.heap.erased()?
                    } else {
                        first
                    };
                    let second = if mask & 1 != 0 {
                        self.heap.erased()?
                    } else {
                        second
                    };
                    Ok(self.heap.apply(value, &[first, second])?)
                }
                _ => Ok(self.heap.apply(value, &[first, second])?),
            }
        })();
        self.leave();
        result
    }

    #[cold]
    #[inline(never)]
    fn outside_spine(&mut self, f: TermId, x: TermId, scope: &Scope, charge: bool) -> Res<Val> {
        self.charge_app(charge)?;
        self.enter()?;
        let terms = self.heap.terms.base();
        let result = self
            .eval_live(x, scope, terms)
            .and_then(|arg| self.long_spine(&[], Some(arg), f, scope));
        self.leave();
        result
    }

    #[inline]
    fn eval_arg(&mut self, term: TermId, scope: &Scope, terms: &[Term]) -> Res<Val> {
        if let Some(info) = terms.get(index(term.0))
            && let Node::App(f, x, _) = info.node()
            && !info.closed()
        {
            return self.eval_open_app(term, info, f, x, scope);
        }
        self.eval_live(term, scope, terms)
    }

    #[inline]
    fn eval_live(&mut self, term: TermId, scope: &Scope, terms: &[Term]) -> Res<Val> {
        match terms.get(index(term.0)) {
            Some(info) => match info.node() {
                Node::BVar(idx) => {
                    let known = self.heap.read(scope, idx);
                    if known == Val::NONE {
                        self.eval_node(term, scope)
                    } else {
                        Ok(known)
                    }
                }
                _ if info.closed() => self.closed_value(term, info, scope),
                Node::App(f, x, _) => self.eval_open_app(term, info, f, x, scope),
                _ => self.eval_node(term, scope),
            },
            None => self.any_value(term, scope),
        }
    }

    #[inline]
    fn eval_head(&mut self, head: TermId, info: &Term, scope: &Scope) -> Res<(Val, bool)> {
        match info.node() {
            Node::BVar(idx) => {
                let known = self.heap.read(scope, idx);
                if known == Val::NONE {
                    Ok((self.eval_node(head, scope)?, true))
                } else {
                    Ok((known, true))
                }
            }
            _ if info.closed() => Ok((self.closed_value(head, info, scope)?, false)),
            _ => Ok((self.eval_node(head, scope)?, false)),
        }
    }

    #[cold]
    #[inline(never)]
    fn wide_outside(
        &mut self,
        head: TermId,
        x2: TermId,
        x: TermId,
        scope: &Scope,
        charge: bool,
    ) -> Res<Val> {
        self.charge_app(charge)?;
        self.enter()?;
        let result = (|| {
            let terms = self.heap.terms.base();
            let first = self.eval_live(x, scope, terms)?;
            let second = self.eval_live(x2, scope, terms)?;
            self.long_spine(&[first, second], None, head, scope)
        })();
        self.leave();
        result
    }

    #[inline]
    fn spine_pmask(&self, mut head: TermId, mut count: usize) -> (u64, usize) {
        if !self.erase() || self.caches.pending.is_some() {
            return (0, 0);
        }
        let terms = self.heap.terms.base();
        while count < 64 {
            let Some(info) = terms.get(index(head.0)) else {
                return (0, 0);
            };
            match info.node() {
                Node::App(f, _, _) if self.opens(info) => {
                    count = count.wrapping_add(1);
                    head = f;
                }
                Node::Const { name, .. } => return (self.pmask(name), count),
                _ => return (0, 0),
            }
        }
        (0, 0)
    }

    #[inline(never)]
    fn wide_spine(&mut self, f: TermId, x: TermId, scope: &Scope, charge: bool) -> Res<Val> {
        self.charge_app(charge)?;
        self.enter()?;
        let terms = self.heap.terms.base();
        let mut spine = [TermId(0); SHORT_APP];
        let mut count = 0_usize;
        let (mut head, mut last) = (f, x);
        let info = loop {
            let Some(slot) = spine.get_mut(count) else {
                break None;
            };
            *slot = last;
            count = count.wrapping_add(1);
            match terms.get(index(head.0)) {
                Some(info) => match info.node() {
                    Node::App(f, x, _) if self.opens(info) => (head, last) = (f, x),
                    _ => break Some(info),
                },
                None => break None,
            }
        };
        let result = match info {
            Some(info) => self.short_spine((head, info), &spine, count, scope),
            None => self
                .broad_spine(f, x, scope)
                .unwrap_or_else(|| self.over_spine(f, x, scope)),
        };
        self.leave();
        result
    }

    #[inline]
    fn short_spine(
        &mut self,
        (head, info): (TermId, &Term),
        spine: &[TermId; SHORT_APP],
        count: usize,
        scope: &Scope,
    ) -> Res<Val> {
        let terms = self.heap.terms.base();
        let pmask = match info.node() {
            Node::Const { name, .. } => self.pmask(name),
            _ => 0,
        };
        let mut args = [Val::NONE; SHORT_APP];
        let own = args.get_mut(..count).ok_or(Fail::Invalid)?;
        let mut left = count;
        for (slot, &term) in own.iter_mut().zip(spine) {
            left = left.wrapping_sub(1);
            *slot = if pmask != 0 && bit_set(pmask, left) {
                self.heap.erased()?
            } else {
                self.eval_live(term, scope, terms)?
            };
        }
        let (value, redex) = self.eval_head(head, info, scope)?;
        let own = args.get(..count).unwrap_or_default();
        match self.heap.cell(value) {
            Cell::Lam { .. } if redex => self.spill(value, own, true),
            Cell::App { .. } | Cell::AppStep { .. } => self.spill(value, own, false),
            Cell::Const { name, .. }
                if !matches!(info.node(), Node::Const { .. }) && self.pmask(name) != 0 =>
            {
                self.spill(value, own, false)
            }
            _ => Ok(self.heap.apply_short(value, &args, count)?),
        }
    }

    #[inline(never)]
    fn broad_spine(&mut self, f: TermId, x: TermId, scope: &Scope) -> Option<Res<Val>> {
        let terms = self.heap.terms.base();
        let mut spine = [TermId(0); BROAD_APP];
        let mut count = 0_usize;
        let (mut head, mut last) = (f, x);
        let found = loop {
            let Some(slot) = spine.get_mut(count) else {
                break None;
            };
            *slot = last;
            count = count.wrapping_add(1);
            match terms.get(index(head.0)) {
                Some(info) => match info.node() {
                    Node::App(f, x, _) if self.opens(info) => (head, last) = (f, x),
                    Node::Const { name, .. } => break Some((info, name)),
                    _ => break None,
                },
                None => break None,
            }
        };
        let (info, name) = found?;
        let pmask = self.pmask(name);
        let mut args = [Val::NONE; BROAD_APP];
        let result = (|| {
            let own = args.get_mut(..count).ok_or(Fail::Invalid)?;
            for (seen, (slot, &term)) in own.iter_mut().zip(&spine).enumerate() {
                if seen > SHORT_APP {
                    self.stride(seen)?;
                }
                let at = count.wrapping_sub(seen).wrapping_sub(1);
                *slot = if pmask != 0 && bit_set(pmask, at) {
                    self.heap.erased()?
                } else {
                    self.eval_live(term, scope, terms)?
                };
            }
            self.stride(count)?;
            let value = self.closed_value(head, info, scope)?;
            self.heap.apply(value, own)
        })();
        Some(result)
    }

    #[inline(never)]
    fn over_spine(&mut self, f: TermId, x: TermId, scope: &Scope) -> Res<Val> {
        let (pmask, total) = self.spine_pmask(f, 1);
        let terms = self.heap.terms.base();
        let mut args = [Val::NONE; SHORT_APP];
        let mut count = 0_usize;
        let (mut head, mut last) = (f, x);
        loop {
            let arg = if pmask != 0
                && let Some(param_idx) = total.checked_sub(count.wrapping_add(1))
                && bit_set(pmask, param_idx)
            {
                self.heap.erased()?
            } else {
                self.eval_live(last, scope, terms)?
            };
            let Some(slot) = args.get_mut(count) else {
                return self.long_spine(&args, Some(arg), head, scope);
            };
            *slot = arg;
            count = count.wrapping_add(1);
            let open = terms.get(index(head.0)).filter(|info| self.opens(info));
            let Some(Node::App(f, x, _)) = open.map(Term::node) else {
                let own = args.get(..count).unwrap_or_default();
                return self.long_spine(own, None, head, scope);
            };
            (head, last) = (f, x);
        }
    }

    #[inline(never)]
    fn any_value(&mut self, term: TermId, scope: &Scope) -> Res<Val> {
        let info = *self.heap.terms.get(term);
        let known = self.leaf_of(&info, term, scope);
        if known != Val::NONE {
            return Ok(known);
        }
        if info.closed() {
            return self.closed_value(term, &info, scope);
        }
        self.eval_node(term, scope)
    }

    #[inline(never)]
    fn spill(&mut self, head: Val, args: &[Val], redex: bool) -> Res<Val> {
        let (mut head, mut rest) = (head, args);
        while redex
            && !rest.is_empty()
            && let Cell::Lam { term, .. } = self.heap.cell(head)
        {
            self.tick()?;
            let start = self.heap.vars_len();
            let result = (|| {
                let mut frame = self.heap.frame(head)?;
                let mut body = term;
                while let Some((&arg, before)) = rest.split_last()
                    && let Node::Lam(_, inner, _) = self.node(body)
                {
                    self.heap.grow(&mut frame, arg)?;
                    (body, rest) = (inner, before);
                }
                self.eval(body, frame.scope())
            })();
            self.heap.truncate_vars(start);
            head = result?;
        }
        if rest.is_empty() {
            return Ok(head);
        }
        self.wrap_short(head, rest)
    }

    fn wrap_short(&mut self, head: Val, args: &[Val]) -> Res<Val> {
        let existing = self.arity(head);
        if matches!(self.heap.cell(head), Cell::App { .. }) {
            self.pay(existing)?;
        }
        let pmask = match self.head_const(head) {
            Some((name, _)) if existing < 64 => self.pmask(name),
            _ => 0,
        };
        if pmask == 0 {
            return self.heap.apply(head, args);
        }
        let mut own = [Val::NONE; SHORT_APP];
        let own = own.get_mut(..args.len()).ok_or(Fail::Invalid)?;
        let mut at = existing.wrapping_add(args.len());
        for (slot, &arg) in own.iter_mut().zip(args) {
            at = at.wrapping_sub(1);
            *slot = if bit_set(pmask, at) {
                self.heap.erased()?
            } else {
                arg
            };
        }
        self.heap.apply(head, own)
    }

    #[inline]
    fn settle(&mut self, head: Val, base: usize, redex: bool) -> Res<Val> {
        let head = if redex { self.beta(head, base)? } else { head };
        self.wrap(head, base)
    }

    #[cold]
    #[inline(never)]
    fn stale_spine(&mut self, f: TermId, x: TermId, scope: &Scope, charge: bool) -> Res<Val> {
        self.charge_app(charge)?;
        self.enter()?;
        let result = self
            .any_value(x, scope)
            .and_then(|next| self.long_spine(&[], Some(next), f, scope));
        self.leave();
        result
    }

    #[inline(never)]
    fn long_spine(
        &mut self,
        first: &[Val],
        next: Option<Val>,
        head: TermId,
        scope: &Scope,
    ) -> Res<Val> {
        let base = self.args.len();
        let extra = usize::from(next.is_some());
        let need = first.len().checked_add(extra).ok_or(Fail::Nodes)?;
        reserve_args(&mut self.args, need)?;
        self.args.extend_from_slice(first);
        self.args.extend(next);
        let result = self.finish_spine(base, head, scope);
        self.args.truncate(base);
        result
    }

    fn finish_spine(&mut self, base: usize, mut head: TermId, scope: &Scope) -> Res<Val> {
        let (pmask, total) = self.spine_pmask(head, self.args.len().wrapping_sub(base));
        let info = loop {
            let seen = self.args.len().wrapping_sub(base);
            self.stride(seen)?;
            let info = *self.heap.terms.get(head);
            match info.node() {
                Node::App(f, x, _) if self.opens(&info) => {
                    let arg = if pmask != 0
                        && let Some(param_idx) = total.checked_sub(seen.wrapping_add(1))
                        && bit_set(pmask, param_idx)
                    {
                        self.heap.erased()?
                    } else {
                        self.any_value(x, scope)?
                    };
                    reserve_args(&mut self.args, 1)?;
                    self.args.push(arg);
                    head = f;
                }
                _ => break info,
            }
        };
        let value = self.any_value(head, scope)?;
        let redex = matches!(info.node(), Node::BVar(_))
            && matches!(self.heap.cell(value), Cell::Lam { .. });
        self.settle(value, base, redex)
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
                    && let Node::Lam(_, inner, _) = self.node(body)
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

    pub(super) fn expand(
        &mut self,
        name: NameId,
        levels: u32,
        value: TermId,
        base: usize,
        pick: Option<Pick>,
    ) -> Res<Next> {
        let constant = self.constant(name).ok_or(Fail::Unknown(name))?;
        let (params, arity, form) = (constant.params, constant.arity, constant.form);
        let root = self.root_for(name, params, arity, levels)?;
        let vars = self.heap.vars_len();
        let mut frame = self.heap.root_frame(root)?;
        #[cfg(feature = "verify-caches")]
        let fused = self.fused(form, base);
        let from = self.args.len().checked_sub(usize::from(form.binders));
        let head = match from.filter(|&from| from >= base) {
            Some(from) => {
                let bound = self.args.get(from..).unwrap_or_default();
                self.heap.grow_all(&mut frame, bound)?;
                self.args.truncate(from);
                self.descend(form.body, frame, base, pick, form)?
            }
            None => self.descend(value, frame, base, pick, form)?,
        };
        self.heap.truncate_vars(vars);
        #[cfg(feature = "verify-caches")]
        if let Some((site, args)) = fused {
            let claim = Claim::Fused {
                value,
                root,
                base,
                pick,
                args: &args,
                next: &head,
            };
            self.judge(site, &claim);
        }
        Ok(head)
    }

    pub(super) fn method(&mut self, at: Val, name: NameId, levels: u32, value: TermId) -> Res<Val> {
        let known = self.caches.get(Side::Method, at);
        if known != Val::NONE {
            return Ok(known);
        }
        let result = self
            .nested(|core, base| {
                let head = if let Some(head) = core.selected(at, name, levels)? {
                    #[cfg(feature = "verify-caches")]
                    core.audit_selected(at, (name, levels), value, head)?;
                    head
                } else {
                    core.spread(at)?;
                    core.expand(name, levels, value, base, None)?.value()
                };
                core.run(head, base, Mode::Core, None)
            })?
            .value();
        self.caches.set(Side::Method, at, result);
        Ok(result)
    }

    #[cfg(feature = "verify-caches")]
    fn audit_selected(
        &mut self,
        at: Val,
        (name, levels): (NameId, u32),
        value: TermId,
        head: Val,
    ) -> Res<()> {
        let constant = self.constant(name).ok_or(Fail::Unknown(name))?;
        let (params, arity) = (constant.params, constant.arity);
        let root = self.root_for(name, params, arity, levels)?;
        let claim = Claim::Selected {
            at,
            value,
            root,
            head,
        };
        self.audit(Site::ProjFn, &claim);
        Ok(())
    }

    fn selected(&mut self, at: Val, name: NameId, levels: u32) -> Res<Option<Val>> {
        let constant = self.constant(name).ok_or(Fail::Unknown(name))?;
        let (params, arity, form) = (constant.params, constant.arity, constant.form);
        let &[subject, ..] = self.heap.args(at) else {
            return Ok(None);
        };
        let Node::Proj {
            name: induct,
            idx,
            value,
        } = self.node(form.body)
        else {
            return Ok(None);
        };
        let count = self.arity(at);
        if count != usize::from(form.binders) || self.node(value) != Node::BVar(0) {
            return Ok(None);
        }
        self.walk(count)?;
        self.root_for(name, params, arity, levels)?;
        self.tick()?;
        hit(Event::EvalProj);
        self.enter()?;
        let head = if self.outer_eval_frames < index(self.limits.max_nodes) {
            self.projection(induct, idx, subject)
        } else {
            Err(Fail::Nodes.into())
        };
        self.leave();
        head.map(Some)
    }

    pub(super) fn picked_from(
        &mut self,
        term: TermId,
        pick: Pick,
        form: Form,
    ) -> Res<Option<TermId>> {
        if !form.walked(term) {
            return self.picked(term, pick);
        }
        let count = usize::from(form.spine);
        self.strides(count)?;
        Ok(self.pick_in(term, pick, (form.head, count, None)))
    }

    pub(super) fn opened_by(
        &mut self,
        at: Val,
        name: NameId,
        levels: u32,
        value: TermId,
        method: usize,
    ) -> Res<Val> {
        let (arity, base) = (self.arity(at), self.args.len());
        if method == 0 || arity < method {
            self.spread(at)?;
            return Ok(self.expand(name, levels, value, base, None)?.value());
        }
        if arity == method {
            self.walk(arity)?;
            return self.method(at, name, levels, value);
        }
        self.spread(at)?;
        self.args
            .truncate(base.saturating_add(arity.wrapping_sub(method)));
        let prefix = self.heap.prefix(at, method)?;
        self.method(prefix, name, levels, value)
    }

    pub(super) fn reused(&self, from: usize, origin: Option<(Val, usize)>) -> Option<Val> {
        let (at, _) = origin.filter(|&(_, len)| len == from)?;
        matches!(self.heap.cell(at), Cell::App { .. }).then_some(at)
    }

    #[inline]
    fn erase_const_args(&mut self, head: Val, base: usize) -> Res<()> {
        let count = self.args.len().saturating_sub(base);
        if count == 0 || !self.erase() || self.caches.pending.is_some() {
            return Ok(());
        }
        let Some((name, _)) = self.head_const(head) else {
            return Ok(());
        };
        let pmask = self.pmask(name);
        if pmask == 0 {
            return Ok(());
        }
        let existing = self.arity(head);
        if existing >= 64 {
            return Ok(());
        }
        let mut erased = Val::NONE;
        for offset in 0..count {
            let param_idx = existing.saturating_add(count.wrapping_sub(1).wrapping_sub(offset));
            if bit_set(pmask, param_idx) {
                if erased == Val::NONE {
                    erased = self.heap.erased()?;
                }
                if let Some(slot) = self.args.get_mut(base.wrapping_add(offset)) {
                    *slot = erased;
                }
            }
        }
        Ok(())
    }

    pub(super) fn wrap(&mut self, head: Val, base: usize) -> Res<Val> {
        if self.args.len() > base && matches!(self.heap.cell(head), Cell::App { .. }) {
            self.pay(self.arity(head))?;
        }
        self.erase_const_args(head, base)?;
        let args = self.args.get(base..).unwrap_or_default();
        let value = self.heap.apply(head, args)?;
        self.args.truncate(base);
        Ok(value)
    }

    pub(super) fn applied(&mut self, function: Val, arg: Val) -> Res<Val> {
        let base = self.args.len();
        if self.args.len() == self.args.capacity() {
            grow_and_push_arg(&mut self.args, arg)?;
        } else {
            self.args.push(arg);
        }
        let result = self.wrap(function, base);
        self.args.truncate(base);
        result
    }

    pub(super) fn body_with(&mut self, at: Val, value: Val) -> Res<Val> {
        let (Cell::Lam { term, .. } | Cell::Pi { term, .. }) = self.heap.cell(at) else {
            return Err(Fail::Invalid.into());
        };
        let binder = self.node(term);
        let (Node::Lam(_, body, _) | Node::Pi(_, body, _)) = binder else {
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
        let (Node::Lam(ty, _, _) | Node::Pi(ty, _, _)) = self.node(term) else {
            return Err(Fail::Invalid.into());
        };
        let scope = self.heap.opened(lambda)?;
        self.eval(ty, &scope)
    }

    pub(super) fn uses_bound(&self, at: Val) -> bool {
        match self.heap.cell(at) {
            Cell::Lam { term, .. } | Cell::Pi { term, .. } => match self.node(term) {
                Node::Lam(_, body, _) | Node::Pi(_, body, _) => {
                    self.heap.terms.get(body).uses_bound()
                }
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
        if let Some(known) = self.caches.levels.find(pair(level.0, root)) {
            return Ok(LevelId(known));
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
        if let Some(known) = self.caches.lists.find(key) {
            return Ok(known);
        }
        let mut levels = core::mem::take(&mut self.list_buffer);
        levels.clear();
        let count = self.heap.terms.levels(list).len();
        let result = (|| {
            reserve_levels(&mut levels, count)?;
            for at in 0..count {
                let level = *self.heap.terms.levels(list).get(at).ok_or(Fail::Invalid)?;
                levels.push(self.level_at(level, root)?);
            }
            self.heap.terms.level_list(&levels)
        })();
        self.list_buffer = levels;
        let value = result?;
        self.caches.lists.keep(key, value);
        Ok(value)
    }

    pub(super) fn const_root(&mut self, name: NameId, list: u32) -> Res<u32> {
        let constant = self.constant(name).ok_or(Fail::Unknown(name))?;
        self.root_for(name, constant.params, constant.arity, list)
    }

    #[inline]
    pub(super) fn root_for(
        &mut self,
        name: NameId,
        params: u32,
        arity: usize,
        list: u32,
    ) -> Res<u32> {
        if list == 0 && arity == 0 {
            return Ok(0);
        }
        if let Some(root) = self.heap.known_root(params, list) {
            return Ok(root);
        }
        self.fresh_root(name, params, arity, list)
    }

    #[inline(never)]
    fn fresh_root(&mut self, name: NameId, params: u32, arity: usize, list: u32) -> Res<u32> {
        let levels = self.heap.terms.levels(list);
        if levels.len() != arity {
            self.fault = u32::try_from(levels.len()).unwrap_or(u32::MAX);
            return Err(Fail::Arity(name, self.fault).into());
        }
        let names = self.params(params)?;
        if names.len() != levels.len() {
            return Err(Fail::Invalid.into());
        }
        if levels.iter().any(|&level| self.levels.get(level).is_none()) {
            return Err(Fail::Invalid.into());
        }
        let identity = levels.iter().zip(names).all(|(&level, &name)| {
            self.levels.get(level) == Some(crate::level::Level::Param(name))
        });
        let root = if identity {
            0
        } else {
            self.root(params, list)?
        };
        self.heap.note_root(params, list, root);
        Ok(root)
    }
}

#[cfg(test)]
mod arg_reserve_probe {
    extern crate std;

    use core::cell::Cell;

    std::thread_local! {
        static FAIL_NEXT: Cell<bool> = const { Cell::new(false) };
        static FAIL_LEVELS: Cell<bool> = const { Cell::new(false) };
    }

    pub(super) fn set_fail_next(fail: bool) {
        FAIL_NEXT.with(|flag| flag.set(fail));
    }

    pub(super) fn take_fail_next() -> bool {
        FAIL_NEXT.with(|flag| flag.replace(false))
    }

    pub(super) fn set_fail_levels(fail: bool) {
        FAIL_LEVELS.with(|flag| flag.set(fail));
    }

    pub(super) fn take_fail_levels() -> bool {
        FAIL_LEVELS.with(|flag| flag.replace(false))
    }
}

#[cold]
#[inline(never)]
fn grow_vec<T>(vec: &mut alloc::vec::Vec<T>, need: usize) -> Res<()> {
    let result = if vec.is_empty() {
        vec.try_reserve_exact(need)
    } else {
        vec.try_reserve(need)
    };
    result.map_err(|_| Fail::Nodes.into())
}

fn reserve_args_with(
    args: &mut alloc::vec::Vec<Val>,
    need: usize,
    reserve: impl FnOnce(&mut alloc::vec::Vec<Val>, usize) -> Res<()>,
) -> Res<()> {
    if need <= args.capacity().saturating_sub(args.len()) {
        return Ok(());
    }
    reserve(args, need)
}

#[cold]
#[inline(never)]
fn grow_and_push_arg(args: &mut alloc::vec::Vec<Val>, arg: Val) -> Res<()> {
    #[cfg(test)]
    if arg_reserve_probe::take_fail_next() {
        return Err(Fail::Nodes.into());
    }
    grow_vec(args, 1)?;
    args.push(arg);
    Ok(())
}

#[inline]
fn reserve_args(args: &mut alloc::vec::Vec<Val>, need: usize) -> Res<()> {
    reserve_args_with(args, need, |args, need| {
        #[cfg(test)]
        if arg_reserve_probe::take_fail_next() {
            return Err(Fail::Nodes.into());
        }
        grow_vec(args, need)
    })
}

#[inline]
fn reserve_levels(levels: &mut alloc::vec::Vec<LevelId>, need: usize) -> Res<()> {
    if need <= levels.capacity().wrapping_sub(levels.len()) {
        return Ok(());
    }
    #[cfg(test)]
    if arg_reserve_probe::take_fail_levels() {
        return Err(Fail::Nodes.into());
    }
    grow_vec(levels, need)
}

#[cfg(test)]
mod eval_level_dag_test;
#[cfg(test)]
mod eval_shared_test;
#[cfg(test)]
mod eval_spine_test;
#[cfg(test)]
mod root_memo_test;
