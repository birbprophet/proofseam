use alloc::vec::Vec;

use super::heap::Clos;
use super::table::index;
use super::term::{Node, TermId};
use super::{Constant, Core, Fail, Kind, Mode, Res, Word};
use crate::level::{LevelId, NameId};

const CHECKED: u32 = 1 << 31;

const FIT_FUEL: u32 = 64;

#[derive(Clone, Copy)]
struct Frame {
    top: usize,
    count: usize,
    env: u32,
}

impl Frame {
    fn count_bits(self) -> u32 {
        u32::try_from(self.count).unwrap_or(u32::MAX)
    }

    fn slot(self, idx: u32) -> usize {
        self.top
            .wrapping_sub(self.count)
            .wrapping_add(index(idx))
    }
}

impl Core {
    pub(super) fn infer(&mut self, at: Clos, check: bool) -> Res<Clos> {
        if let Some(id) = at.as_local() {
            return Ok(self.heap.local(id).ok_or(Fail::Invalid)?.ty);
        }
        match self.node(at.term) {
            Node::BVar(idx) => {
                let entry = self.heap.lookup(at.env, idx)?;
                return self.infer(entry, false);
            }
            Node::FVar { id, .. } => return self.infer(Clos::local(id), false),
            Node::Sort(level) => {
                let level = self.level_at(level, at.env)?;
                let next = self.levels.succ(level).ok_or(Fail::Nodes)?;
                return self.sort(next);
            }
            Node::Const { name, levels } => return self.const_type(at, name, levels),
            Node::Nat(_) => {
                if !self.certified(Word::Nat) {
                    return Err(Fail::Unknown(self.word(Word::Nat)));
                }
                return self.named(Word::Nat);
            }
            _ => {}
        }
        let key = at.key();
        if let Some(known) = self.caches.infer.get(key) {
            let mut ty = Clos::from_key(known);
            if !check || ty.env & CHECKED != 0 {
                ty.env &= !CHECKED;
                return Ok(ty);
            }
        }
        let ty = self.nested(|core, base| core.infer_step(at, check, base))?;
        self.remember(at, ty, check);
        Ok(ty)
    }

    fn remember(&mut self, at: Clos, mut ty: Clos, check: bool) {
        if check {
            ty.env |= CHECKED;
        }
        self.caches.infer.set(at.key(), ty.key());
    }

    fn is_checked(&self, at: Clos) -> bool {
        self.caches
            .infer
            .get(at.key())
            .is_some_and(|known| Clos::from_key(known).env & CHECKED != 0)
    }

    fn infer_step(&mut self, at: Clos, check: bool, base: usize) -> Res<Clos> {
        self.tick()?;
        let env = at.env;
        match self.node(at.term) {
            Node::App(..) => self.infer_app(at, check, base),
            Node::Lam(ty, body) => {
                if check {
                    self.check_lambda(at)?;
                }
                let codomain = self.make(Node::TypeOf(body))?;
                let term = self.make(Node::Pi(ty, codomain))?;
                self.heap.close(term, env)
            }
            Node::Pi(..) => self.infer_pi(at, check),
            Node::Let(..) => self.infer_let(at, check),
            Node::Proj { name, idx, value } => {
                let subject = self.heap.close(value, env)?;
                self.infer_proj(name, idx, subject, check)
            }
            Node::TypeOf(term) => {
                let subject = self.heap.close(term, env)?;
                let ty = self.infer(subject, false)?;
                self.infer(ty, false)
            }
            Node::Str(_) => self.infer_text(at, check),
            _ => Err(Fail::Invalid),
        }
    }

    pub(super) fn sort(&mut self, level: LevelId) -> Res<Clos> {
        Ok(Clos::closed(self.make(Node::Sort(level))?))
    }

    pub(super) fn named(&mut self, word: Word) -> Res<Clos> {
        let name = self.word(word);
        Ok(Clos::closed(self.make(Node::Const { name, levels: 0 })?))
    }

    fn const_type(&mut self, at: Clos, name: NameId, levels: u32) -> Res<Clos> {
        let env = self.const_root(at, name, levels)?;
        let ty = self.constant(name).ok_or(Fail::Unknown(name))?.ty;
        self.heap.close(ty, env)
    }

    pub(super) fn open(&mut self, env: u32, body: TermId, ty: Clos, above: u32) -> Res<u32> {
        if !self.heap.terms.get(body).uses(0) {
            return self.heap.push(env, Clos::closed(self.placeholder));
        }
        let probe = Clos {
            term: self.placeholder,
            env,
        };
        let level = self.heap.level(probe).max(self.heap.level(ty)).max(above);
        let local = self.heap.new_local(level, ty)?;
        self.heap.push(env, Clos::local(local))
    }

    pub(super) fn pi(&mut self, at: Clos) -> Res<Option<(Clos, TermId, u32)>> {
        let mut at = at;
        for attempt in 0..2 {
            if at.as_local().is_none()
                && let Node::Pi(ty, body) = self.node(at.term)
            {
                return Ok(Some((self.heap.close(ty, at.env)?, body, at.env)));
            }
            if attempt == 0 {
                at = self.whnf(at, Mode::Full)?;
            }
        }
        Ok(None)
    }

    pub(super) fn instantiate(&mut self, at: Clos, arg: Clos) -> Res<Clos> {
        let (_, body, env) = self.pi(at)?.ok_or(Fail::NotFunction(at.term))?;
        let env = self.bind(env, body, arg)?;
        self.heap.close(body, env)
    }

    fn infer_app(&mut self, at: Clos, check: bool, base: usize) -> Res<Clos> {
        let mut head = at.term;
        while let Node::App(f, x) = self.node(head) {
            let arg = self.heap.close(x, at.env)?;
            self.stack.push(arg);
            head = f;
        }
        let head = self.heap.close(head, at.env)?;
        let mut ty = self.infer(head, check)?;
        while self.stack.len() > base {
            if ty.as_local().is_some() || !matches!(self.node(ty.term), Node::Pi(..)) {
                ty = self.whnf(ty, Mode::Full)?;
                if ty.as_local().is_some() || !matches!(self.node(ty.term), Node::Pi(..)) {
                    return Err(Fail::NotFunction(at.term));
                }
            }
            ty = self.apply_type(ty, check, base)?;
        }
        Ok(ty)
    }

    fn fits(&mut self, term: TermId, frame: Frame, actual: Clos, fuel: &mut u32) -> Res<bool> {
        let (mut term, mut actual) = (term, actual);
        loop {
            let info = self.heap.terms.get(term);
            let node = info.node;
            if info.closed() {
                let own = self.heap.close(term, frame.env)?;
                return self.same(own, actual, fuel);
            }
            if let Node::BVar(idx) = node {
                let entry = match idx.checked_sub(frame.count_bits()) {
                    Some(outer) => self.heap.lookup(frame.env, outer)?,
                    None => *self
                        .stack
                        .get(frame.slot(idx))
                        .ok_or(Fail::Invalid)?,
                };
                return self.same(entry, actual, fuel);
            }
            let Some(left) = fuel.checked_sub(1) else {
                return Ok(false);
            };
            *fuel = left;
            if actual.as_local().is_some() {
                return Ok(false);
            }
            match (node, self.node(actual.term)) {
                (_, Node::TypeOf(inner)) => {
                    let subject = self.heap.close(inner, actual.env)?;
                    actual = self.infer(subject, false)?;
                }
                (Node::App(f, x), Node::App(g, y)) => {
                    let head = self.heap.close(g, actual.env)?;
                    if !self.fits(f, frame, head, fuel)? {
                        return Ok(false);
                    }
                    term = x;
                    actual = self.heap.close(y, actual.env)?;
                }
                _ => return Ok(false),
            }
        }
    }

    fn apply_type(&mut self, ty: Clos, check: bool, base: usize) -> Res<Clos> {
        let top = self.stack.len();
        let mut body = ty.term;
        let mut chain = ty.env;
        let mut count = 0_usize;
        let mut linked = 0_usize;
        while count < top.saturating_sub(base)
            && let Node::Pi(domain, inner) = self.node(body)
        {
            if check {
                let slot = top.saturating_sub(count).saturating_sub(1);
                let mut arg = *self.stack.get(slot).ok_or(Fail::Invalid)?;
                let used = self.heap.terms.get(inner).uses(0);
                if used {
                    arg = self.settle(arg)?;
                    *self.stack.get_mut(slot).ok_or(Fail::Invalid)? = arg;
                }
                let lambda = arg.as_local().is_none() && matches!(self.node(arg.term), Node::Lam(..));
                let mut fits = false;
                if !lambda {
                    let actual = self.infer(arg, true)?;
                    let mut fuel = FIT_FUEL;
                    let frame = Frame {
                        top,
                        count,
                        env: ty.env,
                    };
                    fits = self.fits(domain, frame, actual, &mut fuel)?;
                }
                if !fits && !self.heap.terms.get(domain).closed() {
                    while linked < count {
                        let entry = self.arg(base, top, linked).ok_or(Fail::Invalid)?;
                        chain = self.heap.push(chain, entry)?;
                        linked = linked.saturating_add(1);
                    }
                }
                if !fits {
                    let domain = self.heap.close(domain, chain)?;
                    self.check(arg, domain)?;
                }
                if used && arg.env != 0 {
                    let arg = self.solid(arg)?;
                    *self.stack.get_mut(slot).ok_or(Fail::Invalid)? = arg;
                }
            }
            if !self.heap.terms.get(inner).uses(0) {
                let slot = top.saturating_sub(count).saturating_sub(1);
                *self.stack.get_mut(slot).ok_or(Fail::Invalid)? = Clos::closed(self.placeholder);
            }
            body = inner;
            count = count.saturating_add(1);
        }
        self.frame.clear();
        let from = top.saturating_sub(count);
        self.frame
            .extend(self.stack.get(from..).ok_or(Fail::Invalid)?.iter().rev());
        self.stack.truncate(from);
        let env = self.heap.extend(ty.env, &self.frame)?;
        self.heap.close(body, env)
    }

    fn check_lambda(&mut self, at: Clos) -> Res<()> {
        let mut at = at;
        while at.as_local().is_none()
            && let Node::Lam(ty, body) = self.node(at.term)
        {
            let domain = self.heap.close(ty, at.env)?;
            let domain = self.solid(domain)?;
            self.sort_of(domain, true)?;
            let env = self.open(at.env, body, domain, 0)?;
            at = self.heap.close(body, env)?;
        }
        let body = self.settle(at)?;
        self.infer(body, true)?;
        Ok(())
    }

    fn infer_pi(&mut self, at: Clos, check: bool) -> Res<Clos> {
        let mut at = at;
        let mut domains = Vec::new();
        while at.as_local().is_none()
            && let Node::Pi(ty, body) = self.node(at.term)
        {
            let mut domain = self.heap.close(ty, at.env)?;
            if check {
                domain = self.solid(domain)?;
            }
            domains.push(self.sort_of(domain, check)?);
            let env = self.open(at.env, body, domain, 0)?;
            at = self.heap.close(body, env)?;
        }
        if check {
            at = self.solid(at)?;
        }
        let mut level = self.sort_of(at, check)?;
        for &domain in domains.iter().rev() {
            level = self.levels.mk_imax(domain, level).ok_or(Fail::Nodes)?;
        }
        self.sort(level)
    }

    fn infer_let(&mut self, at: Clos, check: bool) -> Res<Clos> {
        let mut at = at;
        while at.as_local().is_none()
            && let Node::Let(ty, value, body) = self.node(at.term)
        {
            let mut value = self.heap.close(value, at.env)?;
            if check {
                value = self.solid(value)?;
                let expected = self.heap.close(ty, at.env)?;
                let expected = self.solid(expected)?;
                self.sort_of(expected, true)?;
                self.check(value, expected)?;
            }
            let env = self.bind(at.env, body, value)?;
            at = self.heap.close(body, env)?;
        }
        if check {
            at = self.settle(at)?;
        }
        self.infer(at, check)
    }

    pub(super) fn check(&mut self, at: Clos, expected: Clos) -> Res<()> {
        if at.as_local().is_none()
            && matches!(self.node(at.term), Node::Lam(..))
            && !self.is_checked(at)
        {
            self.nested(|core, _| core.check_against(at, expected))?;
            let ty = self.infer(at, false)?;
            self.remember(at, ty, true);
            return Ok(());
        }
        let actual = self.infer(at, true)?;
        if self.conv(actual, expected)? {
            return Ok(());
        }
        Err(Fail::Mismatch(at.term))
    }

    fn check_against(&mut self, at: Clos, expected: Clos) -> Res<()> {
        let (mut at, mut expected) = (at, expected);
        while at.as_local().is_none()
            && let Node::Lam(ty, body) = self.node(at.term)
        {
            self.tick()?;
            let Some((domain, codomain, env)) = self.pi(expected)? else {
                return Err(Fail::Mismatch(at.term));
            };
            let own = self.heap.close(ty, at.env)?;
            let own = self.solid(own)?;
            self.sort_of(own, true)?;
            if !self.conv(own, domain)? {
                return Err(Fail::Mismatch(at.term));
            }
            let level = self.heap.level(at).max(self.heap.level(expected));
            let level = level.max(self.heap.level(own));
            let local = Clos::local(self.heap.new_local(level, own)?);
            let inner = self.bind(at.env, body, local)?;
            at = self.heap.close(body, inner)?;
            let outer = self.bind(env, codomain, local)?;
            expected = self.heap.close(codomain, outer)?;
        }
        let at = self.settle(at)?;
        self.check(at, expected)
    }

    pub(super) fn sort_of(&mut self, at: Clos, check: bool) -> Res<LevelId> {
        let ty = self.infer(at, check)?;
        let ty = self.whnf(ty, Mode::Full)?;
        if ty.as_local().is_none()
            && let Node::Sort(level) = self.node(ty.term)
        {
            return self.level_at(level, ty.env);
        }
        Err(Fail::NotSort(at.term))
    }

    pub(super) fn is_prop(&mut self, ty: Clos) -> Res<bool> {
        let sort = self.infer(ty, false)?;
        let sort = self.whnf(sort, Mode::Full)?;
        if sort.as_local().is_none()
            && let Node::Sort(level) = self.node(sort.term)
        {
            let level = self.level_at(level, sort.env)?;
            return self.level_zero(level);
        }
        Ok(false)
    }

    fn infer_proj(&mut self, name: NameId, idx: u32, subject: Clos, check: bool) -> Res<Clos> {
        let fail = Fail::Projection(name, idx);
        let ty = self.infer(subject, check)?;
        let ty = self.whnf(ty, Mode::Full)?;
        let base = self.stack.len();
        let head = self.spine(ty)?;
        let end = self.stack.len();
        if head.as_local().is_some() {
            return Err(fail);
        }
        let Node::Const {
            name: found,
            levels,
        } = self.node(head.term)
        else {
            return Err(fail);
        };
        let info = self.inductive(found).ok_or(fail)?;
        let (params, guarded) = (info.params, info.guarded);
        let valid = found == name && info.projections && end.saturating_sub(base) == params;
        let &[ctor] = info.ctors.as_slice() else {
            return Err(fail);
        };
        let Some(Constant {
            kind: Kind::Constructor(shape),
            ..
        }) = self.constant(ctor)
        else {
            return Err(fail);
        };
        if !valid || index(idx) >= shape.fields {
            return Err(fail);
        }
        let list = self.list_at(levels, head.env)?;
        let term = self.make(Node::Const {
            name: ctor,
            levels: list,
        })?;
        let mut at = self.infer(Clos::closed(term), false)?;
        for slot in 0..params {
            let arg = self.arg(base, end, slot).ok_or(Fail::Invalid)?;
            at = self.instantiate(at, arg)?;
        }
        let strict = guarded && self.is_prop(ty)?;
        for field in 0..=idx {
            let (domain, body, env) = self.pi(at)?.ok_or(fail)?;
            let dependent = self.heap.terms.get(body).uses(0);
            if strict && (field == idx || dependent) && !self.is_prop(domain)? {
                return Err(fail);
            }
            if field == idx {
                self.stack.truncate(base);
                return Ok(domain);
            }
            let value = self.projection(name, field, subject)?;
            let env = self.bind(env, body, value)?;
            at = self.heap.close(body, env)?;
        }
        Err(fail)
    }
}
