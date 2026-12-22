use super::heap::Clos;
use super::table::index;
use super::term::{Node, TermId};
use super::{Constant, Core, Fail, Kind, Mode, Proof, Res, Word};
use crate::level::{LevelId, NameId};

const CHECKED: u32 = 1 << 31;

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
            Node::FVar(id) => return self.infer(Clos::local(id), false),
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
                let domain = self.heap.close(ty, env)?;
                if check {
                    self.sort_of(domain, true)?;
                    let inner = self.open(env, body, domain, 0)?;
                    let inner = self.heap.close(body, inner)?;
                    self.infer(inner, true)?;
                }
                let codomain = self.make(Node::TypeOf(body))?;
                let term = self.make(Node::Pi(ty, codomain))?;
                self.heap.close(term, env)
            }
            Node::Pi(ty, body) => {
                let domain = self.heap.close(ty, env)?;
                let first = self.sort_of(domain, check)?;
                let inner = self.open(env, body, domain, 0)?;
                let inner = self.heap.close(body, inner)?;
                let second = self.sort_of(inner, check)?;
                let level = self.levels.mk_imax(first, second).ok_or(Fail::Nodes)?;
                self.sort(level)
            }
            Node::Let(ty, value, body) => {
                let value = self.heap.close(value, env)?;
                if check {
                    let expected = self.heap.close(ty, env)?;
                    self.sort_of(expected, true)?;
                    self.check(value, expected)?;
                }
                let inner = self.bind(env, body, value)?;
                let inner = self.heap.close(body, inner)?;
                self.infer(inner, check)
            }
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
            let arg = self.stack.pop().ok_or(Fail::Invalid)?;
            let (domain, body, env) = self.pi(ty)?.ok_or(Fail::NotFunction(at.term))?;
            if check {
                self.check(arg, domain)?;
            }
            let env = self.bind(env, body, arg)?;
            ty = self.heap.close(body, env)?;
        }
        Ok(ty)
    }

    pub(super) fn check(&mut self, at: Clos, expected: Clos) -> Res<()> {
        if at.as_local().is_none()
            && let Node::Lam(ty, body) = self.node(at.term)
            && !self.is_checked(at)
            && let Some((domain, codomain, env)) = self.pi(expected)?
        {
            self.nested(|core, _| {
                core.tick()?;
                let own = core.heap.close(ty, at.env)?;
                core.sort_of(own, true)?;
                if !core.conv(own, domain)? {
                    return Err(Fail::Mismatch(at.term));
                }
                let level = core.heap.level(at).max(core.heap.level(expected));
                let level = level.max(core.heap.level(own));
                let local = Clos::local(core.heap.new_local(level, own)?);
                let inner = core.bind(at.env, body, local)?;
                let inner = core.heap.close(body, inner)?;
                let outer = core.bind(env, codomain, local)?;
                let outer = core.heap.close(codomain, outer)?;
                core.check(inner, outer)
            })?;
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

    pub(super) fn proof_type(&mut self, at: Clos) -> Res<Option<Clos>> {
        if at.as_local().is_none() {
            match self.node(at.term) {
                Node::Sort(_) | Node::Pi(..) | Node::Nat(_) | Node::Str(_) => return Ok(None),
                _ => {}
            }
        }
        if let Some((name, _, _)) = self.head_const(at)? {
            match self.constant(name).map(|c| c.proof) {
                Some(Proof::Never) => return Ok(None),
                Some(Proof::Always) => return self.infer(at, false).map(Some),
                _ => {}
            }
        }
        let ty = self.infer(at, false)?;
        Ok(self.is_prop(ty)?.then_some(ty))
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
