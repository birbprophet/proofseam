use super::heap::Clos;
use super::table::index;
use super::term::{Node, TermId};
use super::{Core, Ctor, Fail, Kind, Mode, Proof, Res, Word};
use crate::env::QuotKind;
use crate::level::NameId;

impl Core {
    pub(super) fn whnf(&mut self, at: Clos, mode: Mode) -> Res<Clos> {
        if self.is_value(at, mode)? {
            return Ok(at);
        }
        let at = self.solid(at)?;
        let key = at.key();
        let known = match mode {
            Mode::Full => self.caches.full.get(key),
            Mode::Core => self.caches.core.get(key),
            Mode::Cheap => self
                .caches
                .cheap
                .get(key)
                .or_else(|| self.caches.core.get(key)),
        };
        if let Some(known) = known {
            return Ok(Clos::from_key(known));
        }
        let value = self.nested(|core, base| core.run(at, base, mode))?;
        let memo = match mode {
            Mode::Full => &mut self.caches.full,
            Mode::Core => &mut self.caches.core,
            Mode::Cheap => &mut self.caches.cheap,
        };
        memo.set(key, value.key());
        Ok(value)
    }

    pub(super) fn nested<T>(&mut self, f: impl FnOnce(&mut Self, usize) -> Res<T>) -> Res<T> {
        self.enter()?;
        let base = self.stack.len();
        let result = f(self, base);
        self.stack.truncate(base);
        self.leave();
        result
    }

    fn is_value(&self, at: Clos, mode: Mode) -> Res<bool> {
        if at.as_local().is_some() {
            return Ok(true);
        }
        let mut term = at.term;
        let mut applied = false;
        loop {
            return Ok(match self.node(term) {
                Node::App(f, _) => {
                    term = f;
                    applied = true;
                    continue;
                }
                Node::Lam(..) => !applied,
                Node::Sort(_)
                | Node::Pi(..)
                | Node::Nat(_)
                | Node::Str(_)
                | Node::Bytes(_)
                | Node::FVar { .. } => true,
                Node::BVar(idx) => self.heap.lookup(at.env, idx)?.as_local().is_some(),
                Node::Const { name, .. } => match self.constant(name).map(|c| c.kind) {
                    Some(Kind::Definition { .. } | Kind::Theorem { .. }) => mode != Mode::Full,
                    Some(Kind::Recursor(_) | Kind::Quot(QuotKind::Lift | QuotKind::Ind)) => {
                        !applied
                    }
                    Some(Kind::Constructor(_)) => {
                        !(applied && mode == Mode::Full && self.is(name, Word::Succ))
                    }
                    _ => true,
                },
                Node::Let(..) | Node::Proj { .. } | Node::TypeOf(_) => false,
            });
        }
    }

    pub(super) fn run(&mut self, start: Clos, base: usize, mode: Mode) -> Res<Clos> {
        let mut head = start;
        let mut origin: Option<(Clos, usize)> = None;
        loop {
            self.tick()?;
            if head.as_local().is_some() {
                break;
            }
            let env = head.env;
            match self.node(head.term) {
                Node::App(f, x) => {
                    if origin.is_none() {
                        origin = Some((head, self.stack.len()));
                    }
                    let arg = self.heap.close(x, env)?;
                    self.stack.push(arg);
                    head = self.heap.close(f, env)?;
                }
                Node::BVar(idx) => {
                    let entry = self.heap.lookup(env, idx)?;
                    if self.is_value(entry, mode)? {
                        head = entry;
                    } else if self.stack.len() == base {
                        return self.whnf(entry, mode);
                    } else {
                        let inner = if mode == Mode::Cheap {
                            Mode::Cheap
                        } else {
                            Mode::Core
                        };
                        head = self.whnf(entry, inner)?;
                        if head != entry {
                            origin = None;
                        }
                    }
                }
                Node::FVar { id, .. } => head = Clos::local(id),
                Node::Lam(_, body) => {
                    if self.stack.len() <= base {
                        break;
                    }
                    head = self.beta(env, body, base)?;
                    origin = None;
                }
                Node::Let(_, value, body) => {
                    let value = self.heap.close(value, env)?;
                    let env = self.bind(env, body, value)?;
                    head = self.heap.close(body, env)?;
                    origin = None;
                }
                Node::TypeOf(term) => {
                    let subject = self.heap.close(term, env)?;
                    head = self.infer(subject, false)?;
                    origin = None;
                }
                Node::Proj { idx, value, name } => {
                    let subject = self.heap.close(value, env)?;
                    let inner = if mode == Mode::Cheap {
                        Mode::Cheap
                    } else {
                        Mode::Full
                    };
                    let subject = self.whnf(subject, inner)?;
                    let Some(field) = self.field(name, subject, idx)? else {
                        break;
                    };
                    head = field;
                    origin = None;
                }
                Node::Const { name, levels } => {
                    let Some(next) = self.step_const(head, name, levels, base, mode)? else {
                        break;
                    };
                    head = next;
                    origin = None;
                }
                Node::Sort(_) | Node::Pi(..) | Node::Nat(_) | Node::Str(_) | Node::Bytes(_) => {
                    break;
                }
            }
        }
        match origin {
            Some((at, len)) => self.wrap(at, base, len),
            None => self.wrap(head, base, self.stack.len()),
        }
    }

    fn beta(&mut self, env: u32, body: TermId, base: usize) -> Res<Clos> {
        let mut body = body;
        self.frame.clear();
        loop {
            let arg = self.stack.pop().ok_or(Fail::Invalid)?;
            let info = self.heap.terms.get(body);
            self.frame.push(if info.uses(0) {
                arg
            } else {
                Clos::closed(self.placeholder)
            });
            match info.node {
                Node::Lam(_, inner) if self.stack.len() > base => body = inner,
                _ => break,
            }
        }
        let env = self.heap.extend(env, &self.frame)?;
        self.heap.close(body, env)
    }

    pub(super) fn bind(&mut self, env: u32, body: TermId, value: Clos) -> Res<u32> {
        let entry = if self.heap.terms.get(body).uses(0) {
            value
        } else {
            Clos::closed(self.placeholder)
        };
        self.heap.push(env, entry)
    }

    fn step_const(
        &mut self,
        head: Clos,
        name: NameId,
        levels: u32,
        base: usize,
        mode: Mode,
    ) -> Res<Option<Clos>> {
        let kind = self.constant(name).ok_or(Fail::Unknown(name))?.kind;
        match kind {
            Kind::Definition {
                value,
                native,
                method,
                ..
            } if mode == Mode::Full => {
                if let Some(native) = native
                    && self.stack.len() == base.saturating_add(2)
                    && let Some(result) = self.native_step(native, base)?
                {
                    self.stack.truncate(base);
                    return Ok(Some(result));
                }
                if method != 0 && self.stack.len().saturating_sub(base) >= method {
                    return self.method(head, name, levels, value, method).map(Some);
                }
                let env = self.const_root(head, name, levels)?;
                Ok(Some(self.heap.close(value, env)?))
            }
            Kind::Theorem { value } if mode == Mode::Full && !self.v320 => {
                let env = self.const_root(head, name, levels)?;
                Ok(Some(self.heap.close(value, env)?))
            }
            Kind::Recursor(at) => self.iota(head, name, levels, at, base),
            Kind::Quot(QuotKind::Lift) => self.quot_step(5, base),
            Kind::Quot(QuotKind::Ind) => self.quot_step(4, base),
            Kind::Constructor(_)
                if mode == Mode::Full
                    && self.is(name, Word::Succ)
                    && self.stack.len() == base.saturating_add(1) =>
            {
                self.succ_step(base)
            }
            _ => Ok(None),
        }
    }

    fn flat(at: Clos) -> bool {
        at.env == 0 || at.as_local().is_some()
    }

    fn flat_term(&mut self, at: Clos) -> Res<TermId> {
        match at.as_local() {
            Some(id) => self.local_term(id),
            None => Ok(at.term),
        }
    }

    pub(super) fn method(
        &mut self,
        head: Clos,
        name: NameId,
        levels: u32,
        value: TermId,
        count: usize,
    ) -> Res<Clos> {
        let env = self.const_root(head, name, levels)?;
        let value = self.heap.close(value, env)?;
        let base = self.stack.len().saturating_sub(count);
        self.frame.clear();
        self.frame.push(value);
        self.frame
            .extend(self.stack.get(base..).ok_or(Fail::Invalid)?.iter().rev());
        let key = u64::from(self.heap.extend(0, &self.frame)?);
        if let Some(known) = self.caches.methods.get(key) {
            self.stack.truncate(base);
            return Ok(Clos::from_key(known));
        }
        self.enter()?;
        let result = self.run(value, base, Mode::Core)?;
        self.leave();
        self.stack.truncate(base);
        self.caches.methods.set(key, result.key());
        Ok(result)
    }

    pub(super) fn wrap(&mut self, head: Clos, base: usize, end: usize) -> Res<Clos> {
        let count = end.saturating_sub(base);
        if count == 0 {
            return Ok(head);
        }
        let args = self.stack.get(base..end).ok_or(Fail::Invalid)?;
        if Self::flat(head) && args.iter().all(|&arg| Self::flat(arg)) {
            let mut term = self.flat_term(head)?;
            for at in 0..count {
                let arg = self.arg(base, end, at).ok_or(Fail::Invalid)?;
                let arg = self.flat_term(arg)?;
                term = self.make(Node::App(term, arg))?;
            }
            return Ok(Clos::closed(term));
        }
        self.frame.clear();
        self.frame.push(head);
        let args = self.stack.get(base..end).ok_or(Fail::Invalid)?;
        self.frame.extend(args.iter().rev());
        let env = self.heap.extend(0, &self.frame)?;
        let count = u32::try_from(count).map_err(|_| Fail::Nodes)?;
        let mut term = self.make(Node::BVar(count))?;
        for at in 0..count {
            let idx = count.saturating_sub(at).saturating_sub(1);
            let var = self.make(Node::BVar(idx))?;
            term = self.make(Node::App(term, var))?;
        }
        Ok(Clos { term, env })
    }

    pub(super) fn apply(&mut self, function: Clos, arg: Clos) -> Res<Clos> {
        let base = self.stack.len();
        self.stack.push(arg);
        let result = self.wrap(function, base, base.saturating_add(1));
        self.stack.truncate(base);
        result
    }

    pub(super) fn spine(&mut self, mut at: Clos) -> Res<Clos> {
        loop {
            if at.as_local().is_some() {
                return Ok(at);
            }
            match self.node(at.term) {
                Node::App(f, x) => {
                    let arg = self.heap.close(x, at.env)?;
                    self.stack.push(arg);
                    at = self.heap.close(f, at.env)?;
                }
                Node::BVar(idx) => at = self.heap.lookup(at.env, idx)?,
                Node::FVar { id, .. } => at = Clos::local(id),
                _ => return Ok(at),
            }
        }
    }

    pub(super) fn head(&self, mut at: Clos) -> Res<Clos> {
        loop {
            if at.as_local().is_some() {
                return Ok(at);
            }
            match self.node(at.term) {
                Node::App(f, _) => at = self.heap.close(f, at.env)?,
                Node::BVar(idx) => at = self.heap.lookup(at.env, idx)?,
                Node::FVar { id, .. } => at = Clos::local(id),
                _ => return Ok(at),
            }
        }
    }

    pub(super) fn head_const(&self, at: Clos) -> Res<Option<(NameId, u32, Clos)>> {
        let head = self.head(at)?;
        if head.as_local().is_some() {
            return Ok(None);
        }
        Ok(match self.node(head.term) {
            Node::Const { name, levels } => Some((name, levels, head)),
            _ => None,
        })
    }

    pub(super) fn arg(&self, base: usize, end: usize, at: usize) -> Option<Clos> {
        let slot = end.checked_sub(at)?.checked_sub(1)?;
        if slot < base {
            return None;
        }
        self.stack.get(slot).copied()
    }

    pub(super) fn field(&mut self, name: NameId, subject: Clos, idx: u32) -> Res<Option<Clos>> {
        let subject = self.expose_literal(subject)?;
        let base = self.stack.len();
        let head = self.spine(subject)?;
        let end = self.stack.len();
        let mut result = None;
        if let Some(ctor) = self.as_ctor(head)
            && ctor.induct == name
            && end.saturating_sub(base) == ctor.params.saturating_add(ctor.fields)
            && index(idx) < ctor.fields
        {
            result = self.arg(base, end, ctor.params.saturating_add(index(idx)));
        }
        self.stack.truncate(base);
        Ok(result)
    }

    pub(super) fn as_ctor(&self, head: Clos) -> Option<Ctor> {
        if head.as_local().is_some() {
            return None;
        }
        let Node::Const { name, .. } = self.node(head.term) else {
            return None;
        };
        match self.constant(name)?.kind {
            Kind::Constructor(ctor) => Some(ctor),
            _ => None,
        }
    }

    fn quot_step(&mut self, major: usize, base: usize) -> Res<Option<Clos>> {
        let end = self.stack.len();
        let (Some(subject), Some(function)) = (self.arg(base, end, major), self.arg(base, end, 3))
        else {
            return Ok(None);
        };
        let subject = self.whnf(subject, Mode::Full)?;
        let inner = self.stack.len();
        let head = self.spine(subject)?;
        let count = self.stack.len().saturating_sub(inner);
        let element = self.stack.get(inner).copied();
        self.stack.truncate(inner);
        let made = head.as_local().is_none()
            && matches!(self.node(head.term), Node::Const { name, .. }
                if matches!(self.constant(name).map(|c| c.kind), Some(Kind::Quot(QuotKind::Ctor))));
        let Some(element) = element.filter(|_| made && count == 3) else {
            return Ok(None);
        };
        self.stack
            .truncate(end.saturating_sub(major).saturating_sub(1));
        self.stack.push(element);
        Ok(Some(function))
    }

    fn iota(
        &mut self,
        head: Clos,
        name: NameId,
        levels: u32,
        at: u32,
        base: usize,
    ) -> Res<Option<Clos>> {
        let end = self.stack.len();
        let rec = self.recursors.get(index(at)).ok_or(Fail::Invalid)?;
        let (major_at, prefix, k, eta, proof, induct, params) = (
            rec.major, rec.prefix, rec.k, rec.eta, rec.proof, rec.induct, rec.params,
        );
        if rec.rules.is_empty() {
            return Ok(None);
        }
        let Some(major) = self.arg(base, end, major_at) else {
            return Ok(None);
        };
        let first = *rec.rules.first().ok_or(Fail::Invalid)?;
        let rule = if k {
            if !self.k_applies(major, induct, first.ctor, params)? {
                return Ok(None);
            }
            first
        } else {
            let proven = eta && self.is_proof(major, proof)?;
            let mut found = None;
            if !(proven && self.v320) {
                let value = self.whnf(major, Mode::Full)?;
                found = self.major_fields(value, at)?;
            }
            match found {
                Some(rule) => rule,
                None if eta && (self.v320 || !proven) => {
                    self.push_projections(induct, first.fields, major)?;
                    first
                }
                None => return Ok(None),
            }
        };
        let fields = self.stack.len().saturating_sub(end);
        let minor = self.arg(base, end, rule.minor).ok_or(Fail::Invalid)?;
        let keep = end.saturating_sub(major_at).saturating_sub(1);
        let (start, calls) = rule.calls;
        if calls == 0 {
            self.stack.copy_within(end.., keep);
            self.stack.truncate(keep.saturating_add(fields));
            return Ok(Some(minor));
        }
        let env = self.const_root(head, name, levels)?;
        self.frame.clear();
        let args = self
            .stack
            .get(end.saturating_sub(prefix)..)
            .ok_or(Fail::Invalid)?;
        let (args, found) = args.split_at_checked(prefix).ok_or(Fail::Invalid)?;
        self.frame.extend(args.iter().rev());
        self.frame.extend(found.iter().rev());
        let env = self.heap.extend(env, &self.frame)?;
        self.stack.truncate(keep);
        for at in (start..start.saturating_add(calls)).rev() {
            let call = *self.calls.get(at).ok_or(Fail::Invalid)?;
            self.stack.push(self.heap.close(call, env)?);
        }
        let from = self.frame.len().saturating_sub(fields);
        self.stack
            .extend(self.frame.get(from..).ok_or(Fail::Invalid)?.iter().rev());
        Ok(Some(minor))
    }

    fn is_proof(&mut self, at: Clos, known: Proof) -> Res<bool> {
        match known {
            Proof::Always => Ok(true),
            Proof::Never => Ok(false),
            Proof::Maybe => {
                let ty = self.infer(at, false)?;
                self.is_prop(ty)
            }
        }
    }

    fn major_fields(&mut self, value: Clos, at: u32) -> Res<Option<super::Rule>> {
        let value = self.expose_literal(value)?;
        let start = self.stack.len();
        if value.as_local().is_none()
            && let Node::Nat(id) = self.node(value.term)
        {
            let pred = self.heap.terms.nat_value(id).ok_or(Fail::Invalid)?.pred();
            let rec = self.recursors.get(index(at)).ok_or(Fail::Invalid)?;
            if rec.induct != self.word(Word::Nat) {
                return Ok(None);
            }
            let rule = rec.rules.get(usize::from(pred.is_some())).copied();
            if let Some(pred) = pred {
                let pred = self.nat_clos(pred)?;
                self.stack.push(pred);
            }
            return Ok(rule);
        }
        let head = self.spine(value)?;
        if let Some(ctor) = self.as_ctor(head)
            && let Node::Const { name, .. } = self.node(head.term)
        {
            let rec = self.recursors.get(index(at)).ok_or(Fail::Invalid)?;
            let count = self.stack.len().saturating_sub(start);
            if let Some(rule) = rec.rules.get(index(ctor.cidx)).copied()
                && rule.ctor == name
                && rule.fields == ctor.fields
                && count == ctor.params.saturating_add(ctor.fields)
            {
                self.stack.truncate(start.saturating_add(ctor.fields));
                return Ok(Some(rule));
            }
        }
        self.stack.truncate(start);
        Ok(None)
    }

    pub(super) fn projection(&mut self, induct: NameId, idx: u32, subject: Clos) -> Res<Clos> {
        if Self::flat(subject) {
            let value = self.flat_term(subject)?;
            return Ok(Clos::closed(self.make(Node::Proj {
                name: induct,
                idx,
                value,
            })?));
        }
        let var = self.make(Node::BVar(0))?;
        let term = self.make(Node::Proj {
            name: induct,
            idx,
            value: var,
        })?;
        let env = self.heap.push(0, subject)?;
        Ok(Clos { term, env })
    }

    fn push_projections(&mut self, induct: NameId, fields: usize, subject: Clos) -> Res<()> {
        let count = u32::try_from(fields).map_err(|_| Fail::Nodes)?;
        for idx in (0..count).rev() {
            let field = self.projection(induct, idx, subject)?;
            self.stack.push(field);
        }
        Ok(())
    }

    fn k_applies(&mut self, major: Clos, induct: NameId, ctor: NameId, params: usize) -> Res<bool> {
        let ty = self.infer(major, false)?;
        let ty = self.whnf(ty, Mode::Full)?;
        let base = self.stack.len();
        let head = self.spine(ty)?;
        let end = self.stack.len();
        let result = self.k_type(ty, head, induct, ctor, params, base, end);
        self.stack.truncate(base);
        result
    }

    fn k_type(
        &mut self,
        ty: Clos,
        head: Clos,
        induct: NameId,
        ctor: NameId,
        params: usize,
        base: usize,
        end: usize,
    ) -> Res<bool> {
        if head.as_local().is_some() {
            return Ok(false);
        }
        let Node::Const { name, levels } = self.node(head.term) else {
            return Ok(false);
        };
        if name != induct || end.saturating_sub(base) < params {
            return Ok(false);
        }
        if end.saturating_sub(base) == params {
            return Ok(true);
        }
        let list = self.list_at(levels, head.env)?;
        let term = self.make(Node::Const {
            name: ctor,
            levels: list,
        })?;
        let mut at = self.infer(Clos::closed(term), false)?;
        for idx in 0..params {
            let arg = self.arg(base, end, idx).ok_or(Fail::Invalid)?;
            at = self.instantiate(at, arg)?;
        }
        self.conv(ty, at)
    }
}
