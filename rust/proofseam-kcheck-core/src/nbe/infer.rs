use alloc::vec::Vec;

use super::constant::{Kind, Traits};
use super::fail::{Fail, Res};
use super::state::{Core, Mode, Side};
use super::table::index;
use super::tally::{Event, hit};
use super::term::Node;
use super::value::{Cell, DEEP, Val};
use super::words::Word;
use crate::level::{LevelId, NameId};

impl Core<'_> {
    pub(super) fn infer(&mut self, at: Val) -> Res<Val> {
        if let Cell::Local { ty, .. } = self.heap.cell(at) {
            return Ok(ty);
        }
        let known = self.caches.get(Side::Type, at);
        if known != Val::NONE {
            return Ok(known);
        }
        let ty = self.nested(|core, base| core.infer_step(at, base))?;
        self.caches.set(Side::Type, at, ty);
        Ok(ty)
    }

    fn infer_step(&mut self, at: Val, base: usize) -> Res<Val> {
        hit(Event::Infer);
        self.tick()?;
        match self.heap.cell(at) {
            Cell::App { .. } => {
                let head = self.spread(at)?;
                let ty = self.infer(head)?;
                self.apply_type(ty, base)
            }
            Cell::Const { name, levels } => {
                let root = self.const_root(name, levels)?;
                let ty = self.constant(name).ok_or(Fail::Unknown(name))?.ty;
                let scope = self.heap.scope(root)?;
                self.eval(ty, &scope)
            }
            Cell::Sort(level) => {
                let next = self.levels.succ(level).ok_or(Fail::Nodes)?;
                self.sort(next)
            }
            Cell::Nat(_) => {
                if !self.certified(Word::Nat) {
                    return Err(Fail::Unknown(self.word(Word::Nat)).into());
                }
                self.named(Word::Nat)
            }
            Cell::Str(_) => self.declared_value(Word::Str),
            Cell::Bytes(_) => self.declared_value(Word::Bytes),
            Cell::Proj { name, idx, value } => {
                let ty = self.infer(value)?;
                self.projected_type(name, idx, value, ty)
            }
            Cell::Lam { .. } => self.heap.make(Cell::PiOf(at)),
            Cell::Pi { .. } | Cell::PiOf(_) => self.infer_pi(at),
            Cell::Local { .. } | Cell::Thunk { .. } | Cell::Void => Err(Fail::Invalid.into()),
        }
    }

    pub(super) fn apply_type(&mut self, ty: Val, base: usize) -> Res<Val> {
        let mut ty = ty;
        while self.args.len() > base {
            ty = self.as_pi(ty)?.ok_or(Fail::NotFunction(ty.0))?;
            let Cell::Pi { term, .. } = self.heap.cell(ty) else {
                let arg = self.args.pop().ok_or(Fail::Invalid)?;
                ty = self.codomain(ty, arg)?;
                continue;
            };
            let vars = self.heap.vars_len();
            hit(Event::Telescope);
            let mut frame = self.heap.frame(ty)?;
            let mut body = term;
            while self.args.len() > base
                && let Node::Pi(_, inner) = self.node(body)
            {
                hit(Event::TelescopeBinder);
                let arg = self.args.pop().ok_or(Fail::Invalid)?;
                self.heap.grow(&mut frame, arg)?;
                body = inner;
            }
            ty = self.eval(body, frame.scope())?;
            self.heap.truncate_vars(vars);
        }
        Ok(ty)
    }

    pub(super) fn as_pi(&mut self, at: Val) -> Res<Option<Val>> {
        if matches!(self.heap.cell(at), Cell::Pi { .. } | Cell::PiOf(_)) {
            return Ok(Some(at));
        }
        let at = self.whnf(at, Mode::Full)?;
        Ok(matches!(self.heap.cell(at), Cell::Pi { .. } | Cell::PiOf(_)).then_some(at))
    }

    pub(super) fn infer_pi(&mut self, at: Val) -> Res<Val> {
        let (mut at, mut domains) = (at, Vec::new());
        while matches!(self.heap.cell(at), Cell::Pi { .. } | Cell::PiOf(_)) {
            let target = match self.heap.cell(at) {
                Cell::Pi { term, .. } => Some((at, term, true)),
                Cell::PiOf(lam) if self.caches.get(Side::Body, lam) == Val::NONE => {
                    match self.heap.cell(lam) {
                        Cell::Lam { term, .. } => Some((lam, term, false)),
                        _ => None,
                    }
                }
                _ => None,
            };
            let Some((target, term, is_pi)) = target else {
                let domain = self.domain(at)?;
                domains.push(self.sort_of(domain)?);
                let local = self.open_with(&[at], domain)?;
                at = self.codomain(at, local)?;
                continue;
            };
            let vars = self.heap.vars_len();
            let result = (|| {
                let (mut frame, mut body) = (self.heap.frame(target)?, term);
                let outer = self.heap.level(target);
                let (mut max_level, mut first) = (outer, true);
                while let Node::Pi(ty, inner) | Node::Lam(ty, inner) = self.node(body) {
                    if is_pi != matches!(self.node(body), Node::Pi(..)) {
                        break;
                    }
                    let domain = self.eval(ty, frame.scope())?;
                    domains.push(self.sort_of(domain)?);
                    let info = self.heap.terms.get(body);
                    let range = self.heap.terms.range(body, info);
                    let base = if first {
                        outer
                    } else if range > DEEP {
                        max_level.max(self.heap.terms.level(body))
                    } else {
                        self.heap.reach(body, frame.scope())?
                    };
                    first = false;
                    let fresh = base.max(self.heap.level(domain));
                    let next_level = fresh.checked_add(1).ok_or(Fail::Nodes)?;
                    let local = if self.heap.terms.get(inner).uses_bound() {
                        self.heap.local(fresh, domain)?
                    } else {
                        Val::NONE
                    };
                    max_level = max_level.max(next_level);
                    self.heap.grow(&mut frame, local)?;
                    body = inner;
                    let more = matches!(
                        (is_pi, self.node(body)),
                        (true, Node::Pi(..)) | (false, Node::Lam(..))
                    );
                    if more {
                        self.tick()?;
                        if !is_pi {
                            self.tick()?;
                        }
                    }
                }
                self.eval(body, frame.scope())
            })();
            self.heap.truncate_vars(vars);
            let next = result?;
            at = if is_pi { next } else { self.infer(next)? };
        }
        let mut level = self.sort_of(at)?;
        for &domain in domains.iter().rev() {
            level = self.levels.mk_imax(domain, level).ok_or(Fail::Nodes)?;
        }
        self.sort(level)
    }

    pub(super) fn open_with(&mut self, near: &[Val], ty: Val) -> Res<Val> {
        let level = near.iter().map(|&at| self.heap.level(at)).max();
        let level = level.unwrap_or(0).max(self.heap.level(ty));
        self.heap.local(level, ty)
    }

    pub(super) fn sort_of(&mut self, at: Val) -> Res<LevelId> {
        let ty = self.infer(at)?;
        self.as_sort(ty)?.ok_or_else(|| Fail::NotSort(at.0).into())
    }

    pub(super) fn as_sort(&mut self, ty: Val) -> Res<Option<LevelId>> {
        if let Cell::Sort(level) = self.heap.cell(ty) {
            return Ok(Some(level));
        }
        let ty = self.whnf(ty, Mode::Full)?;
        Ok(match self.heap.cell(ty) {
            Cell::Sort(level) => Some(level),
            _ => None,
        })
    }

    pub(super) fn is_prop(&mut self, ty: Val) -> Res<bool> {
        let sort = self.infer(ty)?;
        self.as_sort(sort)?
            .map_or(Ok(false), |level| self.level_zero(level))
    }

    pub(super) fn projected_type(
        &mut self,
        name: NameId,
        idx: u32,
        subject: Val,
        ty: Val,
    ) -> Res<Val> {
        self.fault = idx;
        let fail = Fail::Projection(name, idx);
        let ty = self.whnf(ty, Mode::Full)?;
        let (found, levels) = self.head_const(ty).ok_or(fail)?;
        let info = self.inductive(found).ok_or(fail)?;
        let (params, guarded) = (info.params, info.traits.has(Traits::GUARDED));
        let valid = found == name && info.traits.has(Traits::PROJECTIONS);
        let &[ctor] = info.ctors.as_slice() else {
            return Err(fail.into());
        };
        let Some(Kind::Constructor(shape)) = self.constant(ctor).map(|c| c.kind) else {
            return Err(fail.into());
        };
        if !valid || self.arity(ty) != params || index(idx) >= shape.fields {
            return Err(fail.into());
        }
        let mut at = self.ctor_type(ctor, levels, ty)?;
        let strict = guarded && self.is_prop(ty)?;
        let mut field = 0_u32;
        while field <= idx {
            at = self.as_pi(at)?.ok_or(fail)?;
            let Cell::Pi { term, .. } = self.heap.cell(at) else {
                let dependent = self.uses_bound(at);
                if strict && (field == idx || dependent) {
                    let domain = self.domain(at)?;
                    if !self.is_prop(domain)? {
                        return Err(fail.into());
                    }
                }
                if field == idx {
                    return self.domain(at);
                }
                let value = if dependent {
                    self.projection(name, field, subject)?
                } else {
                    Val::NONE
                };
                at = self.codomain(at, value)?;
                field = field.wrapping_add(1);
                continue;
            };
            let vars = self.heap.vars_len();
            let result = (|| {
                let mut frame = self.heap.frame(at)?;
                let mut body = term;
                while let Node::Pi(dom, inner) = self.node(body) {
                    let dependent = self.heap.terms.get(inner).uses_bound();
                    if strict && (field == idx || dependent) {
                        let domain = self.eval(dom, frame.scope())?;
                        if !self.is_prop(domain)? {
                            return Err(fail.into());
                        }
                    }
                    if field == idx {
                        return self.eval(dom, frame.scope()).map(Ok);
                    }
                    let value = if dependent {
                        self.projection(name, field, subject)?
                    } else {
                        Val::NONE
                    };
                    self.heap.grow(&mut frame, value)?;
                    field = field.wrapping_add(1);
                    body = inner;
                    if matches!(self.node(body), Node::Pi(..)) {
                        self.tick()?;
                    }
                }
                self.eval(body, frame.scope()).map(Err)
            })();
            self.heap.truncate_vars(vars);
            match result? {
                Ok(domain) => return Ok(domain),
                Err(next) => at = next,
            }
        }
        Err(fail.into())
    }
}

#[cfg(test)]
mod infer_frame_test;
