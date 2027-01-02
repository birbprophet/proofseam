use alloc::vec::Vec;

use super::super::constant::{
    TelCheckCtx, TelParam, TelSpan, bit_set, check_app_tail_entry, check_const_app_entry,
    const_head_val, eval_tel_domain, eval_tel_result, expect_tel, resolve_const_tel,
};
use super::super::fail::{Fail, Res};
use super::super::state::{Core, Side};
use super::super::table::index;
use super::super::term::{Node, Term, TermId};
use super::super::value::{Cell, SHORT_APP, Scope, Val};
use super::{Held, Typed};
use crate::level::NameId;

pub(super) const DIRECT: usize = 15;
const SPINE_START: usize = 4;

struct Callee {
    head: TermId,
    name: NameId,
    levels: u32,
    span: TelSpan,
    arity: usize,
}

#[cold]
#[inline(never)]
fn grow_spine(
    spine: &mut Vec<TermId>,
    need: usize,
    reserve: impl FnOnce(&mut Vec<TermId>, usize) -> Option<()>,
) -> Res<()> {
    let room = need
        .max(SPINE_START)
        .checked_next_power_of_two()
        .ok_or(Fail::Nodes)?;
    reserve(spine, room.saturating_sub(spine.len())).ok_or_else(|| Fail::Nodes.into())
}

impl Core<'_> {
    #[inline]
    pub(super) fn check_app(
        &mut self,
        f: TermId,
        x: TermId,
        scope: &Scope,
        want: bool,
    ) -> Res<Held> {
        let terms = self.heap.terms.base();
        let mut spine = [TermId(0); DIRECT];
        let mut count = 0_usize;
        let (mut head, mut last) = (f, x);
        let mut pending = None;
        let node = loop {
            let Some(slot) = spine.get_mut(count) else {
                pending = Some(last);
                break None;
            };
            *slot = last;
            count = count.wrapping_add(1);
            let Some(info) = terms.get(index(head.0)) else {
                break None;
            };
            match info.node() {
                Node::App(f, x, _) => (head, last) = (f, x),
                node => break Some(node),
            }
        };
        self.walk(count)?;
        if let Some(Node::Const { name, levels }) = node
            && self.caches.enabled(0)
            && self.heap.current(scope)
            && let Some((span, arity)) = resolve_const_tel(self, name, count)
            && count <= index(span.len)
        {
            let callee = Callee {
                head,
                name,
                levels,
                span,
                arity,
            };
            return self.check_direct(&callee, &spine, count, scope, want);
        }
        let own = spine.get(..count).unwrap_or_default();
        self.check_long(own, pending, head, scope, want)
    }

    #[inline]
    fn check_direct(
        &mut self,
        callee: &Callee,
        spine: &[TermId; DIRECT],
        count: usize,
        scope: &Scope,
        want: bool,
    ) -> Res<Held> {
        let span = callee.span;
        let (list, root) = if callee.levels == 0 && callee.arity == 0 {
            (0, 0)
        } else {
            let list = self.list_at(callee.levels, scope.root())?;
            (list, self.const_root(callee.name, list)?)
        };
        let pmask = if want { self.pmask(callee.name) } else { 0 };
        let mut frame = self.heap.root_frame(root)?;
        let mut values = [Val::NONE; DIRECT];
        let mut bound = false;
        let end = index(span.start).wrapping_add(count);
        let mut left = count;
        while let Some(at) = left.checked_sub(1)
            && let (Some(&arg), Some(slot)) = (spine.get(at), values.get_mut(at))
        {
            let param_idx = count.wrapping_sub(left);
            let param = self
                .caches
                .telescopes
                .param_at(end.wrapping_sub(left))
                .ok_or(Fail::Invalid)?;
            left = at;
            let depends = param.has(TelParam::DEPENDS);
            let erased = !depends && bit_set(pmask, param_idx);
            let used = (want && !erased) || depends;
            let outside;
            let info = if let Some(info) = self.heap.terms.base().get(index(arg.0)) {
                info
            } else {
                outside = self.heap.terms.outside(arg);
                &outside
            };
            let found = if matches!(info.node(), Node::Lam(..)) {
                let expected = eval_tel_domain(self, param, frame.scope())?;
                self.check_goal(arg, scope, expected, used)?
            } else {
                let found = self.check_operand(arg, info, scope, used)?;
                expect_tel(self, found.ty(), param, frame.scope(), root)?;
                found.value
            };
            *slot = if want && erased {
                self.heap.erased()?
            } else {
                found
            };
            if depends || bound {
                self.heap
                    .grow(&mut frame, if depends { found } else { Val::NONE })?;
                bound = true;
            }
        }
        if left != 0 {
            return Err(Fail::Invalid.into());
        }
        let (value, known) = if want {
            let head = const_head_val(self, callee.head, callee.name, list, scope.root())?;
            let value = match values.first_chunk::<SHORT_APP>() {
                Some(short) if count <= SHORT_APP => self.heap.apply_short(head, short, count)?,
                _ => self
                    .heap
                    .apply(head, values.get(..count).ok_or(Fail::Invalid)?)?,
            };
            (value, self.caches.get(Side::Type, value))
        } else {
            (Val::NONE, Val::NONE)
        };
        let ty = match known.some() {
            Some(known) => known,
            None => eval_tel_result(self, span, count, frame.scope())?,
        };
        Held::new(ty, value)
    }

    #[inline]
    fn check_operand(&mut self, term: TermId, info: &Term, scope: &Scope, want: bool) -> Res<Held> {
        let (value, ty) = match info.node() {
            Node::BVar(idx) => {
                let value = self.heap.read(scope, idx);
                match self.heap.cell(value) {
                    Cell::Local { ty, .. } => (value, ty),
                    _ => (value, Val::NONE),
                }
            }
            Node::Const { .. } | Node::Sort(_) | Node::Nat(_)
                if scope.root() == 0 || info.params() == 0 =>
            {
                match self.fixed.get(term).some() {
                    Some(value) => (value, self.caches.get(Side::Type, value)),
                    None => (Val::NONE, Val::NONE),
                }
            }
            Node::Const { .. } | Node::Sort(_) | Node::Nat(_) | Node::FVar { .. } => {
                return self.check_leaf(term, scope);
            }
            _ if self.heap.terms.shared(term, info) => {
                return self.check_shared(term, info, scope, want);
            }
            _ => return self.check_fresh(term, info, scope, want),
        };
        Held::new(ty, value).or_else(|_| self.check_leaf(term, scope))
    }

    #[inline(never)]
    fn check_long(
        &mut self,
        own: &[TermId],
        pending: Option<TermId>,
        head: TermId,
        scope: &Scope,
        want: bool,
    ) -> Res<Held> {
        let base = self.spine.len();
        self.reserve_spine(own.len().saturating_add(usize::from(pending.is_some())))?;
        self.spine.extend_from_slice(own);
        let result = self.check_long_from(base, pending, head, scope, want);
        self.spine.truncate(base);
        result.and_then(|(ty, value)| Held::new(ty, value))
    }

    #[inline]
    fn reserve_spine(&mut self, more: usize) -> Res<()> {
        let need = self.spine.len().saturating_add(more);
        if need <= self.spine.capacity() {
            return Ok(());
        }
        grow_spine(&mut self.spine, need, |spine, more| {
            spine.try_reserve_exact(more).ok()
        })
    }

    fn check_long_from(
        &mut self,
        base: usize,
        pending: Option<TermId>,
        head: TermId,
        scope: &Scope,
        want: bool,
    ) -> Res<(Val, Val)> {
        let mut head = head;
        if let Some(arg) = pending {
            self.spine.push(arg);
            self.stride(self.spine.len().wrapping_sub(base))?;
        }
        let node = loop {
            let node = self.node(head);
            let Node::App(f, x, _) = node else {
                break node;
            };
            self.reserve_spine(1)?;
            self.spine.push(x);
            self.stride(self.spine.len().wrapping_sub(base))?;
            head = f;
        };
        let args = self.args.len();
        let (value, ty) = if let Node::Const { name, levels } = node
            && self.caches.enabled(0)
            && let Some(out) = check_const_app_entry(
                self,
                &TelCheckCtx {
                    head,
                    name,
                    levels,
                    scope,
                    want,
                    base,
                    args,
                },
            )? {
            if out.done {
                return Ok((out.ty, out.value));
            }
            (out.value, out.ty)
        } else if let Some(known) = self.ready(node, head, scope) {
            known
        } else {
            let Typed { ty, value } = self.check(head, scope, want)?;
            (value, ty)
        };
        check_app_tail_entry(self, value, ty, scope, want, base, args)
    }
}

#[cfg(test)]
mod apply_test;
