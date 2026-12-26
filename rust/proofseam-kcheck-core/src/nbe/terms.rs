use alloc::vec::Vec;
use core::ops::Range;

use super::copies::Copies;
use super::fail::{Code, Fail};
use super::source::{Source, hash_nat};
use super::table::{Interner, hash2, index, pair};
use super::term::{
    APP, Base, Held, INVALID, Measured, Meta, Node, SCRATCH, SHARED, Term, TermId, admit, hash_node,
};
use crate::level::{LevelArena, LevelId, NameId};
use crate::nat::Nat;

#[derive(Clone, Debug, Default)]
pub struct Spare {
    copies: Copies,
    scratch: Base,
    levels: Vec<u32>,
    known_scratch: Interner,
    fresh_nats: Vec<Nat>,
    known_fresh_nats: Interner,
}

#[derive(Clone, Debug)]
pub struct Terms<'a> {
    source: &'a Source,
    base: Held<'a>,
    copies: Copies,
    meta: Meta<'a>,
    scratch: Base,
    levels: Vec<u32>,
    known_scratch: Interner,
    fresh_nats: Vec<Nat>,
    known_fresh_nats: Interner,
    fresh_payload: usize,
    max_scratch: usize,
}

impl<'a> Terms<'a> {
    #[must_use]
    pub fn new(source: &'a Source, max_scratch: u32, caches: bool, spare: Spare) -> Self {
        let mut made = Self {
            source,
            base: source.base().all(),
            copies: spare.copies,
            meta: Meta::over(source.meta(), caches),
            scratch: spare.scratch,
            levels: spare.levels,
            known_scratch: spare.known_scratch,
            fresh_nats: spare.fresh_nats,
            known_fresh_nats: spare.known_fresh_nats,
            fresh_payload: 0,
            max_scratch: index(max_scratch.min(SCRATCH - 1)),
        };
        made.copies.fit(source.base_len());
        made.clear_scratch();
        made
    }

    #[must_use]
    pub fn retire(self) -> Spare {
        Spare {
            copies: self.copies,
            scratch: self.scratch,
            levels: self.levels,
            known_scratch: self.known_scratch,
            fresh_nats: self.fresh_nats,
            known_fresh_nats: self.known_fresh_nats,
        }
    }

    #[must_use]
    pub const fn tables_size(&self) -> usize {
        self.known_scratch
            .size()
            .saturating_add(self.known_fresh_nats.size())
    }

    #[must_use]
    pub const fn scratch_len(&self) -> usize {
        self.scratch
            .len()
            .saturating_add(self.fresh_payload.wrapping_shr(4))
    }

    #[inline]
    pub fn first_copy(&mut self, term: TermId, info: &Term) -> TermId {
        if info.closed() {
            return term;
        }
        self.copies.first(&self.base, term)
    }

    #[inline]
    pub(super) fn shared(&self, term: TermId, info: &Term) -> bool {
        info.shared() || self.copies.copied(term)
    }

    #[inline]
    pub(super) fn rechecked(&self, term: TermId, info: &Term) -> bool {
        self.shared(term, info) || self.copies.older(term)
    }

    pub fn note_copies(&mut self, range: Range<usize>) {
        self.copies.note(&self.base, range);
    }

    pub fn clear_scratch(&mut self) {
        self.scratch.clear();
        self.levels.clear();
        self.known_scratch.clear();
        self.fresh_nats.clear();
        self.known_fresh_nats.clear();
        self.fresh_payload = 0;
    }

    pub fn forget(&mut self) {
        self.clear_scratch();
        self.meta.forget();
    }

    #[inline]
    pub(super) fn known(&self, id: TermId) -> Option<&Term> {
        let found = self.base.get(index(id.0));
        found.or_else(|| self.scratch.get(id.0 ^ SCRATCH))
    }

    #[inline]
    pub(super) fn level(&self, id: TermId) -> u32 {
        let at = id.scratch_index().and_then(|at| self.levels.get(at));
        at.copied().unwrap_or(0)
    }

    #[inline]
    pub(super) fn range(&self, id: TermId, term: &Term) -> u32 {
        if id.is_base() {
            self.source.base().range(id.0, term)
        } else {
            self.scratch.range(id.0 ^ SCRATCH, term)
        }
    }

    pub(super) fn has_levels(&self, id: u32) -> bool {
        index(id) < self.meta.lists_len()
    }

    #[inline]
    pub(super) fn get(&self, id: TermId) -> &Term {
        if let Some(found) = self.base.get(index(id.0)) {
            return found;
        }
        let found = self.scratch.get(id.0 ^ SCRATCH);
        found.unwrap_or(&INVALID)
    }

    #[inline]
    pub(super) fn node(&self, id: TermId) -> Node {
        self.get(id).node
    }

    #[inline]
    pub(super) fn levels(&self, id: u32) -> &[LevelId] {
        self.meta.levels(id)
    }

    #[must_use]
    pub fn nat_value(&self, id: u32) -> Option<&Nat> {
        if id & SCRATCH == 0 {
            self.source.nat_value(id)
        } else {
            self.fresh_nats.get(index(id ^ SCRATCH))
        }
    }

    #[must_use]
    pub fn text(&self, id: u32) -> Option<&str> {
        self.source.text(id)
    }

    #[must_use]
    pub fn params_declared(&self, id: TermId, declared: &[NameId]) -> bool {
        self.known(id)
            .is_some_and(|term| self.meta.params_declared(term, declared))
    }

    pub fn level_list(&mut self, levels: &[LevelId]) -> Result<u32, Code> {
        self.meta.level_list(levels)
    }

    #[inline]
    pub fn app(&mut self, f: TermId, x: TermId) -> Result<TermId, Code> {
        let hash = hash2(pair(f.0, x.0), APP);
        let found = self
            .known_scratch
            .find(hash, |id| self.is_app(TermId(id | SCRATCH), f, x))
            .map(|id| id | SCRATCH);
        found.map_or_else(|| self.new_app(hash, f, x), |id| Ok(TermId(id)))
    }

    #[inline]
    fn is_app(&self, id: TermId, f: TermId, x: TermId) -> bool {
        matches!(self.node(id), Node::App(g, y) if g == f && y == x)
    }

    #[inline(never)]
    fn new_app(&mut self, hash: u32, f: TermId, x: TermId) -> Result<TermId, Code> {
        let look =
            |id| find(self.source.base(), &self.scratch, &self.levels, id).ok_or(Fail::Invalid);
        let (first, second) = (look(f)?, look(x)?);
        let term = self.meta.join(Node::App(f, x), &first, &second, false)?;
        self.insert(hash, term)
    }

    fn insert(&mut self, hash: u32, made: Measured) -> Result<TermId, Code> {
        let mut made = made;
        made.term.shape |= SHARED;
        let id = admit(self.scratch.len(), self.max_scratch)?;
        self.scratch.push(&made).ok_or(Fail::Nodes)?;
        self.levels.push(made.level);
        self.known_scratch.add(hash, id);
        Ok(TermId(id | SCRATCH))
    }

    pub fn make(&mut self, arena: &LevelArena, node: Node) -> Result<TermId, Code> {
        let hash = hash_node(node);
        if let Some(id) = self
            .known_scratch
            .find(hash, |id| self.node(TermId(id | SCRATCH)) == node)
        {
            return Ok(TermId(id | SCRATCH));
        }
        match node {
            Node::Nat(id) => self.nat_value(id).map(|_| ()).ok_or(Fail::Invalid)?,
            Node::Str(id) | Node::Bytes(id) => self.text(id).map(|_| ()).ok_or(Fail::Invalid)?,
            _ => {}
        }
        let look = |id| find(self.source.base(), &self.scratch, &self.levels, id);
        let term = self.meta.describe(arena, node, look)?;
        self.insert(hash, term)
    }

    pub fn nat(&mut self, value: Nat) -> Result<u32, Code> {
        let hash = hash_nat(&value);
        if let Some(id) = self.source.find_nat(hash, &value) {
            return Ok(id);
        }
        if let Some(id) = self
            .known_fresh_nats
            .find(hash, |id| self.fresh_nats.get(index(id)) == Some(&value))
        {
            return Ok(id | SCRATCH);
        }
        let bytes = value.as_limbs().len().saturating_mul(8);
        self.fresh_payload = self.fresh_payload.saturating_add(bytes);
        if self.fresh_payload > self.meta.max_payload {
            return Err(Fail::Nodes.into());
        }
        let id = admit(self.fresh_nats.len(), self.max_scratch)?;
        self.fresh_nats.push(value);
        self.known_fresh_nats.add(hash, id);
        Ok(id | SCRATCH)
    }
}

fn find(base: &Base, scratch: &Base, levels: &[u32], id: TermId) -> Option<Measured> {
    base.measured(id.0).or_else(|| {
        let at = id.scratch_index()?;
        Some(Measured {
            level: *levels.get(at)?,
            ..scratch.measured(id.0 ^ SCRATCH)?
        })
    })
}
