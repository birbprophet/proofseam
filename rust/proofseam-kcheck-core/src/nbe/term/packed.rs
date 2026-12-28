use alloc::vec::Vec;
use core::ops::Range;

use super::{
    FAR, FLAGS, Facts, Measured, Meta, Node, Ranges, SEEN, SIZE_BITS, SIZE_MAX, Term, TermId,
};
use crate::level::{LevelId, NameId};
use crate::nbe::table::index;

const KIND_AT: u32 = 28;
const FIRST: u32 = (1 << KIND_AT) - 1;
const LOCAL_AT: u32 = 27;
const SECOND: u32 = (1 << LOCAL_AT) - 1;
pub(super) const LOCAL: u32 = !FLAGS & !SECOND;
const LATE: u32 = LOCAL >> LOCAL_AT;
const BLOCK_BITS: u32 = 5;

pub(in crate::nbe) const APP: u32 = 0;
pub(in crate::nbe) const LAM: u32 = 1;
pub(in crate::nbe) const PI: u32 = 2;
pub(in crate::nbe) const BVAR: u32 = 3;
const FVAR: u32 = 4;
const SORT: u32 = 5;
const CONST: u32 = 6;
const NAT: u32 = 7;
const STR: u32 = 8;
const BYTES: u32 = 9;
pub(in crate::nbe) const LET: u32 = 10;
pub(in crate::nbe) const PROJ: u32 = 11;
const WIDE: u32 = 15;

type Aside = [u32; 3];
pub(in crate::nbe) type Parts = [u32; 4];

#[inline]
pub(super) const fn node([kind, first, second, third]: Parts) -> Option<Node> {
    Some(match kind {
        APP => Node::App(TermId(first), TermId(second)),
        LAM => Node::Lam(TermId(first), TermId(second)),
        PI => Node::Pi(TermId(first), TermId(second)),
        BVAR => Node::BVar(first),
        FVAR => Node::FVar {
            id: first,
            level: second,
        },
        SORT => Node::Sort(LevelId(first)),
        CONST => Node::Const {
            name: NameId(first),
            levels: second,
        },
        NAT => Node::Nat(first),
        STR => Node::Str(first),
        BYTES => Node::Bytes(first),
        LET => Node::Let(TermId(first), TermId(second), TermId(third)),
        PROJ => Node::Proj {
            name: NameId(first),
            idx: second,
            value: TermId(third),
        },
        _ => return None,
    })
}

pub(super) const fn parts(node: Node) -> Parts {
    match node {
        Node::App(f, x) => [APP, f.0, x.0, 0],
        Node::Lam(ty, body) => [LAM, ty.0, body.0, 0],
        Node::Pi(ty, body) => [PI, ty.0, body.0, 0],
        Node::BVar(idx) => [BVAR, idx, 0, 0],
        Node::FVar { id, level } => [FVAR, id, level, 0],
        Node::Sort(level) => [SORT, level.0, 0, 0],
        Node::Const { name, levels } => [CONST, name.0, levels, 0],
        Node::Nat(id) => [NAT, id, 0, 0],
        Node::Str(id) => [STR, id, 0, 0],
        Node::Bytes(id) => [BYTES, id, 0, 0],
        Node::Let(ty, value, body) => [LET, ty.0, value.0, body.0],
        Node::Proj { name, idx, value } => [PROJ, name.0, idx, value.0],
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(C)]
pub(super) struct PackedTerm {
    left: u32,
    right: u32,
    mask: u32,
}

const _: () = assert!(core::mem::size_of::<PackedTerm>() == 12);

impl PackedTerm {
    #[inline]
    const fn new(kind: u32, first: u32, second: u32) -> Self {
        Self {
            left: kind.wrapping_shl(KIND_AT) | first,
            right: second,
            mask: 0,
        }
    }

    #[inline]
    const fn kind(self) -> u32 {
        self.left.wrapping_shr(KIND_AT)
    }

    #[inline]
    pub(super) const fn parts(self) -> Option<Parts> {
        if self.kind() < LET {
            Some([self.kind(), self.left & FIRST, self.right & SECOND, 0])
        } else {
            None
        }
    }

    #[inline]
    const fn local(self) -> u32 {
        (self.right & LOCAL).wrapping_shr(LOCAL_AT)
    }

    #[inline]
    pub(super) const fn facts(self) -> Facts {
        Facts {
            mask: self.mask,
            marks: self.right,
        }
    }

    #[inline]
    const fn refer(&mut self) {
        self.right |= SEEN | (self.right & SEEN).wrapping_shl(1);
    }
}

#[inline]
const fn couple(kind: u32, first: u32, second: u32) -> (PackedTerm, Option<Aside>) {
    if first <= FIRST && second <= SECOND {
        (PackedTerm::new(kind, first, second), None)
    } else {
        beside(kind, [first, second, 0])
    }
}

#[inline]
const fn beside(kind: u32, aside: Aside) -> (PackedTerm, Option<Aside>) {
    (PackedTerm::new(WIDE, kind, 0), Some(aside))
}

fn pack(at: u32, node: Node) -> Option<(PackedTerm, Option<Aside>)> {
    let [kind, first, second, third] = parts(node);
    let above = match kind {
        APP | LAM | PI => first.max(second),
        LET => first.max(second).max(third),
        PROJ => third,
        _ => return Some(couple(kind, first, second)),
    };
    if above >= at {
        return None;
    }
    Some(match kind {
        LET | PROJ => beside(kind, [first, second, third]),
        _ => couple(kind, first, second),
    })
}

#[derive(Clone, Debug, Default)]
struct Sets {
    starts: Vec<u32>,
    rows: Vec<u32>,
    late: Vec<(u32, u32)>,
}

impl Sets {
    #[inline]
    fn reserve(&mut self, more: usize) -> Option<()> {
        self.starts.try_reserve(more).ok()?;
        self.rows.try_reserve(more).ok()?;
        self.late.try_reserve(more).ok()
    }

    #[inline]
    fn get(&self, at: u32, local: u32) -> Option<u32> {
        match local {
            0 => Some(0),
            LATE => self.outside(at),
            _ => {
                let start = *self.starts.get(index(at.wrapping_shr(BLOCK_BITS)))?;
                let row = start.wrapping_add(local).wrapping_sub(1);
                self.rows.get(index(row)).copied()
            }
        }
    }

    #[cold]
    #[inline(never)]
    fn outside(&self, at: u32) -> Option<u32> {
        let found = self.late.binary_search_by_key(&at, |&(owner, _)| owner);
        self.late.get(found.ok()?).map(|&(_, params)| params)
    }

    #[inline]
    fn blend(
        &mut self,
        meta: &mut Meta<'_>,
        at: u32,
        (left, first): (u32, u32),
        (right, second): (u32, u32),
    ) -> Option<u32> {
        let near = |id: u32, local| (id ^ at) >> BLOCK_BITS == 0 && local != LATE;
        if second == 0 {
            if first == 0 || near(left, first) {
                return Some(first);
            }
            let params = self.get(left, first)?;
            return self.enter(at, params);
        }
        if first == 0 {
            if near(right, second) {
                return Some(second);
            }
            let params = self.get(right, second)?;
            return self.enter(at, params);
        }
        let (one, two) = (self.get(left, first)?, self.get(right, second)?);
        if one != two {
            let params = meta.union(one, two).ok()?;
            return self.enter(at, params);
        }
        if near(right, second) {
            return Some(second);
        }
        if near(left, first) {
            return Some(first);
        }
        self.enter(at, one)
    }

    #[inline]
    fn open(&mut self, at: u32) -> Option<()> {
        if at.trailing_zeros() >= BLOCK_BITS
            && index(at.wrapping_shr(BLOCK_BITS)) >= self.starts.len()
        {
            self.starts.push(u32::try_from(self.rows.len()).ok()?);
        }
        Some(())
    }

    #[inline]
    fn enter(&mut self, at: u32, params: u32) -> Option<u32> {
        if params == 0 {
            return Some(0);
        }
        let own = self.rows.get(index(*self.starts.last()?)..)?;
        let found = own.iter().position(|&known| known == params);
        let local = u32::try_from(found.unwrap_or(own.len()))
            .ok()?
            .wrapping_add(1);
        if local >= LATE {
            self.late.push((at, params));
            return Some(LATE);
        }
        if found.is_none() {
            self.rows.push(params);
        }
        Some(local)
    }
}

#[derive(Clone, Debug, Default)]
pub struct Base {
    words: Vec<PackedTerm>,
    sizes: Vec<u8>,
    asides: Vec<Aside>,
    sets: Sets,
    ranges: Ranges,
}

impl Base {
    #[must_use]
    pub const fn len(&self) -> usize {
        self.words.len()
    }

    #[inline]
    pub(super) fn words(&self) -> &[PackedTerm] {
        &self.words
    }

    #[inline]
    pub(super) fn node_of(&self, word: PackedTerm) -> Option<Node> {
        node(self.parts_of(word)?)
    }

    #[inline]
    fn parts_of(&self, word: PackedTerm) -> Option<Parts> {
        if let Some(parts) = word.parts() {
            return Some(parts);
        }
        self.beside(word)
    }

    #[inline(never)]
    pub(super) fn beside(&self, word: PackedTerm) -> Option<Parts> {
        let first = word.left & FIRST;
        if word.kind() != WIDE || first & 15 > PROJ {
            return None;
        }
        let row = first.wrapping_shr(4).wrapping_shl(LOCAL_AT) | word.right & SECOND;
        let &[one, two, three] = self.asides.get(index(row))?;
        Some([first & 15, one, two, three])
    }

    #[inline]
    pub(super) fn holds(&self, word: PackedTerm) -> bool {
        word.kind() < LET || self.beside(word).is_some()
    }

    #[inline]
    pub(super) fn size(&self, at: u32) -> Option<u32> {
        self.sizes.get(index(at)).copied().map(u32::from)
    }

    #[inline]
    pub(super) fn params(&self, at: u32, word: PackedTerm) -> Option<u32> {
        self.sets.get(at, word.local())
    }

    #[inline]
    pub(super) const fn shape(word: PackedTerm, params: u32, size: u32) -> u32 {
        params.wrapping_shl(SIZE_BITS) | word.right & FLAGS | size
    }

    #[inline]
    pub(super) fn open(&self, at: u32, word: PackedTerm) -> Option<Term> {
        Some(Term {
            node: self.node_of(word)?,
            mask: word.mask,
            shape: Self::shape(word, self.params(at, word)?, self.size(at)?),
        })
    }

    #[must_use]
    #[inline]
    pub fn get(&self, at: u32) -> Option<Term> {
        self.open(at, *self.words.get(index(at))?)
    }

    #[must_use]
    #[inline]
    pub fn node(&self, at: u32) -> Option<Node> {
        self.node_of(*self.words.get(index(at))?)
    }

    #[inline]
    pub(in crate::nbe) fn row(&self, at: u32) -> Option<(Parts, u32)> {
        let &word = self.words.get(index(at))?;
        Some((self.parts_of(word)?, word.mask))
    }

    #[inline]
    pub(in crate::nbe) fn rows(
        &self,
        range: Range<usize>,
    ) -> impl Iterator<Item = (u32, (Parts, u32))> {
        let start = u32::try_from(range.start).unwrap_or(u32::MAX);
        let own = self.words.get(range).unwrap_or_default();
        (start..)
            .zip(own)
            .map_while(|(at, &word)| Some((at, (self.parts_of(word)?, word.mask))))
    }

    #[must_use]
    #[inline]
    pub fn range(&self, at: u32, term: &Term) -> u32 {
        self.ranges.of(at, term.mask)
    }

    #[inline]
    pub(super) fn reach(&self, at: u32) -> u32 {
        self.ranges.reach(at)
    }

    #[must_use]
    pub fn measured(&self, at: u32) -> Option<Measured> {
        let term = self.get(at)?;
        Some(Measured {
            term,
            range: self.range(at, &term),
            level: 0,
        })
    }

    #[inline]
    pub(in crate::nbe) fn gather(&self, ahead: &[[u32; 2]]) {
        let mut seen = 0;
        for &at in ahead.as_flattened() {
            seen |= self.words.get(index(at)).map_or(0, |word| word.mask);
        }
        core::hint::black_box(seen);
    }

    #[inline]
    pub(in crate::nbe) fn refer(&mut self, at: u32) -> Option<()> {
        self.words.get_mut(index(at))?.refer();
        Some(())
    }

    #[inline]
    pub(in crate::nbe) fn reserve(&mut self, more: usize) -> Option<()> {
        self.words.try_reserve(more).ok()?;
        self.sizes.try_reserve(more).ok()?;
        self.asides.try_reserve(more).ok()?;
        self.sets.reserve(more)?;
        self.ranges.reserve(self.words.len(), more)
    }

    #[inline]
    fn publish(&mut self, row: (PackedTerm, Option<Aside>), facts: Facts, size: u32) -> Option<()> {
        let (mut word, aside) = row;
        let size = u8::try_from(size).ok()?;
        if let Some(aside) = aside {
            let row = u32::try_from(self.asides.len()).ok()?;
            word.left |= row.wrapping_shr(LOCAL_AT).wrapping_shl(4);
            word.right = row & SECOND;
            self.asides.push(aside);
        }
        word.right |= facts.marks;
        word.mask = facts.mask;
        self.words.push(word);
        self.sizes.push(size);
        Some(())
    }

    pub(in crate::nbe) fn push(&mut self, made: &Measured) -> Option<()> {
        self.reserve(1)?;
        let at = u32::try_from(self.words.len()).ok()?;
        let term = &made.term;
        let row = pack(at, term.node)?;
        self.sets.open(at)?;
        let local = self.sets.enter(at, term.params())?;
        if term.uses_far() {
            self.ranges.mark(index(at), made.range)?;
        }
        let facts = Facts {
            mask: term.mask,
            marks: term.shape & FLAGS | local.wrapping_shl(LOCAL_AT),
        };
        self.publish(row, facts, term.size())
    }

    #[inline]
    fn join(&mut self, meta: &mut Meta<'_>, kind: u32, left: u32, right: u32) -> Option<()> {
        let at = u32::try_from(self.words.len()).ok()?;
        let first = self.words.get_mut(index(left))?;
        first.refer();
        let first = *first;
        let second = self.words.get_mut(index(right))?;
        second.refer();
        let second = *second;
        let binds = kind != APP;
        let inner = if binds {
            second.mask.wrapping_shr(1) | second.mask & FAR
        } else {
            second.mask
        };
        let mut mask = first.mask | inner;
        self.sets.open(at)?;
        let (one, two) = ((left, first.local()), (right, second.local()));
        let local = self.sets.blend(meta, at, one, two)?;
        let size = self.size(left)?.wrapping_add(self.size(right)?);
        let size = size.wrapping_add(1).min(SIZE_MAX);
        let row = couple(kind, left, right);
        if mask & FAR != 0 {
            let range = self
                .ranges
                .of(right, second.mask)
                .saturating_sub(u32::from(binds))
                .max(self.ranges.of(left, first.mask));
            if range < u32::BITS {
                mask &= !FAR;
            } else {
                self.ranges.mark(index(at), range)?;
            }
        }
        let marks = local.wrapping_shl(LOCAL_AT);
        self.publish(row, Facts { mask, marks }, size)
    }

    #[inline]
    pub(in crate::nbe) fn apply(&mut self, meta: &mut Meta<'_>, f: u32, x: u32) -> Option<()> {
        self.join(meta, APP, f, x)
    }

    #[inline(never)]
    pub(in crate::nbe) fn bind(
        &mut self,
        meta: &mut Meta<'_>,
        is_forall: bool,
        ty: u32,
        body: u32,
    ) -> Option<()> {
        self.join(meta, if is_forall { PI } else { LAM }, ty, body)
    }
}

#[cfg(test)]
#[path = "packed_test.rs"]
mod packed_test;
