use alloc::boxed::Box;
use alloc::vec::Vec;
use core::ops::Range;

use super::{FAR, FLAGS, Measured, Meta, Node, Ranges, SIZE_BITS, SIZE_MAX, Term, TermId};
use crate::level::{LevelId, NameId};
use crate::nbe::table::{index, split};

const ID_BITS: u32 = 27;
const ID_END: u32 = 1 << ID_BITS;
const RECENT: u32 = 1 << 8;
const LEFT: u64 = 1 << 35;
const TAG_AT: u32 = 36;
const ESCAPE: u32 = 3;
const SIZE_AT: u32 = 38;
const INFO_AT: u32 = 46;
const SEEN_AT: u64 = 1 << 62;
const BLOCK_BITS: u32 = 16;
const LOCAL: u32 = (1 << BLOCK_BITS) - 1;
const SLOTS: usize = 1 << 17;
const PROBES: usize = 8;

const BVAR: u32 = 0;
const FVAR: u32 = 1;
const SORT: u32 = 2;
const CONST: u32 = 3;
const APP: u32 = 4;
const LAM: u32 = 5;
const PI: u32 = 6;
const LET: u32 = 7;
const NAT: u32 = 8;
const STR: u32 = 9;
const BYTES: u32 = 10;
const PROJ: u32 = 11;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(transparent)]
pub(super) struct PackedTerm(u64);

const _: () = assert!(core::mem::size_of::<PackedTerm>() == 8);

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[repr(C)]
struct Info {
    mask: u32,
    params: u32,
}

const _: () = assert!(core::mem::size_of::<Info>() == 8);

type Pair = [u32; 2];
type Triple = [u32; 3];

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Layout {
    Inline(u64),
    Pair(u32, Pair),
    Triple(u32, Triple),
}

#[inline]
fn escape(subtag: u32, payload: u32) -> u64 {
    u64::from(ESCAPE).wrapping_shl(TAG_AT)
        | u64::from(subtag).wrapping_shl(u32::BITS)
        | u64::from(payload)
}

#[inline]
fn link(at: u32, kind: u32, left: u32, right: u32) -> Option<Layout> {
    let (first, second) = (at.checked_sub(left)?, at.checked_sub(right)?);
    let (first, second) = (first.checked_sub(1)?, second.checked_sub(1)?);
    let tag = u64::from(kind.wrapping_sub(APP)).wrapping_shl(TAG_AT);
    let word =
        |far: u32, recent: u32| tag | u64::from(recent).wrapping_shl(ID_BITS) | u64::from(far);
    Some(if second < RECENT && left < ID_END {
        Layout::Inline(word(left, second))
    } else if first < RECENT && right < ID_END {
        Layout::Inline(word(right, first) | LEFT)
    } else {
        Layout::Pair(kind, [left, right])
    })
}

fn layout(at: u32, node: Node) -> Option<Layout> {
    Some(match node {
        Node::BVar(idx) => Layout::Inline(escape(BVAR, idx)),
        Node::FVar { id, level } => Layout::Pair(FVAR, [id, level]),
        Node::Sort(level) => Layout::Inline(escape(SORT, level.0)),
        Node::Const { name, levels } => Layout::Pair(CONST, [name.0, levels]),
        Node::App(f, x) => link(at, APP, f.0, x.0)?,
        Node::Lam(ty, body) => link(at, LAM, ty.0, body.0)?,
        Node::Pi(ty, body) => link(at, PI, ty.0, body.0)?,
        Node::Let(ty, value, body) => {
            if ty.0.max(value.0).max(body.0) >= at {
                return None;
            }
            Layout::Triple(LET, [ty.0, value.0, body.0])
        }
        Node::Nat(id) => Layout::Inline(escape(NAT, id)),
        Node::Str(id) => Layout::Inline(escape(STR, id)),
        Node::Bytes(id) => Layout::Inline(escape(BYTES, id)),
        Node::Proj { name, idx, value } => {
            if value.0 >= at {
                return None;
            }
            Layout::Triple(PROJ, [name.0, idx, value.0])
        }
    })
}

impl PackedTerm {
    #[inline]
    fn seal(body: u64, size: u32, info: u32, flags: u32) -> Self {
        Self(
            body | u64::from(size).wrapping_shl(SIZE_AT)
                | u64::from(info).wrapping_shl(INFO_AT)
                | u64::from(flags).wrapping_shl(u32::BITS),
        )
    }

    #[inline]
    fn high(self) -> u32 {
        split(self.0).0
    }

    #[inline]
    fn low(self) -> u32 {
        split(self.0).1
    }

    #[inline]
    fn tag(self) -> u32 {
        self.high().wrapping_shr(TAG_AT.wrapping_sub(u32::BITS)) & ESCAPE
    }

    #[inline]
    pub(super) fn size(self) -> u32 {
        self.high().wrapping_shr(SIZE_AT.wrapping_sub(u32::BITS)) & SIZE_MAX
    }

    #[inline]
    fn info(self) -> u32 {
        self.high().wrapping_shr(INFO_AT.wrapping_sub(u32::BITS)) & LOCAL
    }

    #[inline]
    pub(super) fn flags(self) -> u32 {
        self.high() & FLAGS
    }

    #[inline]
    const fn refer(&mut self) {
        self.0 |= SEEN_AT | (self.0 & SEEN_AT).wrapping_shl(1);
    }

    #[inline]
    fn linked(self, at: u32) -> Option<Node> {
        let tag = self.tag();
        if tag == ESCAPE {
            return None;
        }
        let far = self.low() & ID_END.wrapping_sub(1);
        let (delta, _) = split(self.0.wrapping_shl(u32::BITS.wrapping_sub(ID_BITS)));
        let recent = at
            .wrapping_sub(delta & RECENT.wrapping_sub(1))
            .wrapping_sub(1);
        let (left, right) = if self.0 & LEFT == 0 {
            (TermId(far), TermId(recent))
        } else {
            (TermId(recent), TermId(far))
        };
        Some(match tag {
            0 => Node::App(left, right),
            1 => Node::Lam(left, right),
            _ => Node::Pi(left, right),
        })
    }
}

#[inline]
const fn block_of(at: u32) -> u32 {
    at.wrapping_shr(BLOCK_BITS)
}

#[derive(Clone, Debug, Default)]
struct InfoBuilder {
    slots: Option<Box<[u32; SLOTS]>>,
}

impl InfoBuilder {
    #[inline]
    fn reserve(&mut self) -> Option<()> {
        if self.slots.is_none() {
            self.allocate()?;
        }
        Some(())
    }

    #[cold]
    #[inline(never)]
    fn allocate(&mut self) -> Option<()> {
        let mut slots = Vec::new();
        slots.try_reserve_exact(SLOTS).ok()?;
        slots.resize(SLOTS, 0);
        self.slots = Some(slots.into_boxed_slice().try_into().ok()?);
        Some(())
    }

    #[inline]
    fn intern(&mut self, infos: &mut Vec<Info>, start: u32, block: u32, info: Info) -> Option<u32> {
        let slots = self.slots.as_deref_mut()?;
        let mixed = info.mask.wrapping_mul(0x9e37_79b1) ^ info.params.wrapping_mul(0x85eb_ca6b);
        let home = index(mixed ^ mixed.wrapping_shr(16));
        let owner = block.wrapping_add(1);
        let next = u32::try_from(infos.len()).ok()?.checked_sub(start)?;
        if next > LOCAL {
            return None;
        }
        for step in 0..PROBES {
            let slot = slots.get_mut(home.wrapping_add(step) & SLOTS.wrapping_sub(1))?;
            if slot.wrapping_shr(BLOCK_BITS) != owner {
                *slot = owner.wrapping_shl(BLOCK_BITS) | next;
                break;
            }
            let local = *slot & LOCAL;
            if infos.get(index(start.wrapping_add(local))) == Some(&info) {
                return Some(local);
            }
        }
        infos.push(info);
        Some(next)
    }
}

#[derive(Clone, Debug, Default)]
pub struct Base {
    words: Vec<PackedTerm>,
    pairs: Vec<Pair>,
    triples: Vec<Triple>,
    infos: Vec<Info>,
    starts: Vec<u32>,
    build: InfoBuilder,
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
    pub(super) fn node_of(&self, at: u32, word: PackedTerm) -> Option<Node> {
        word.linked(at).or_else(|| self.escaped(word))
    }

    #[inline]
    fn escaped(&self, word: PackedTerm) -> Option<Node> {
        let payload = word.low();
        let pair = || self.pairs.get(index(payload)).copied();
        let triple = || self.triples.get(index(payload)).copied();
        Some(match word.high() & 15 {
            BVAR => Node::BVar(payload),
            FVAR => {
                let [id, level] = pair()?;
                Node::FVar { id, level }
            }
            SORT => Node::Sort(LevelId(payload)),
            CONST => {
                let [name, levels] = pair()?;
                Node::Const {
                    name: NameId(name),
                    levels,
                }
            }
            APP => {
                let [f, x] = pair()?;
                Node::App(TermId(f), TermId(x))
            }
            LAM => {
                let [ty, body] = pair()?;
                Node::Lam(TermId(ty), TermId(body))
            }
            PI => {
                let [ty, body] = pair()?;
                Node::Pi(TermId(ty), TermId(body))
            }
            LET => {
                let [ty, value, body] = triple()?;
                Node::Let(TermId(ty), TermId(value), TermId(body))
            }
            NAT => Node::Nat(payload),
            STR => Node::Str(payload),
            BYTES => Node::Bytes(payload),
            PROJ => {
                let [name, idx, value] = triple()?;
                Node::Proj {
                    name: NameId(name),
                    idx,
                    value: TermId(value),
                }
            }
            _ => return None,
        })
    }

    #[inline]
    fn info_of(&self, at: u32, word: PackedTerm) -> Option<Info> {
        let start = self.starts.get(index(block_of(at)))?;
        self.infos
            .get(index(start.wrapping_add(word.info())))
            .copied()
    }

    #[inline]
    pub(super) fn facts_of(&self, at: u32, word: PackedTerm) -> Option<(u32, u32)> {
        let info = self.info_of(at, word)?;
        Some((
            info.mask,
            word.flags() | info.params.wrapping_shl(SIZE_BITS) | word.size(),
        ))
    }

    #[inline]
    pub(super) fn open(&self, at: u32, word: PackedTerm) -> Option<Term> {
        let (mask, shape) = self.facts_of(at, word)?;
        Some(Term {
            node: self.node_of(at, word)?,
            mask,
            shape,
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
        self.node_of(at, *self.words.get(index(at))?)
    }

    pub(in crate::nbe) fn rows(&self, range: Range<usize>) -> impl Iterator<Item = (u32, Term)> {
        let start = u32::try_from(range.start).unwrap_or(u32::MAX);
        let own = self.words.get(range).unwrap_or_default();
        let mut block = u32::MAX;
        let mut infos: &[Info] = &[];
        (start..).zip(own).map_while(move |(at, &word)| {
            if block_of(at) != block {
                block = block_of(at);
                infos = self.infos.get(index(*self.starts.get(index(block))?)..)?;
            }
            let info = infos.get(index(word.info()))?;
            Some((
                at,
                Term {
                    node: self.node_of(at, word)?,
                    mask: info.mask,
                    shape: word.flags() | info.params.wrapping_shl(SIZE_BITS) | word.size(),
                },
            ))
        })
    }

    #[must_use]
    #[inline]
    pub fn range(&self, at: u32, term: &Term) -> u32 {
        self.ranges.of(at, term.mask)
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
            seen |= self.words.get(index(at)).map_or(0, |word| word.0);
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
        self.pairs.try_reserve(more).ok()?;
        self.triples.try_reserve(1).ok()?;
        self.infos.try_reserve(more).ok()?;
        self.starts.try_reserve(1).ok()?;
        self.ranges.reserve(self.words.len(), more)?;
        self.build.reserve()
    }

    #[inline]
    fn describe(&mut self, at: u32, info: Info, near: [(u32, PackedTerm, Info); 2]) -> Option<u32> {
        let block = block_of(at);
        for (id, word, known) in near {
            if known == info && block_of(id) == block {
                return Some(word.info());
            }
        }
        self.enter(at, info)
    }

    #[inline]
    fn enter(&mut self, at: u32, info: Info) -> Option<u32> {
        let block = block_of(at);
        let start = if let Some(&start) = self.starts.get(index(block)) {
            start
        } else {
            let start = u32::try_from(self.infos.len()).ok()?;
            self.starts.push(start);
            start
        };
        self.build.intern(&mut self.infos, start, block, info)
    }

    #[inline]
    fn publish(&mut self, layout: Layout, size: u32, info: u32, flags: u32) -> Option<()> {
        let body = match layout {
            Layout::Inline(body) => body,
            Layout::Pair(subtag, pair) => {
                let row = u32::try_from(self.pairs.len()).ok()?;
                self.pairs.push(pair);
                escape(subtag, row)
            }
            Layout::Triple(subtag, triple) => {
                let row = u32::try_from(self.triples.len()).ok()?;
                self.triples.push(triple);
                escape(subtag, row)
            }
        };
        self.words.push(PackedTerm::seal(body, size, info, flags));
        Some(())
    }

    pub(in crate::nbe) fn push(&mut self, made: &Measured) -> Option<()> {
        self.reserve(1)?;
        let at = u32::try_from(self.words.len()).ok()?;
        let term = &made.term;
        let layout = layout(at, term.node)?;
        let info = Info {
            mask: term.mask,
            params: term.params(),
        };
        let info = self.enter(at, info)?;
        if term.uses_far() {
            self.ranges.mark(index(at), made.range)?;
        }
        self.publish(layout, term.size(), info, term.shape & FLAGS)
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
        let (one, two) = (self.info_of(left, first)?, self.info_of(right, second)?);
        let binds = kind != APP;
        let inner = if binds {
            two.mask.wrapping_shr(1) | two.mask & FAR
        } else {
            two.mask
        };
        let mut mask = one.mask | inner;
        let params = if one.params == two.params || two.params == 0 {
            one.params
        } else {
            meta.union(one.params, two.params).ok()?
        };
        let size = first
            .size()
            .wrapping_add(second.size())
            .wrapping_add(1)
            .min(SIZE_MAX);
        let layout = link(at, kind, left, right)?;
        let mut range = 0;
        if mask & FAR != 0 {
            range = self
                .ranges
                .of(right, two.mask)
                .saturating_sub(u32::from(binds))
                .max(self.ranges.of(left, one.mask));
            if range < u32::BITS {
                mask &= !FAR;
            }
        }
        let info = Info { mask, params };
        let info = self.describe(at, info, [(left, first, one), (right, second, two)])?;
        if mask & FAR != 0 {
            self.ranges.mark(index(at), range)?;
        }
        self.publish(layout, size, info, 0)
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
