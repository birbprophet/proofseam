use super::super::copies::VARIABLE;
use super::super::value::Reach;
use super::{FAR, TermId};
use crate::level::{LevelId, NameId};

const SIZE_BITS: u32 = 7;
pub(in crate::nbe) const SIZE_MAX: u32 = (1 << SIZE_BITS) - 1;
const COPIED: u32 = 1 << SIZE_BITS;
const PARAMS_AT: u32 = 8;
pub(super) const PARAMS_MAX: u32 = (1 << 22) - 1;
const PARAMS: u32 = PARAMS_MAX << PARAMS_AT;
const SEEN: u32 = 1 << 30;
const SHARED: u32 = 1 << 31;

#[derive(Clone, Copy, Debug, Eq)]
pub struct First(u32);

impl First {
    pub const UNSET: Self = Self(0);
}

impl PartialEq for First {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Node {
    BVar(u32),
    FVar {
        id: u32,
        level: Reach,
    },
    Sort(LevelId),
    Const {
        name: NameId,
        levels: u32,
    },
    App(TermId, TermId, First),
    Lam(TermId, TermId, First),
    Pi(TermId, TermId, First),
    Let(TermId, TermId, TermId),
    Nat(u32),
    Str(u32),
    Bytes(u32),
    Proj {
        name: NameId,
        idx: u32,
        value: TermId,
    },
}

const _: () = assert!(core::mem::size_of::<Node>() <= 16);

impl Node {
    #[must_use]
    #[inline]
    pub const fn app(function: TermId, arg: TermId) -> Self {
        Self::App(function, arg, First::UNSET)
    }

    #[must_use]
    #[inline]
    pub const fn lam(ty: TermId, body: TermId) -> Self {
        Self::Lam(ty, body, First::UNSET)
    }

    #[must_use]
    #[inline]
    pub const fn pi(ty: TermId, body: TermId) -> Self {
        Self::Pi(ty, body, First::UNSET)
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Term {
    node: Node,
    pub mask: u32,
    shape: u32,
}

const _: () = assert!(core::mem::size_of::<Term>() <= 24);

pub(in crate::nbe) const ASIDE: u32 = u32::MAX;
pub(in crate::nbe) const PENDING: u32 = 1 << 31;
pub(in crate::nbe) const SETTLED: u32 = PENDING | 1 << 30;
pub(in crate::nbe) const QUEUED: u32 = 1 << 29;
pub(in crate::nbe) const USED: u32 = ASIDE - 1;
pub(in crate::nbe) const FRESH: u32 = ASIDE - 2;

impl Term {
    #[must_use]
    #[inline]
    pub(in crate::nbe) const fn new(node: Node, mask: u32, params: u32, size: u32) -> Self {
        let size = if size < SIZE_MAX { size } else { SIZE_MAX };
        Self {
            node,
            mask,
            shape: params.wrapping_shl(PARAMS_AT) | size,
        }
    }

    #[must_use]
    #[inline]
    pub(super) const fn shape(&self) -> u32 {
        self.shape & (PARAMS | SIZE_MAX)
    }

    #[inline]
    pub(super) const fn alike_params(left: u32, right: u32) -> bool {
        left ^ right <= SIZE_MAX || right <= SIZE_MAX
    }

    #[inline]
    pub(super) const fn params_in(shape: u32) -> u32 {
        (shape & PARAMS).wrapping_shr(PARAMS_AT)
    }

    #[inline]
    pub(super) const fn with_params(shape: u32, params: u32) -> u32 {
        params.wrapping_shl(PARAMS_AT) | shape & SIZE_MAX
    }

    #[inline]
    pub(super) const fn grown(shape: u32, other: u32) -> u32 {
        let next = shape.wrapping_add(other & SIZE_MAX).wrapping_add(1);
        if next ^ shape <= SIZE_MAX {
            next
        } else {
            shape | SIZE_MAX
        }
    }

    #[must_use]
    #[inline]
    pub(super) const fn shaped(node: Node, mask: u32, shape: u32) -> Self {
        Self { node, mask, shape }
    }

    #[cfg(test)]
    #[must_use]
    pub(in crate::nbe) const fn for_test(node: Node, mask: u32) -> Self {
        Self::new(node, mask, 0, 0)
    }

    #[must_use]
    #[inline]
    pub const fn node(&self) -> Node {
        self.node
    }

    #[must_use]
    #[inline]
    pub const fn params(&self) -> u32 {
        Self::params_in(self.shape)
    }

    #[must_use]
    #[inline]
    pub const fn size(&self) -> u32 {
        self.shape & SIZE_MAX
    }

    #[must_use]
    #[inline]
    pub const fn closed(&self) -> bool {
        self.mask == 0
    }

    #[must_use]
    #[inline]
    pub const fn shared(&self) -> bool {
        self.shape & SHARED != 0
    }

    #[must_use]
    #[inline]
    pub const fn uses_far(&self) -> bool {
        self.mask & FAR != 0
    }

    #[must_use]
    #[inline]
    pub const fn uses_bound(&self) -> bool {
        self.mask & 1 != 0
    }

    #[inline]
    pub(super) const fn share(&mut self) {
        self.shape |= SHARED;
    }

    #[inline]
    pub(super) const fn refer(&mut self) {
        self.shape |= SEEN | (self.shape & SEEN).wrapping_shl(1);
    }

    #[must_use]
    #[inline]
    pub(in crate::nbe) const fn projects(&self) -> bool {
        matches!(self.node, Node::Proj { .. })
    }

    #[must_use]
    #[inline]
    pub(in crate::nbe) const fn copied(&self) -> bool {
        self.shape & COPIED != 0
    }

    #[inline]
    pub(in crate::nbe) const fn mark(&mut self) {
        self.shape |= COPIED;
    }

    #[inline]
    pub(in crate::nbe) const fn assign(&mut self, state: u32) {
        if let Node::App(_, _, first) | Node::Lam(_, _, first) | Node::Pi(_, _, first) =
            &mut self.node
        {
            *first = First(state);
        }
    }

    #[must_use]
    #[inline]
    pub(in crate::nbe) const fn first(&self, id: u32) -> u32 {
        match self.node {
            Node::App(_, _, own) | Node::Lam(_, _, own) | Node::Pi(_, _, own)
                if own.0.wrapping_sub(1) < PENDING - 1 =>
            {
                own.0
            }
            _ => id,
        }
    }

    #[must_use]
    #[inline]
    pub(in crate::nbe) const fn state(&self, id: u32) -> u32 {
        match self.node {
            Node::App(_, _, own) | Node::Lam(_, _, own) | Node::Pi(_, _, own) => own.0,
            Node::BVar(_) => VARIABLE,
            Node::Proj { .. } if !self.closed() => ASIDE,
            _ => id,
        }
    }

    #[must_use]
    #[inline]
    pub(in crate::nbe) const fn waiting(&self) -> u32 {
        match self.node {
            Node::App(_, _, own) | Node::Lam(_, _, own) | Node::Pi(_, _, own) => own.0,
            Node::Proj { .. } if !self.closed() => ASIDE,
            _ => 0,
        }
    }

    #[must_use]
    #[inline]
    pub(in crate::nbe) const fn is_pending(state: u32) -> bool {
        state ^ PENDING < SETTLED ^ PENDING
    }

    #[must_use]
    #[inline]
    pub(in crate::nbe) const fn rank_in(state: u32) -> u32 {
        if Self::is_pending(state) {
            state & (QUEUED - 1)
        } else {
            0
        }
    }
}
