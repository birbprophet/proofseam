use super::super::super::state::audit::{Site, credit};
use super::super::super::term::{Base, Node, TermId};
use super::super::FAR;
use super::Origins;

const MOST_NEAR: u32 = 31;
const MOST_VISITS: usize = 1 << 12;
const MOST_WAITING: usize = 1 << 8;

type Sides = [Option<(TermId, u32)>; 3];

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) struct Confirmed {
    pub(super) outlines: u64,
    pub(super) spreads: u64,
}

const fn sides(node: Node) -> Sides {
    match node {
        Node::App(f, x, _) => [Some((f, 0)), Some((x, 0)), None],
        Node::Lam(ty, body, _) | Node::Pi(ty, body, _) => [Some((ty, 0)), Some((body, 1)), None],
        Node::Let(ty, value, body) => [Some((ty, 0)), Some((value, 0)), Some((body, 1))],
        Node::Proj { value, .. } => [Some((value, 0)), None, None],
        _ => [None; 3],
    }
}

fn measured(base: &Base, id: u32, node: Node) -> Option<(u32, u32)> {
    let (mut mask, mut range) = (0, 0);
    if let Node::BVar(idx) = node {
        (mask, range) = (1_u32.wrapping_shl(idx.min(MOST_NEAR)), idx.checked_add(1)?);
    }
    for (side, binds) in sides(node).into_iter().flatten() {
        let term = base.get(side.0).filter(|_| side.0 < id)?;
        mask |= term.mask.checked_shr(binds)? | term.mask & FAR;
        range = range.max(base.range(side.0, term).saturating_sub(binds));
    }
    Some(if range > MOST_NEAR {
        (mask, range)
    } else {
        (mask & !FAR, range)
    })
}

fn rank(all: u128, place: u32) -> Option<u32> {
    let own = 1_u128.checked_shl(place)?;
    (all & own != 0).then(|| (all & own.wrapping_sub(1)).count_ones())
}

fn aligned(all: (u128, u128), part: (u128, u128), binds: u32) -> bool {
    let (mut left, mut right) = part;
    while left != 0 && right != 0 {
        let (from, to) = (left.trailing_zeros(), right.trailing_zeros());
        let same = match (from.checked_sub(binds), to.checked_sub(binds)) {
            (None, None) => from == to,
            (Some(from), Some(to)) => {
                let places = (rank(all.0, from), rank(all.1, to));
                places.0.is_some() && places.0 == places.1
            }
            _ => false,
        };
        if !same {
            return false;
        }
        left &= left.wrapping_sub(1);
        right &= right.wrapping_sub(1);
    }
    left == right
}

impl Origins {
    pub(in crate::nbe) fn audit(&self, base: &Base) {
        let found = self.confirm(base);
        assert!(
            found.is_ok(),
            "cache audit: load-time outlines disagree with the terms they describe: {found:?}"
        );
        if let Ok(found) = found {
            credit(Site::Outline, found.outlines);
            credit(Site::FarMask, found.spreads);
        }
    }

    pub(super) fn confirm(&self, base: &Base) -> Result<Confirmed, TermId> {
        let mut found = Confirmed::default();
        for id in (0..).take(base.len()) {
            self.confirm_term(base, id, &mut found).ok_or(TermId(id))?;
        }
        Ok(found)
    }

    fn confirm_term(&self, base: &Base, id: u32, found: &mut Confirmed) -> Option<()> {
        let (at, term) = (TermId(id), base.get(id)?);
        let (mask, range) = measured(base, id, term.node())?;
        if term.mask != mask || term.uses_far() && base.range(id, term) != range {
            return None;
        }
        if term.uses_far()
            && let Some(own) = self.spread(base, at)
        {
            if own.mask != self.gathered(base, term.node())? || self.spread_at(own.at) != own.mask {
                return None;
            }
            found.spreads = found.spreads.wrapping_add(1);
        }
        let first = self.first(at, term);
        if first != at {
            let origin = self.first(first, base.get(first.0)?);
            if origin != first || !self.renames(base, at, first)? {
                return None;
            }
            found.outlines = found.outlines.wrapping_add(1);
        }
        Some(())
    }

    fn gathered(&self, base: &Base, node: Node) -> Option<u128> {
        if let Node::BVar(idx) = node {
            return 1_u128.checked_shl(idx);
        }
        let mut all = 0;
        for (side, binds) in sides(node).into_iter().flatten() {
            all |= self.captures(base, side)?.checked_shr(binds)?;
        }
        Some(all)
    }

    fn captures(&self, base: &Base, at: TermId) -> Option<u128> {
        self.uses(base, at, base.get(at.0)?)
    }

    fn renames(&self, base: &Base, id: TermId, first: TermId) -> Option<bool> {
        let all = (self.captures(base, id)?, self.captures(base, first)?);
        if all.0.count_ones() != all.1.count_ones() {
            return Some(false);
        }
        let mut waiting = [(id, first, 0_u32); MOST_WAITING];
        let mut count = 1_usize;
        for visit in 0..MOST_VISITS {
            let Some(next) = count.checked_sub(1) else {
                return Some(true);
            };
            count = next;
            let &(own, other, binds) = waiting.get(next)?;
            let (left, right) = (base.get(own.0)?, base.get(other.0)?);
            let (node, known) = (left.node(), right.node());
            let bound = matches!((node, known), (Node::BVar(_), Node::BVar(_)));
            if visit != 0 && (bound || self.first(own, left) == self.first(other, right)) {
                let part = (self.captures(base, own)?, self.captures(base, other)?);
                if !aligned(all, part, binds) {
                    return Some(false);
                }
                continue;
            }
            let same = match (node, known) {
                (Node::App(..), Node::App(..))
                | (Node::Lam(..), Node::Lam(..))
                | (Node::Pi(..), Node::Pi(..))
                | (Node::Let(..), Node::Let(..)) => true,
                (
                    Node::Proj { name, idx, .. },
                    Node::Proj {
                        name: other,
                        idx: at,
                        ..
                    },
                ) => (name, idx) == (other, at),
                _ => return Some(node == known),
            };
            if !same {
                return Some(false);
            }
            for pair in sides(node).into_iter().zip(sides(known)) {
                if let (Some((own, under)), Some((other, _))) = pair {
                    *waiting.get_mut(count)? = (own, other, binds.checked_add(under)?);
                    count = count.checked_add(1)?;
                }
            }
        }
        None
    }
}

#[cfg(test)]
mod audit_test;
