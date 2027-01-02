use super::super::fail::{Code, Fail};
use super::super::recall::{Key, WIDE};
use super::super::table::{Val, hash1, index, pair};
use super::super::term::{Term, TermId};
use super::{FAR, Heap, Reach, Scope, Shape, step};

const SPREAD_WORDS: usize = 1 + 128;

#[inline]
pub(super) fn nearest(mask: u128) -> u32 {
    u32::try_from(mask & u128::from(!FAR)).unwrap_or(0)
}

impl Heap<'_> {
    #[inline(never)]
    pub(super) fn close_spread(
        &mut self,
        (shape, first, level): (Shape, TermId, Reach),
        mask: u128,
        root: u32,
        scope: &Scope,
    ) -> Result<Val, Code> {
        let mut words = [0; SPREAD_WORDS];
        let (used, state) = self.gather_spread(mask, root, scope, &mut words);
        let wanted = words.get(..used).ok_or(Fail::Invalid)?;
        self.intern_close_span(shape, first, wanted, state, level, false)
    }

    fn gather_spread(
        &self,
        mask: u128,
        root: u32,
        scope: &Scope,
        words: &mut [u32; SPREAD_WORDS],
    ) -> (usize, u64) {
        let (mut mask, mut used, mut state) = (mask, 0_usize, u64::from(root));
        let [own, words @ ..] = words;
        *own = root;
        for word in words {
            if mask == 0 {
                break;
            }
            let value = self.read(scope, mask.trailing_zeros());
            *word = value.0;
            state = step(state, value.0);
            used = used.wrapping_add(1);
            mask &= mask.wrapping_sub(1);
        }
        (used.wrapping_add(1), state)
    }

    #[inline(never)]
    pub(super) fn known_spread(
        &self,
        first: TermId,
        mask: u128,
        root: u32,
        scope: &Scope,
    ) -> Option<Val> {
        let mut words = [0; SPREAD_WORDS];
        let (used, state) = self.gather_spread(mask, root, scope, &mut words);
        let wanted = words.get(..used)?;
        self.seek_thunk(first, state, used, &wanted.iter().copied())
    }

    #[inline(never)]
    pub(super) fn fill_spread(
        &self,
        (term, first): (TermId, TermId),
        info: &Term,
        scope: &Scope,
        key: &mut Key,
    ) -> bool {
        let Some(own) = self.terms.spread(term, info) else {
            return false;
        };
        let captures = index(own.mask.count_ones());
        if captures > WIDE.saturating_sub(2) {
            return false;
        }
        let root = if info.params() == 0 { 0 } else { scope.root };
        let [id, base, words @ ..] = &mut key.words;
        (*id, *base) = (first.0.wrapping_add(1), root);
        let (mut mask, mut state) = (own.mask, pair(first.0, root));
        for word in words.iter_mut().take(captures) {
            let value = self.read(scope, mask.trailing_zeros());
            *word = value.0;
            state = step(state, value.0);
            mask &= mask.wrapping_sub(1);
        }
        key.used = captures.wrapping_add(2);
        key.hash = hash1(state);
        true
    }

    #[inline(never)]
    pub(super) fn spread_reach(&self, mask: u128, scope: &Scope, level: Reach) -> Reach {
        let (mut mask, mut level) = (mask, level);
        while mask != 0 {
            let value = self.read(scope, mask.trailing_zeros());
            if value != Val::NONE {
                level = level.max(self.level(value));
            }
            mask &= mask.wrapping_sub(1);
        }
        level
    }

    #[inline(never)]
    pub(super) fn covers_spread(&self, mask: u128, scope: &Scope, at: usize) -> bool {
        let (mut mask, mut at) = (mask, at);
        while mask != 0 {
            at = at.wrapping_add(1);
            if self.pool.get(at) != Some(&self.read(scope, mask.trailing_zeros()).0) {
                return false;
            }
            mask &= mask.wrapping_sub(1);
        }
        true
    }
}
