use alloc::vec::Vec;

use super::stack::Stack;
use super::table::{Interner, hash1, index, pair};
use crate::level::{LevelId, NameId};

const LISTS: usize = 1 << 8;

pub trait Id: Copy + Eq + 'static {
    fn number(self) -> u32;
}

impl Id for NameId {
    fn number(self) -> u32 {
        self.0
    }
}

impl Id for LevelId {
    fn number(self) -> u32 {
        self.0
    }
}

#[derive(Clone, Debug)]
pub struct Layer<'a, T: 'static> {
    below: Option<&'a Layer<'static, T>>,
    start: usize,
    own: Stack<Vec<T>, LISTS>,
    known: Interner,
}

fn hash_list<T: Id>(list: &[T]) -> u32 {
    list.iter()
        .fold(0, |state, &id| hash1(pair(state, id.number())))
}

impl<'a, T: Id> Layer<'a, T> {
    #[must_use]
    pub fn new() -> Self {
        let mut known = Interner::new();
        known.add(hash_list::<T>(&[]), 0);
        let mut own = Stack::new();
        own.push(Vec::new());
        Self {
            below: None,
            start: 0,
            own,
            known,
        }
    }

    #[must_use]
    pub const fn over(below: &'a Layer<'static, T>) -> Self {
        Self {
            below: Some(below),
            start: below.len(),
            own: Stack::new(),
            known: Interner::new(),
        }
    }

    pub const fn share(&mut self) {
        self.own.share();
    }

    #[must_use]
    pub const fn len(&self) -> usize {
        self.start.saturating_add(self.own.len())
    }

    #[must_use]
    pub const fn start(&self) -> usize {
        self.start
    }

    #[must_use]
    #[inline]
    pub fn get(&self, id: u32) -> Option<&[T]> {
        let at = index(id);
        let below = self.below.and_then(|below| below.own.get(at));
        let own = below.or_else(|| self.own.get(at.checked_sub(self.start)?));
        own.map(Vec::as_slice)
    }

    #[must_use]
    pub fn find(&self, list: &[T]) -> Option<u32> {
        let hash = hash_list(list);
        let same = |id| self.get(id) == Some(list);
        self.below
            .and_then(|below| below.known.find(hash, same))
            .or_else(|| self.known.find(hash, same))
    }

    pub fn add(&mut self, id: u32, list: Vec<T>) {
        self.known.add(hash_list(&list), id);
        self.own.push(list);
    }

    pub fn forget(&mut self) {
        if self.below.is_some() {
            self.own.clear();
            self.known.clear();
        }
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec::Vec;

    use super::Layer;
    use crate::level::LevelId;

    #[test]
    fn a_stacked_layer_reads_like_one_list_and_forgets_only_its_own() {
        let mut state = 0x2545_f491_4f6c_dd1d_u64;
        let mut next = |bound: u32| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            u32::try_from(state % u64::from(bound)).unwrap_or(0)
        };
        for split in 0..40_u32 {
            let mut below = Layer::new();
            let mut model: Vec<Vec<LevelId>> = Vec::from([Vec::new()]);
            let mut draw = || -> Vec<LevelId> { (0..next(3)).map(|_| LevelId(next(4))).collect() };
            let grow = |layer: &mut Layer<'_, LevelId>, model: &mut Vec<_>, list: Vec<LevelId>| {
                let id = u32::try_from(model.len()).unwrap_or(u32::MAX);
                let known = model.iter().position(|own| *own == list);
                let known = known.and_then(|at| u32::try_from(at).ok());
                assert_eq!(layer.find(&list), known);
                if known.is_none() {
                    layer.add(id, list.clone());
                    model.push(list);
                }
            };
            for _ in 0..split {
                grow(&mut below, &mut model, draw());
            }
            let kept = model.clone();
            let mut above = Layer::over(&below);
            for _ in 0..3 {
                for _ in 0..40 {
                    grow(&mut above, &mut model, draw());
                }
                assert_eq!(above.len(), model.len());
                for (id, list) in (0..).zip(&model) {
                    assert_eq!(above.get(id), Some(list.as_slice()));
                    assert_eq!(above.find(list), Some(id));
                }
                let past = u32::try_from(model.len()).unwrap_or(u32::MAX);
                assert_eq!(above.get(past), None);
                above.forget();
                model.clone_from(&kept);
            }
        }
    }
}
