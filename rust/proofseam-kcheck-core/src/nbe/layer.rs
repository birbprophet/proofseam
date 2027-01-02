use alloc::vec;
use alloc::vec::Vec;

use super::table::{Interner, hash1, index, pair, stacked};
use super::term::spare;
use crate::level::{LevelId, NameId};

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
    own: Vec<Vec<T>>,
    known: Interner,
}

fn hash_list<T: Id>(list: &[T]) -> u32 {
    list.iter()
        .fold(0, |state, &id| hash1(pair(state, id.number())))
}

impl<'a, T: Id> Layer<'a, T> {
    #[must_use]
    pub fn new() -> Self {
        Self {
            below: None,
            start: 0,
            own: vec![Vec::new()],
            known: Interner::new(),
        }
    }

    #[must_use]
    pub const fn over(below: &'a Layer<'static, T>) -> Self {
        Self {
            below: Some(below),
            start: below.len(),
            own: Vec::new(),
            known: Interner::new(),
        }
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
        let below = self.below.map_or(&[][..], |below| &below.own);
        stacked(below, &self.own, index(id)).map(Vec::as_slice)
    }

    #[must_use]
    pub fn find(&self, list: &[T]) -> Option<u32> {
        if list.is_empty() {
            return Some(0);
        }
        let hash = hash_list(list);
        let same = |id| self.get(id) == Some(list);
        self.below
            .and_then(|below| below.known.find(hash, same))
            .or_else(|| self.known.find(hash, same))
    }

    #[must_use]
    pub fn ready(&mut self) -> Option<()> {
        spare(&mut self.own, 1)?;
        self.known.ready()
    }

    #[must_use]
    pub fn add(&mut self, id: u32, list: Vec<T>) -> Option<()> {
        self.ready()?;
        self.known.add(hash_list(&list), id)?;
        self.own.push(list);
        Some(())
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
                    assert!(layer.add(id, list.clone()).is_some());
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
