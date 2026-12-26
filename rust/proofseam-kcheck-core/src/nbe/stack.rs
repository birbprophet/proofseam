use alloc::sync::Arc;
use alloc::vec::Vec;
use core::ops::Range;

#[derive(Clone, Debug)]
pub struct Stack<T, const SIZE: usize> {
    full: Vec<Arc<Vec<T>>>,
    last: Vec<T>,
    sealed: usize,
    most: usize,
}

impl<T, const SIZE: usize> Default for Stack<T, SIZE> {
    fn default() -> Self {
        Self::new()
    }
}

impl<T, const SIZE: usize> Stack<T, SIZE> {
    #[must_use]
    pub const fn new() -> Self {
        Self {
            full: Vec::new(),
            last: Vec::new(),
            sealed: 0,
            most: usize::MAX,
        }
    }

    pub const fn share(&mut self) {
        if self.last.len() <= SIZE {
            self.most = SIZE;
        }
    }

    #[must_use]
    #[inline]
    pub const fn len(&self) -> usize {
        self.sealed.wrapping_add(self.last.len())
    }

    #[must_use]
    #[inline]
    pub fn get(&self, at: usize) -> Option<&T> {
        let recent = self.last.get(at.wrapping_sub(self.sealed));
        if recent.is_some() {
            return recent;
        }
        self.older(at)
    }

    #[inline]
    fn older(&self, at: usize) -> Option<&T> {
        let chunk = self.full.get(at.wrapping_shr(SIZE.trailing_zeros()))?;
        chunk.get(at & SIZE.wrapping_sub(1))
    }

    #[must_use]
    #[inline]
    pub fn over<'t>(&'t self, own: &'t [T], at: usize) -> Option<&'t T> {
        self.get(at)
            .or_else(|| own.get(at.wrapping_sub(self.len())))
    }

    #[inline]
    pub fn recent(&mut self, at: usize) -> Option<&mut T> {
        self.last.get_mut(at.wrapping_sub(self.sealed))
    }

    #[inline]
    pub fn push(&mut self, value: T) {
        if self.last.len() >= self.most {
            self.seal();
        }
        self.last.push(value);
    }

    #[cold]
    #[inline(never)]
    fn seal(&mut self) {
        let next = Vec::with_capacity(SIZE);
        let last = core::mem::replace(&mut self.last, next);
        self.full.push(Arc::new(last));
        self.sealed = self.sealed.wrapping_add(SIZE);
    }

    pub fn extend(&mut self, values: impl IntoIterator<Item = T>) {
        for value in values {
            self.push(value);
        }
    }

    pub fn clear(&mut self) {
        self.full.clear();
        self.last.clear();
        self.sealed = 0;
    }

    #[must_use]
    pub fn chunks(&self) -> Chunks<'_, T, SIZE> {
        let full = self.full.iter();
        let full = full.map_while(|chunk| chunk.as_slice().as_array());
        Chunks {
            full: full.collect(),
            last: &self.last,
            sealed: self.sealed,
        }
    }
}

impl<T: Clone, const SIZE: usize> Stack<T, SIZE> {
    #[inline]
    pub fn alter(&mut self, at: usize) -> Option<&mut T> {
        if at >= self.sealed {
            return self.last.get_mut(at.wrapping_sub(self.sealed));
        }
        let chunk = self.full.get_mut(at.wrapping_shr(SIZE.trailing_zeros()))?;
        Arc::make_mut(chunk).get_mut(at & SIZE.wrapping_sub(1))
    }
}

#[derive(Clone, Debug)]
pub struct Chunks<'a, T, const SIZE: usize> {
    full: Vec<&'a [T; SIZE]>,
    last: &'a [T],
    sealed: usize,
}

impl<'a, T, const SIZE: usize> Chunks<'a, T, SIZE> {
    #[must_use]
    #[inline]
    pub fn get(&self, at: usize) -> Option<&'a T> {
        let recent = self.last.get(at.wrapping_sub(self.sealed));
        if recent.is_some() {
            return recent;
        }
        let chunk = self.full.get(at.wrapping_shr(SIZE.trailing_zeros()))?;
        chunk.get(at & SIZE.wrapping_sub(1))
    }

    pub fn range(&self, range: Range<usize>) -> impl Iterator<Item = &'a T> {
        range.map_while(|at| self.get(at))
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec::Vec;

    use super::Stack;

    #[test]
    fn a_stack_reads_like_one_list_and_its_copies_never_change() {
        let mut state = 0x2545_f491_4f6c_dd1d_u64;
        let mut next = |bound: usize| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            usize::try_from(state % u64::try_from(bound).unwrap_or(1)).unwrap_or(0)
        };
        let (mut altered, mut kept) = (0, 0);
        for _ in 0..60 {
            let mut stack: Stack<usize, 8> = Stack::new();
            if next(3) != 0 {
                stack.share();
            }
            let mut model = Vec::new();
            let mut copies = Vec::new();
            for step in 0..next(200) {
                match next(8) {
                    0 => copies.push((stack.clone(), model.clone())),
                    1 => {
                        let at = next(model.len() + 2);
                        let (found, wanted) = (stack.alter(at), model.get_mut(at));
                        assert_eq!(found, wanted);
                        if let (Some(found), Some(wanted)) = (found, wanted) {
                            (*found, *wanted) = (step, step);
                            altered += 1;
                        }
                    }
                    _ => {
                        stack.push(step);
                        model.push(step);
                    }
                }
            }
            copies.push((stack, model));
            for (stack, model) in &copies {
                kept += 1;
                let chunks = stack.chunks();
                assert_eq!(stack.len(), model.len());
                for at in 0..model.len() + 20 {
                    assert_eq!(stack.get(at), model.get(at));
                    assert_eq!(chunks.get(at), model.get(at));
                    let own = [usize::MAX];
                    let joined = model.iter().chain(&own).nth(at);
                    assert_eq!(stack.over(&own, at), joined);
                }
                let start = next(model.len() + 1);
                let end = start + next(model.len() + 1 - start);
                let wanted = model.iter().skip(start).take(end - start);
                assert!(chunks.range(start..end).eq(wanted));
            }
        }
        assert!(altered > 100 && kept > 200, "{altered} {kept}");
    }
}
