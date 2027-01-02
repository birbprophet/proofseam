use core::ops::{BitAnd, BitXor};

pub(super) trait Bits: Copy + Eq + BitAnd<Output = Self> + BitXor<Output = Self> {
    const NONE: Self;
    fn count(self) -> u32;
    fn lowest(self) -> u32;
    fn run(self) -> u32;
    fn down(self, by: u32) -> Self;
    fn below(run: u32) -> Self;
    fn up(self, by: u32) -> Self;
    fn until_lowest(self) -> Self;
    fn single(self) -> bool;
}

macro_rules! bits {
    ($($own:ty),*) => {$(
        impl Bits for $own {
            const NONE: Self = 0;

            #[inline]
            fn count(self) -> u32 {
                self.count_ones()
            }

            #[inline]
            fn lowest(self) -> u32 {
                self.trailing_zeros()
            }

            #[inline]
            fn run(self) -> u32 {
                self.trailing_ones()
            }

            #[inline]
            fn down(self, by: u32) -> Self {
                self.wrapping_shr(by)
            }

            #[inline]
            fn below(run: u32) -> Self {
                Self::MAX.wrapping_shr(Self::BITS.wrapping_sub(run))
            }

            #[inline]
            fn up(self, by: u32) -> Self {
                self.wrapping_shl(by)
            }

            #[inline]
            fn until_lowest(self) -> Self {
                self ^ self.wrapping_sub(1)
            }

            #[inline]
            fn single(self) -> bool {
                self.is_power_of_two()
            }
        }
    )*};
}

bits!(u32, u128);

#[derive(Clone, Copy)]
pub(super) struct Renaming<M> {
    all: (M, M),
    from: (u32, u32),
    shifted: bool,
}

impl<M: Bits> Renaming<M> {
    #[inline]
    pub(super) fn new(all: M, other: M) -> Self {
        let from = (all.lowest(), other.lowest());
        Self {
            all: (all, other),
            from,
            shifted: all.down(from.0) == other.down(from.1),
        }
    }

    #[inline]
    pub(super) fn carries(&self, part: M, other: M) -> bool {
        if self.shifted {
            return part.down(self.from.0) == other.down(self.from.1);
        }
        if part.single() && other.single() {
            return place_of(self.all.0, part) == place_of(self.all.1, other);
        }
        part == self.all.0 && other == self.all.1 || self.apart(part, other)
    }

    #[inline(never)]
    fn apart(&self, part: M, other: M) -> bool {
        let (mut all, mut others) = self.all;
        while all != M::NONE && others != M::NONE {
            let (from, to) = (all.lowest(), others.lowest());
            let run = all.down(from).run().min(others.down(to).run());
            let low = M::below(run);
            if (part.down(from) ^ other.down(to)) & low != M::NONE {
                return false;
            }
            (all, others) = (all ^ low.up(from), others ^ low.up(to));
        }
        all == others
    }
}

#[inline]
pub(super) fn place_of<M: Bits>(all: M, part: M) -> u32 {
    (all & part.until_lowest()).count()
}
