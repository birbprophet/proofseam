use std::num::{NonZeroU32, NonZeroU64};

const FALLBACK_32: NonZeroU32 = NonZeroU32::MIN.saturating_add(0x9e37_79b8);
const FALLBACK_64: NonZeroU64 = NonZeroU64::MIN.saturating_add(0xdead_beef_cafe_babd);

pub struct Xorshift32(NonZeroU32);

impl Xorshift32 {
    pub const fn new(seed: u32) -> Self {
        match NonZeroU32::new(seed) {
            Some(state) => Self(state),
            None => Self(FALLBACK_32),
        }
    }

    pub const fn next(&mut self) -> u32 {
        let mut x = self.0.get();
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        *self = Self::new(x);
        self.0.get()
    }
}

pub struct Xorshift64(NonZeroU64);

impl Xorshift64 {
    pub const fn new(seed: u64) -> Self {
        match NonZeroU64::new(seed) {
            Some(state) => Self(state),
            None => Self(FALLBACK_64),
        }
    }

    pub const fn next(&mut self) -> u64 {
        let mut x = self.0.get();
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        *self = Self::new(x);
        self.0.get()
    }
}

pub fn assert_never_stalls(label: &str, mut draw: impl FnMut() -> u64) {
    let mut seen = std::collections::BTreeSet::new();
    for step in 0..64_u32 {
        let value = draw();
        assert_ne!(value, 0, "{label}: zero state at step {step}");
        assert!(seen.insert(value), "{label}: repeated state at step {step}");
    }
}

fn assert_independent(images: impl Iterator<Item = u64>, width: usize) {
    let mut basis: Vec<u64> = Vec::new();
    for image in images {
        let reduced = basis
            .iter()
            .fold(image, |value, row| value.min(value ^ row));
        assert_ne!(reduced, 0, "a nonzero state steps to zero");
        basis.push(reduced);
        basis.sort_unstable_by(|a, b| b.cmp(a));
    }
    assert_eq!(basis.len(), width);
}

#[test]
fn every_nonzero_state_steps_to_a_nonzero_state() {
    assert_independent(
        (0..32).map(|bit| u64::from(Xorshift32::new(1 << bit).next())),
        32,
    );
    assert_independent((0..64).map(|bit| Xorshift64::new(1 << bit).next()), 64);
}

#[test]
fn no_raw_seed_stalls_a_generator() {
    let edges = (0..32).map(|bit| 1_u32 << bit).chain([u32::MAX]);
    for seed in (0..4_096).chain(edges) {
        let mut narrow = Xorshift32::new(seed);
        assert_never_stalls(&format!("32-bit seed {seed}"), || u64::from(narrow.next()));
        for wide in [u64::from(seed), u64::from(seed) << 32, !u64::from(seed)] {
            let mut generator = Xorshift64::new(wide);
            assert_never_stalls(&format!("64-bit seed {wide}"), || generator.next());
        }
    }
}
