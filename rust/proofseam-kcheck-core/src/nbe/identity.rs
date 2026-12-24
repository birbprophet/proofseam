use core::sync::atomic::{AtomicU64, Ordering::Relaxed};

static NEXT: AtomicU64 = AtomicU64::new(1);

#[derive(Debug, Eq, PartialEq)]
pub struct Identity(u64);

impl Identity {
    #[must_use]
    pub fn fresh() -> Self {
        Self(NEXT.fetch_add(1, Relaxed))
    }

    #[must_use]
    pub const fn key(&self) -> u64 {
        self.0
    }
}

impl Clone for Identity {
    fn clone(&self) -> Self {
        Self::fresh()
    }
}
