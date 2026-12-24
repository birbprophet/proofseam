use core::sync::atomic::{AtomicU64, Ordering::Relaxed};

static NEXT: AtomicU64 = AtomicU64::new(1);

#[derive(Debug)]
pub struct Identity(u64);

impl Identity {
    pub fn fresh() -> Self {
        Self(NEXT.fetch_add(1, Relaxed))
    }

    pub const fn key(&self) -> u64 {
        self.0
    }
}
