pub const DEFAULT_MAX_STEPS: u64 = 1_000_000_000;
pub const DEFAULT_MAX_DEPTH: u32 = 512;
pub const DEFAULT_MAX_NODES: u32 = 1 << 26;
pub const DEFAULT_MAX_EXPORT_NODES: u32 = 200_000_000;
pub const MAX_LEVEL_HEIGHT: u32 = 1024;
pub const MAX_NAT_BITS: usize = 1 << 24;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Limits {
    pub max_steps: u64,
    pub max_depth: u32,
    pub max_nodes: u32,
}

impl Limits {
    pub const DEFAULT: Self = Self {
        max_steps: DEFAULT_MAX_STEPS,
        max_depth: DEFAULT_MAX_DEPTH,
        max_nodes: DEFAULT_MAX_NODES,
    };
}

impl Default for Limits {
    fn default() -> Self {
        Self::DEFAULT
    }
}

#[must_use]
pub fn payload_limit(max_nodes: u32) -> usize {
    usize::try_from(max_nodes)
        .unwrap_or(usize::MAX)
        .saturating_mul(8)
}
