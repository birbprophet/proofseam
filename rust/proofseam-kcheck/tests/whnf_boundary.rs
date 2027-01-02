mod mirror;

use std::error::Error;

#[path = "whnf_boundary/differential.rs"]
mod differential;
#[path = "support/lake_oracle.rs"]
mod lake_oracle;
#[path = "whnf_boundary/raw.rs"]
mod raw;
#[path = "whnf_boundary/session.rs"]
mod session;
#[path = "whnf_boundary/vectors.rs"]
mod vectors;
#[path = "support/xorshift.rs"]
mod xorshift;

use xorshift::{Xorshift32, assert_never_stalls};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

const GOLDEN_VECTORS: &str = include_str!("../vectors/whnf-boundary.ndjson");
const SEED_COUNT: u32 = 64;
const MAX_SEED_COUNT: u32 = 1024;
const HINT_TRAP_LEN: u32 = 24;
const HINT_PROBE_BUDGET: u64 = 10;

fn seed_count(default: u32) -> Result<u32> {
    assert!(default > 0 && default <= MAX_SEED_COUNT);
    match std::env::var("PROOFSEAM_KCHECK_SEEDS") {
        Ok(raw) => {
            let parsed = raw
                .trim()
                .parse::<u32>()
                .map_err(|err| format!("invalid PROOFSEAM_KCHECK_SEEDS={raw:?}: {err}"))?;
            if parsed == 0 || parsed > MAX_SEED_COUNT {
                return Err(format!(
                    "PROOFSEAM_KCHECK_SEEDS must be in 1..={MAX_SEED_COUNT}, got {parsed}"
                )
                .into());
            }
            Ok(parsed)
        }
        Err(std::env::VarError::NotPresent) => Ok(default),
        Err(err) => Err(format!("unreadable PROOFSEAM_KCHECK_SEEDS: {err}").into()),
    }
}

fn live_oracle() -> Result<Option<String>> {
    lake_oracle::run_live_oracle(
        "proofseam.kcheck.whnfconformance",
        "import proofseam.kcheck.whnfconformance\n#eval (Proofseam.KCheck.WhnfConformance.boundaryVectors 174).forM IO.println\n",
        "whnf oracle",
    )
}

#[test]
fn lean_whnf_boundary_vectors() -> Result<()> {
    vectors::check_vectors(GOLDEN_VECTORS)
}

#[test]
fn lean_whnf_boundary_oracle_sync() -> Result<()> {
    if let Some(live) = live_oracle()? {
        assert_eq!(
            live, GOLDEN_VECTORS,
            "whnf-boundary.ndjson drifted from live Lean oracle"
        );
    }
    Ok(())
}

#[test]
fn no_seed_stalls_the_whnf_generator() {
    differential::no_seed_stalls_the_whnf_generator();
}

#[test]
fn whnf_defeq_differential_multi_seed() -> Result<()> {
    differential::whnf_defeq_differential_multi_seed()
}
