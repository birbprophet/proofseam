use std::error::Error;

#[path = "conformance/generator.rs"]
mod generator;
#[path = "conformance/kernel.rs"]
mod kernel;
#[path = "support/lake_oracle.rs"]
mod lake_oracle;
#[path = "conformance/rules.rs"]
mod rules;
#[path = "support/snapshot.rs"]
mod snapshot;
#[path = "conformance/vectors.rs"]
mod vectors;
#[path = "support/xorshift.rs"]
mod xorshift;

use generator::Generator;
use kernel::{Field, Kernel, Var, header};
use snapshot::Snapshot;
use vectors::check_vectors;
use xorshift::{Xorshift32, assert_never_stalls};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

const GOLDEN_VECTORS: &str = concat!(
    include_str!("../vectors/conformance/part-01.ndjson"),
    include_str!("../vectors/conformance/part-02.ndjson"),
    include_str!("../vectors/conformance/part-03.ndjson"),
);
const DEFAULT_SEEDS: u32 = 8;
const MAX_SEED_COUNT: u32 = 1024;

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

const fn derive_seed(base: u32, idx: u32) -> u32 {
    if idx == 0 {
        return base;
    }
    let mut mixed = base.wrapping_add(idx.wrapping_mul(0x9e37_79b9));
    mixed ^= mixed >> 16;
    mixed = mixed.wrapping_mul(0x85eb_ca6b);
    mixed ^= mixed >> 13;
    mixed = mixed.wrapping_mul(0xc2b2_ae35);
    mixed ^= mixed >> 16;
    if mixed == 0 { base | 1 } else { mixed }
}

fn live_oracle() -> Result<Option<String>> {
    lake_oracle::run_live_oracle(
        "proofseam.kcheck.conformance",
        "import proofseam.kcheck.conformance\n#eval (Proofseam.KCheck.Conformance.vectors 61).forM IO.println\n",
        "conformance oracle",
    )
}

#[test]
fn lean_conformance_vectors() -> Result<()> {
    let mut k = Kernel::default();
    k.add_nat()?;
    check_vectors(GOLDEN_VECTORS, &mut k)
}

#[test]
fn lean_conformance_oracle_sync() -> Result<()> {
    if let Some(live) = live_oracle()? {
        assert_eq!(
            live, GOLDEN_VECTORS,
            "conformance vectors drifted from live Lean oracle"
        );
    }
    Ok(())
}

#[test]
fn no_seed_stalls_the_conformance_generator() {
    generator::no_seed_stalls_the_conformance_generator();
}

#[test]
fn seeded_invariants() -> Result<()> {
    generator::seeded_invariants()
}

#[test]
fn big_number_costs_are_exact_or_out_of_steps() -> Result<()> {
    generator::big_number_costs_are_exact_or_out_of_steps()
}

#[test]
fn big_number_steps_follow_the_work_done() -> Result<()> {
    generator::big_number_steps_follow_the_work_done()
}
