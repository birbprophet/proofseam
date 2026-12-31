mod mirror;

use std::error::Error;
use std::io::{ErrorKind, Write};
use std::path::Path;
use std::process::{Command, Stdio};

#[path = "whnf_boundary/differential.rs"]
mod differential;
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
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let build = match Command::new("lake")
        .current_dir(&dir)
        .args(["build", "proofseam.kcheck.whnfconformance"])
        .status()
    {
        Ok(status) => status,
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(None),
        Err(err) => return Err(err.into()),
    };
    assert!(
        build.success(),
        "Lean whnfconformance build failed: {build}"
    );
    let mut child = Command::new("lake")
        .current_dir(dir)
        .args(["env", "lean", "--stdin"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    child.stdin.take().ok_or("missing Lean stdin")?.write_all(
        b"import proofseam.kcheck.whnfconformance\n#eval (Proofseam.KCheck.WhnfConformance.boundaryVectors 174).forM IO.println\n",
    )?;
    let output = child.wait_with_output()?;
    let rows = String::from_utf8(output.stdout)?;
    assert!(output.status.success(), "Lean whnf oracle failed: {rows}");
    Ok(Some(rows))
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
