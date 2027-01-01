use std::error::Error;
use std::io::{ErrorKind, Write};
use std::path::Path;
use std::process::{Command, Output, Stdio};

#[path = "arena_boundary/dag_and_nat.rs"]
mod dag_and_nat;
#[path = "arena_boundary/limits_and_rollback.rs"]
mod limits_and_rollback;
#[path = "arena_boundary/model.rs"]
mod model;
#[path = "arena_boundary/replay.rs"]
mod replay;
#[path = "arena_boundary/vectors.rs"]
mod vectors;
#[path = "support/xorshift.rs"]
mod xorshift;

use xorshift::{Xorshift64, assert_never_stalls};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

const BOUNDARY_VECTORS: &str = include_str!("../vectors/arena-boundary.ndjson");
const META_310: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"version":"4.36.0","githash":"0000000000000000000000000000000000000000"}}}"#;
const META_320: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.2.0"},"format":{"version":"3.2.0"},"lean":{"version":"4.36.0","githash":"0000000000000000000000000000000000000000"}}}"#;
const SEED_COUNT: u32 = 64;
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

fn run_kcheck(args: &[&str], stdin_data: &str) -> Result<Output> {
    let bin = env!("CARGO_BIN_EXE_proofseam-kcheck");
    let mut child = Command::new(bin)
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    if let Some(mut stdin) = child.stdin.take() {
        match stdin.write_all(stdin_data.as_bytes()) {
            Err(err) if err.kind() != ErrorKind::BrokenPipe => return Err(err.into()),
            _ => {}
        }
    }
    Ok(child.wait_with_output()?)
}

fn live_arena_oracle() -> Result<Option<String>> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let build = match Command::new("lake")
        .current_dir(&dir)
        .args(["build", "proofseam.kcheck.arena"])
        .status()
    {
        Ok(status) => status,
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(None),
        Err(err) => return Err(err.into()),
    };
    assert!(build.success(), "Lean arena oracle build failed: {build}");
    let mut child = Command::new("lake")
        .current_dir(dir)
        .args(["env", "lean", "--stdin"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    child.stdin.take().ok_or("missing Lean stdin")?.write_all(
        b"import proofseam.kcheck.arena\n#eval IO.println (Proofseam.KCheck.Arena.emitText 181)\n",
    )?;
    let output = child.wait_with_output()?;
    let rows = String::from_utf8(output.stdout)?;
    assert!(output.status.success(), "Lean arena oracle failed: {rows}");
    Ok(Some(rows))
}

#[test]
fn lean_arena_boundary_vectors() -> Result<()> {
    vectors::lean_arena_boundary_vectors()
}

#[test]
fn lean_arena_boundary_oracle_sync() -> Result<()> {
    if let Some(live) = live_arena_oracle()? {
        assert_eq!(
            live, BOUNDARY_VECTORS,
            "arena-boundary.ndjson drifted from live Lean oracle"
        );
    }
    Ok(())
}

#[test]
fn no_seed_stalls_the_arena_generator() {
    dag_and_nat::no_seed_stalls_the_arena_generator();
}

#[test]
fn multi_seed_differential_dag_and_ndjson_reader() -> Result<()> {
    dag_and_nat::multi_seed_differential_dag_and_ndjson_reader()
}

#[test]
fn multi_seed_differential_canonical_nat_limbs() -> Result<()> {
    dag_and_nat::multi_seed_differential_canonical_nat_limbs()
}

#[test]
fn multi_seed_differential_arena_limits_and_rollback() -> Result<()> {
    limits_and_rollback::multi_seed_differential_arena_limits_and_rollback()
}
