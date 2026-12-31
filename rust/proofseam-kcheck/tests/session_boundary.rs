mod mirror;

use std::error::Error;
use std::io::{ErrorKind, Write};
use std::path::Path;
use std::process::{Command, Stdio};

#[path = "session_boundary/differential.rs"]
mod differential;
#[path = "session_boundary/oracle.rs"]
mod oracle;
#[path = "session_boundary/probes.rs"]
mod probes;
#[path = "session_boundary/seven_caches.rs"]
mod seven_caches;
#[path = "support/snapshot.rs"]
mod snapshot;
#[path = "session_boundary/state.rs"]
mod state;
#[path = "session_boundary/stream_runner.rs"]
mod stream_runner;

use snapshot::Snapshot;

type Result<T> = std::result::Result<T, Box<dyn Error>>;

const GOLDEN_VECTORS: &str = include_str!("../vectors/session-boundary.ndjson");
const ORACLE_SEED: u32 = 175;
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

fn live_oracle(seed: u32) -> Result<Option<String>> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let build = match Command::new("lake")
        .current_dir(&dir)
        .args(["build", "proofseam.kcheck.session"])
        .status()
    {
        Ok(status) => status,
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(None),
        Err(err) => return Err(err.into()),
    };
    assert!(build.success(), "Lean session oracle build failed: {build}");
    let mut child = Command::new("lake")
        .current_dir(dir)
        .args(["env", "lean", "--stdin"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let script = format!(
        "import proofseam.kcheck.session\n#eval (Proofseam.KCheck.Session.vectors {seed}).forM IO.println\n"
    );
    child
        .stdin
        .take()
        .ok_or("missing Lean stdin")?
        .write_all(script.as_bytes())?;
    let output = child.wait_with_output()?;
    let rows = String::from_utf8(output.stdout)?;
    assert!(
        output.status.success(),
        "Lean session oracle failed: {rows}"
    );
    Ok(Some(rows))
}

#[test]
fn lean_session_oracle_conformance() -> Result<()> {
    oracle::lean_session_oracle_conformance()
}

#[test]
fn multi_seed_declaration_stream_differential() -> Result<()> {
    differential::multi_seed_declaration_stream_differential()
}

#[test]
fn multi_seed_step_and_depth_exhaustion_rollback() -> Result<()> {
    differential::multi_seed_step_and_depth_exhaustion_rollback()
}

#[test]
fn multi_seed_persistent_checker_cache_and_spec_isolation() -> Result<()> {
    differential::multi_seed_persistent_checker_cache_and_spec_isolation()
}
