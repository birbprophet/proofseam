use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

#[path = "support/lake_oracle.rs"]
mod lake_oracle;

use lake_oracle::{LAKE_LOCK_FILE, LAKE_RECLAIM_FILE, LakeLockOptions, acquire_lake_lock};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

struct TempDir(PathBuf);

impl TempDir {
    fn new(prefix: &str) -> Result<Self> {
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map_or(0_u128, |dur| dur.as_nanos());
        let path =
            std::env::temp_dir().join(format!("proofseam-{prefix}-{}-{nanos}", std::process::id()));
        fs::create_dir_all(&path)?;
        Ok(Self(path))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn concurrent_waiters_strictly_serialize_on_one_workspace() -> Result<()> {
    let dir = TempDir::new("lake-lock-serial")?;
    let active = Arc::new(AtomicUsize::new(0));
    let max_active = Arc::new(AtomicUsize::new(0));
    let completed = Arc::new(AtomicUsize::new(0));
    let workspace = dir.path().to_path_buf();

    let mut handles = Vec::new();
    for _ in 0..6_u32 {
        let ws = workspace.clone();
        let active_c = Arc::clone(&active);
        let max_c = Arc::clone(&max_active);
        let done_c = Arc::clone(&completed);
        handles.push(thread::spawn(move || -> std::result::Result<(), String> {
            let guard = acquire_lake_lock(
                &ws,
                LakeLockOptions {
                    timeout: Duration::from_millis(10_000),
                    poll: Duration::from_millis(10),
                    stale: Duration::from_millis(60_000),
                    reclaim_stale: Duration::from_millis(10_000),
                },
            )
            .map_err(|err| err.to_string())?;
            let now = active_c.fetch_add(1, Ordering::SeqCst).saturating_add(1);
            max_c.fetch_max(now, Ordering::SeqCst);
            thread::sleep(Duration::from_millis(25));
            active_c.fetch_sub(1, Ordering::SeqCst);
            done_c.fetch_add(1, Ordering::SeqCst);
            drop(guard);
            Ok(())
        }));
    }

    for handle in handles {
        let joined = handle.join().map_err(|_| "worker panicked")?;
        joined.map_err(io_err)?;
    }
    assert_eq!(max_active.load(Ordering::SeqCst), 1);
    assert_eq!(completed.load(Ordering::SeqCst), 6);
    assert!(!workspace.join(".lake").join(LAKE_LOCK_FILE).exists());
    Ok(())
}

#[test]
fn timeout_fails_closed_for_live_holder_and_reclaims_dead_pid() -> Result<()> {
    let dir = TempDir::new("lake-lock-lifecycle")?;
    let ws = dir.path();
    let held = acquire_lake_lock(
        ws,
        LakeLockOptions {
            timeout: Duration::from_millis(1_000),
            poll: Duration::from_millis(10),
            stale: Duration::from_millis(60_000),
            reclaim_stale: Duration::from_millis(10_000),
        },
    )?;

    let busy = acquire_lake_lock(
        ws,
        LakeLockOptions {
            timeout: Duration::from_millis(80),
            poll: Duration::from_millis(10),
            stale: Duration::from_millis(60_000),
            reclaim_stale: Duration::from_millis(10_000),
        },
    );
    assert!(busy.is_err());
    let lock_path = ws.join(".lake").join(LAKE_LOCK_FILE);
    assert!(lock_path.exists());
    drop(held);
    assert!(!lock_path.exists());

    fs::write(
        &lock_path,
        "pid=4194303\ntoken=deadbeef01234567\nstarted_ms=1\n",
    )?;
    let reclaimed = acquire_lake_lock(
        ws,
        LakeLockOptions {
            timeout: Duration::from_millis(2_000),
            poll: Duration::from_millis(10),
            stale: Duration::from_millis(60_000),
            reclaim_stale: Duration::from_millis(10_000),
        },
    )?;
    let content = fs::read_to_string(&lock_path)?;
    assert!(content.contains(&format!("pid={}\n", std::process::id())));
    assert!(!content.contains("deadbeef01234567"));
    drop(reclaimed);
    assert!(!lock_path.exists());
    Ok(())
}

#[test]
fn rejects_invalid_options_and_non_regular_lock_entries() -> Result<()> {
    let dir = TempDir::new("lake-lock-refusal")?;
    let ws = dir.path();
    let bad_poll = acquire_lake_lock(
        ws,
        LakeLockOptions {
            timeout: Duration::from_millis(100),
            poll: Duration::from_millis(0),
            stale: Duration::from_millis(1_000),
            reclaim_stale: Duration::from_millis(1_000),
        },
    );
    assert!(bad_poll.is_err());

    let lake_dir = ws.join(".lake");
    fs::create_dir_all(lake_dir.join(LAKE_LOCK_FILE))?;
    let dir_lock = acquire_lake_lock(
        ws,
        LakeLockOptions {
            timeout: Duration::from_millis(100),
            poll: Duration::from_millis(10),
            stale: Duration::from_millis(1_000),
            reclaim_stale: Duration::from_millis(1_000),
        },
    );
    assert!(dir_lock.is_err());
    fs::remove_dir(lake_dir.join(LAKE_LOCK_FILE))?;

    fs::write(
        lake_dir.join(LAKE_LOCK_FILE),
        "pid=4194303\ntoken=0011223344556677\nstarted_ms=1\n",
    )?;
    fs::create_dir_all(lake_dir.join(LAKE_RECLAIM_FILE))?;
    let bad_reclaim = acquire_lake_lock(
        ws,
        LakeLockOptions {
            timeout: Duration::from_millis(100),
            poll: Duration::from_millis(10),
            stale: Duration::from_millis(1_000),
            reclaim_stale: Duration::from_millis(1_000),
        },
    );
    assert!(bad_reclaim.is_err());
    Ok(())
}

#[cfg(unix)]
#[test]
fn refuses_symlinked_lake_dir_and_lock_file() -> Result<()> {
    use std::os::unix::fs::symlink;

    let dir = TempDir::new("lake-lock-symlink")?;
    let target = dir.path().join("target");
    fs::create_dir_all(&target)?;

    let ws_lake_sym = dir.path().join("ws-lake-sym");
    fs::create_dir_all(&ws_lake_sym)?;
    symlink(&target, ws_lake_sym.join(".lake"))?;
    assert!(acquire_lake_lock(&ws_lake_sym, LakeLockOptions::default()).is_err());

    let ws_lock_sym = dir.path().join("ws-lock-sym");
    fs::create_dir_all(ws_lock_sym.join(".lake"))?;
    let decoy = target.join("decoy");
    fs::write(&decoy, "pid=1\ntoken=0123456789abcdef\nstarted_ms=1\n")?;
    symlink(&decoy, ws_lock_sym.join(".lake").join(LAKE_LOCK_FILE))?;
    assert!(acquire_lake_lock(&ws_lock_sym, LakeLockOptions::default()).is_err());
    Ok(())
}

#[test]
fn invokes_shared_oracle_entrypoint_cleanly() -> Result<()> {
    let _ = lake_oracle::run_live_oracle(
        "proofseam.kcheck.arena",
        "import proofseam.kcheck.arena\n#eval IO.println \"ok\"\n",
        "lake lock smoke",
    )?;
    Ok(())
}

fn io_err(msg: String) -> Box<dyn Error> {
    msg.into()
}
