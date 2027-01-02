use std::cell::Cell;
use std::error::Error;
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::thread;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

#[path = "support/lake_oracle.rs"]
mod lake_oracle;

use lake_oracle::{
    LAKE_LOCK_FILE, LakeLockOptions, acquire_lake_lock, acquire_lake_lock_with_hooks,
    run_child_with_stdin,
};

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
    let lock_path = workspace.join(".lake").join(LAKE_LOCK_FILE);
    assert!(lock_path.exists());
    let reacquired = acquire_lake_lock(
        &workspace,
        LakeLockOptions {
            timeout: Duration::ZERO,
            poll: Duration::from_millis(10),
        },
    )?;
    drop(reacquired);
    Ok(())
}

#[test]
fn timeout_fails_closed_for_live_holder_and_preserves_lock_inode() -> Result<()> {
    let dir = TempDir::new("lake-lock-lifecycle")?;
    let ws = dir.path();
    let held = acquire_lake_lock(
        ws,
        LakeLockOptions {
            timeout: Duration::from_millis(1_000),
            poll: Duration::from_millis(10),
        },
    )?;
    let lock_path = ws.join(".lake").join(LAKE_LOCK_FILE);
    let first_meta = fs::symlink_metadata(&lock_path)?;
    let held_content = fs::read_to_string(&lock_path)?;
    assert!(held_content.contains(&format!("pid={}\n", std::process::id())));

    let busy = acquire_lake_lock(
        ws,
        LakeLockOptions {
            timeout: Duration::from_millis(80),
            poll: Duration::from_millis(10),
        },
    );
    assert!(busy.is_err());
    if let Err(err) = busy {
        assert!(
            err.to_string()
                .contains(&format!("pid {}", std::process::id()))
        );
    }

    let immediate = acquire_lake_lock(
        ws,
        LakeLockOptions {
            timeout: Duration::ZERO,
            poll: Duration::from_millis(10),
        },
    );
    assert!(immediate.is_err());
    drop(held);

    let reacquired = acquire_lake_lock(
        ws,
        LakeLockOptions {
            timeout: Duration::from_millis(1_000),
            poll: Duration::from_millis(10),
        },
    )?;
    let second_meta = fs::symlink_metadata(&lock_path)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::MetadataExt;
        assert_eq!(first_meta.dev(), second_meta.dev());
        assert_eq!(first_meta.ino(), second_meta.ino());
    }
    #[cfg(not(unix))]
    let _ = (first_meta, second_meta);
    drop(reacquired);
    Ok(())
}

#[cfg(unix)]
#[test]
fn recovers_immediately_when_external_holder_is_sigkilled() -> Result<()> {
    let dir = TempDir::new("lake-lock-sigkill")?;
    let ws = dir.path();
    let lake_dir = ws.join(".lake");
    fs::create_dir_all(&lake_dir)?;
    let lock_path = lake_dir.join(LAKE_LOCK_FILE);
    let ready_path = dir.path().join("ready");
    File::create(&lock_path)?;

    let script = r#"
import fcntl, pathlib, sys, time
f = open(sys.argv[1], "r+")
fcntl.flock(f.fileno(), fcntl.LOCK_EX)
f.seek(0)
f.truncate()
f.write(f"pid={__import__('os').getpid()}\ntoken=deadbeef01234567\nstarted_ms=1\n")
f.flush()
pathlib.Path(sys.argv[2]).write_text("ready")
time.sleep(30)
"#;
    let mut holder = Command::new("python3")
        .args(["-c", script])
        .arg(&lock_path)
        .arg(&ready_path)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()?;

    for _ in 0..100_u32 {
        if ready_path.exists() {
            break;
        }
        thread::sleep(Duration::from_millis(10));
    }
    assert!(ready_path.exists());

    let contended = acquire_lake_lock(
        ws,
        LakeLockOptions {
            timeout: Duration::from_millis(60),
            poll: Duration::from_millis(10),
        },
    );
    assert!(contended.is_err());

    let _ = holder.kill();
    let _ = holder.wait();

    let recovered = acquire_lake_lock(
        ws,
        LakeLockOptions {
            timeout: Duration::from_millis(1_000),
            poll: Duration::from_millis(10),
        },
    )?;
    let content = fs::read_to_string(&lock_path)?;
    assert!(content.contains(&format!("pid={}\n", std::process::id())));
    assert!(!content.contains("deadbeef01234567"));
    drop(recovered);
    Ok(())
}

#[cfg(unix)]
#[test]
fn child_guard_kills_and_reaps_child_before_releasing_lock_on_stdin_error() -> Result<()> {
    let dir = TempDir::new("lake-lock-child-guard")?;
    let ws = dir.path();
    let pid_file = dir.path().join("child.pid");
    let lock = acquire_lake_lock(
        ws,
        LakeLockOptions {
            timeout: Duration::from_millis(1_000),
            poll: Duration::from_millis(10),
        },
    )?;

    let mut cmd = Command::new("sh");
    cmd.args(["-c", "echo $$ > \"$1\"; exec <&-; exec sleep 30", "_"])
        .arg(&pid_file);
    let large_payload = vec![b'x'; 2_097_152];
    let outcome = run_child_with_stdin(&mut cmd, &large_payload);
    assert!(outcome.is_err());

    let raw_pid = fs::read_to_string(&pid_file)?;
    let trimmed = raw_pid.trim();
    assert_ne!(trimmed, "");
    let status = Command::new("kill")
        .args(["-0", trimmed])
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()?;
    assert!(!status.success());
    drop(lock);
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
        },
    );
    assert!(dir_lock.is_err());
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
    assert_eq!(
        fs::read_to_string(&decoy)?,
        "pid=1\ntoken=0123456789abcdef\nstarted_ms=1\n"
    );
    Ok(())
}

#[test]
fn rejects_expired_deadline_before_retrying_even_when_lock_becomes_free_after_sleep() -> Result<()>
{
    let dir = TempDir::new("lake-lock-expired-retry")?;
    let ws = dir.path();

    let mut held = Some(acquire_lake_lock(
        ws,
        LakeLockOptions {
            timeout: Duration::from_millis(1_000),
            poll: Duration::from_millis(10),
        },
    )?);
    let now = Cell::new(Duration::ZERO);
    let mut sleeps = Vec::new();
    let expired = acquire_lake_lock_with_hooks(
        ws,
        LakeLockOptions {
            timeout: Duration::from_millis(50),
            poll: Duration::from_millis(20),
        },
        || now.get(),
        |dur| {
            sleeps.push(dur);
            let _ = held.take();
            now.set(Duration::from_millis(50));
        },
    );
    assert!(expired.is_err());
    if let Err(err) = expired {
        assert!(err.to_string().contains("timed out after 50ms"));
    }
    assert_eq!(sleeps, vec![Duration::from_millis(20)]);
    assert!(held.is_none());

    let immediate = acquire_lake_lock(
        ws,
        LakeLockOptions {
            timeout: Duration::ZERO,
            poll: Duration::from_millis(10),
        },
    )?;
    drop(immediate);

    let mut held_again = Some(acquire_lake_lock(
        ws,
        LakeLockOptions {
            timeout: Duration::from_millis(1_000),
            poll: Duration::from_millis(10),
        },
    )?);
    let now_before = Cell::new(Duration::ZERO);
    let mut sleeps_before = Vec::new();
    let acquired = acquire_lake_lock_with_hooks(
        ws,
        LakeLockOptions {
            timeout: Duration::from_millis(50),
            poll: Duration::from_millis(20),
        },
        || now_before.get(),
        |dur| {
            sleeps_before.push(dur);
            let _ = held_again.take();
            now_before.set(Duration::from_millis(49));
        },
    )?;
    assert_eq!(sleeps_before, vec![Duration::from_millis(20)]);
    assert!(held_again.is_none());
    drop(acquired);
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
