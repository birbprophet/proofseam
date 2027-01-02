use std::error::Error;
use std::fs::{self, File, OpenOptions};
use std::io::{self, ErrorKind, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

#[cfg(unix)]
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};

pub const LAKE_LOCK_FILE: &str = ".proofseam-lake.lock";
pub const LAKE_RECLAIM_FILE: &str = ".proofseam-lake.reclaim.lock";
const MAX_LOCK_BYTES: u64 = 1024;
const DEFAULT_TIMEOUT_MS: u64 = 180_000;
const DEFAULT_POLL_MS: u64 = 50;
const DEFAULT_STALE_MS: u64 = 300_000;
const DEFAULT_RECLAIM_STALE_MS: u64 = 30_000;

static TOKEN_COUNTER: AtomicU64 = AtomicU64::new(1);

type OracleResult<T> = std::result::Result<T, Box<dyn Error>>;

#[derive(Clone, Copy, Debug)]
pub struct LakeLockOptions {
    pub timeout: Duration,
    pub poll: Duration,
    pub stale: Duration,
    pub reclaim_stale: Duration,
}

impl Default for LakeLockOptions {
    fn default() -> Self {
        Self {
            timeout: Duration::from_millis(DEFAULT_TIMEOUT_MS),
            poll: Duration::from_millis(DEFAULT_POLL_MS),
            stale: Duration::from_millis(DEFAULT_STALE_MS),
            reclaim_stale: Duration::from_millis(DEFAULT_RECLAIM_STALE_MS),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct LockRecord {
    pid: u32,
    token: String,
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct LockSnapshot {
    raw: String,
    mtime_ms: u64,
    identity: (u64, u64),
}

enum ReadOutcome {
    Missing,
    File(LockSnapshot),
}

pub struct LakeLockGuard {
    lock_path: PathBuf,
    token: String,
}

impl Drop for LakeLockGuard {
    fn drop(&mut self) {
        release_owned_lock(&self.lock_path, &self.token);
    }
}

fn now_epoch_ms() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .ok()
        .and_then(|dur| u64::try_from(dur.as_millis()).ok())
        .unwrap_or(0)
}

fn mtime_epoch_ms(meta: &fs::Metadata) -> u64 {
    meta.modified()
        .ok()
        .and_then(|time| time.duration_since(UNIX_EPOCH).ok())
        .and_then(|dur| u64::try_from(dur.as_millis()).ok())
        .unwrap_or(0)
}

#[cfg(unix)]
fn file_identity(meta: &fs::Metadata) -> (u64, u64) {
    (meta.dev(), meta.ino())
}

#[cfg(not(unix))]
fn file_identity(meta: &fs::Metadata) -> (u64, u64) {
    (meta.len(), mtime_epoch_ms(meta))
}

fn next_token() -> String {
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .ok()
        .map_or(0_u64, |dur| {
            u64::try_from(dur.as_nanos() & u128::from(u64::MAX)).unwrap_or(0)
        });
    let seq = TOKEN_COUNTER.fetch_add(1, Ordering::Relaxed);
    let pid = u64::from(std::process::id());
    let mut mixed = nanos
        .wrapping_add(seq.wrapping_mul(0x9e37_79b9_7f4a_7c15))
        .wrapping_add(pid.wrapping_mul(0xbf58_476d_1ce4_e5b9));
    mixed = (mixed ^ (mixed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    mixed = (mixed ^ (mixed >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    mixed ^= mixed >> 31;
    format!("{mixed:016x}")
}

fn format_record(pid: u32, token: &str, started_ms: u64) -> String {
    format!("pid={pid}\ntoken={token}\nstarted_ms={started_ms}\n")
}

fn parse_record(raw: &str) -> Option<LockRecord> {
    if raw.is_empty() || u64::try_from(raw.len()).ok()? > MAX_LOCK_BYTES || raw.contains('\0') {
        return None;
    }
    let normalized = raw.replace("\r\n", "\n");
    let trimmed = normalized.strip_suffix('\n').unwrap_or(&normalized);
    let mut lines = trimmed.split('\n');
    let pid_line = lines.next()?;
    let token_line = lines.next()?;
    let started_line = lines.next()?;
    if lines.next().is_some() {
        return None;
    }
    let pid_str = pid_line.strip_prefix("pid=")?;
    if pid_str.starts_with('0') || !pid_str.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let pid: u32 = pid_str.parse().ok()?;
    if pid == 0 {
        return None;
    }
    let token = token_line.strip_prefix("token=")?;
    if token.len() != 16
        || !token
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    {
        return None;
    }
    let started_str = started_line.strip_prefix("started_ms=")?;
    if started_str.is_empty() || !started_str.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    let _started_ms: u64 = started_str.parse().ok()?;
    Some(LockRecord {
        pid,
        token: String::from(token),
    })
}

#[cfg(target_os = "linux")]
fn is_pid_alive(pid: u32) -> bool {
    if pid == 0 {
        return false;
    }
    let proc_dir = PathBuf::from(format!("/proc/{pid}"));
    match fs::symlink_metadata(&proc_dir) {
        Ok(_) => match fs::read_to_string(proc_dir.join("status")) {
            Ok(status) => !status.lines().any(|line| line.starts_with("State:\tZ")),
            Err(err) if err.kind() == ErrorKind::NotFound => false,
            Err(_) => true,
        },
        Err(err) if err.kind() == ErrorKind::NotFound => false,
        Err(_) => true,
    }
}

#[cfg(all(unix, not(target_os = "linux")))]
fn is_pid_alive(pid: u32) -> bool {
    if pid == 0 {
        return false;
    }
    match Command::new("kill")
        .args(["-0", &pid.to_string()])
        .stdout(Stdio::null())
        .stderr(Stdio::piped())
        .output()
    {
        Ok(out) if out.status.success() => true,
        Ok(out) => {
            let err = String::from_utf8_lossy(&out.stderr);
            !err.contains("No such process")
        }
        Err(_) => true,
    }
}

#[cfg(not(unix))]
fn is_pid_alive(pid: u32) -> bool {
    pid != 0
}

fn resolve_lock_paths(workspace_dir: &Path) -> OracleResult<(PathBuf, PathBuf)> {
    let raw_meta = fs::symlink_metadata(workspace_dir).map_err(|err| {
        format!(
            "missing Lake workspace directory {}: {err}",
            workspace_dir.display()
        )
    })?;
    if raw_meta.file_type().is_symlink() {
        return Err(format!(
            "symlink rejected for Lake workspace directory: {}",
            workspace_dir.display()
        )
        .into());
    }
    if !raw_meta.is_dir() {
        return Err(format!(
            "Lake workspace path is not a directory: {}",
            workspace_dir.display()
        )
        .into());
    }
    let canonical = fs::canonicalize(workspace_dir)?;
    let lake_dir = canonical.join(".lake");
    match fs::symlink_metadata(&lake_dir) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(format!(
                    "symlink rejected for Lake state directory: {}",
                    lake_dir.display()
                )
                .into());
            }
            if !meta.is_dir() {
                return Err(
                    format!("Lake state path is not a directory: {}", lake_dir.display()).into(),
                );
            }
        }
        Err(err) if err.kind() == ErrorKind::NotFound => {
            match fs::create_dir(&lake_dir) {
                Ok(()) => {}
                Err(create_err) if create_err.kind() == ErrorKind::AlreadyExists => {}
                Err(create_err) => return Err(create_err.into()),
            }
            let verified = fs::symlink_metadata(&lake_dir)?;
            if verified.file_type().is_symlink() {
                return Err(format!(
                    "symlink rejected for Lake state directory: {}",
                    lake_dir.display()
                )
                .into());
            }
            if !verified.is_dir() {
                return Err(
                    format!("Lake state path is not a directory: {}", lake_dir.display()).into(),
                );
            }
        }
        Err(err) => return Err(err.into()),
    }
    Ok((
        lake_dir.join(LAKE_LOCK_FILE),
        lake_dir.join(LAKE_RECLAIM_FILE),
    ))
}

fn read_regular_lock_file(path: &Path) -> OracleResult<ReadOutcome> {
    let meta = match fs::symlink_metadata(path) {
        Ok(meta) => meta,
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(ReadOutcome::Missing),
        Err(err) => return Err(err.into()),
    };
    if meta.file_type().is_symlink() {
        return Err(format!("symlink rejected for Lake lock: {}", path.display()).into());
    }
    if !meta.is_file() {
        return Err(format!("Lake lock path is not a regular file: {}", path.display()).into());
    }
    let mut file = match File::open(path) {
        Ok(file) => file,
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(ReadOutcome::Missing),
        Err(err) => return Err(err.into()),
    };
    let opened_meta = file.metadata()?;
    if !opened_meta.is_file() {
        return Err(format!(
            "Lake lock descriptor is not a regular file: {}",
            path.display()
        )
        .into());
    }
    let mtime_ms = mtime_epoch_ms(&opened_meta);
    let identity = file_identity(&opened_meta);
    if opened_meta.len() > MAX_LOCK_BYTES {
        return Ok(ReadOutcome::File(LockSnapshot {
            raw: String::new(),
            mtime_ms,
            identity,
        }));
    }
    let mut bytes = Vec::new();
    Read::by_ref(&mut file)
        .take(MAX_LOCK_BYTES.saturating_add(1))
        .read_to_end(&mut bytes)?;
    let raw = String::from_utf8(bytes).unwrap_or_default();
    Ok(ReadOutcome::File(LockSnapshot {
        raw,
        mtime_ms,
        identity,
    }))
}

fn try_create_lock_file(path: &Path, payload: &str) -> io::Result<bool> {
    let mut opts = OpenOptions::new();
    opts.write(true).create_new(true);
    #[cfg(unix)]
    opts.mode(0o600);
    let mut file = match opts.open(path) {
        Ok(file) => file,
        Err(err) if err.kind() == ErrorKind::AlreadyExists => return Ok(false),
        Err(err) => return Err(err),
    };
    if let Err(err) = file
        .write_all(payload.as_bytes())
        .and_then(|()| file.flush())
    {
        drop(file);
        let _ = fs::remove_file(path);
        return Err(err);
    }
    Ok(true)
}

fn unlink_if_regular(path: &Path) {
    if let Ok(meta) = fs::symlink_metadata(path)
        && !meta.file_type().is_symlink()
        && meta.is_file()
    {
        let _ = fs::remove_file(path);
    }
}

fn release_owned_lock(lock_path: &Path, token: &str) {
    if let Ok(ReadOutcome::File(snapshot)) = read_regular_lock_file(lock_path)
        && let Some(record) = parse_record(&snapshot.raw)
        && record.token == token
    {
        unlink_if_regular(lock_path);
    }
}

fn try_reclaim_stale_lock(
    lock_path: &Path,
    reclaim_path: &Path,
    snapshot: &LockSnapshot,
    now_ms: u64,
    reclaim_stale_ms: u64,
) -> OracleResult<bool> {
    match fs::symlink_metadata(reclaim_path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(format!(
                    "symlink rejected for Lake reclaim lock: {}",
                    reclaim_path.display()
                )
                .into());
            }
            if !meta.is_file() {
                return Err(format!(
                    "Lake reclaim lock path is not a regular file: {}",
                    reclaim_path.display()
                )
                .into());
            }
            if now_ms.saturating_sub(mtime_epoch_ms(&meta)) >= reclaim_stale_ms {
                unlink_if_regular(reclaim_path);
            }
        }
        Err(err) if err.kind() == ErrorKind::NotFound => {}
        Err(err) => return Err(err.into()),
    }
    let reclaim_token = next_token();
    let payload = format_record(std::process::id(), &reclaim_token, now_ms);
    if !try_create_lock_file(reclaim_path, &payload)? {
        return Ok(false);
    }
    let result = match read_regular_lock_file(lock_path)? {
        ReadOutcome::Missing => Ok(true),
        ReadOutcome::File(current) => {
            if current.raw == snapshot.raw && current.identity == snapshot.identity {
                unlink_if_regular(lock_path);
                Ok(true)
            } else {
                Ok(false)
            }
        }
    };
    release_owned_lock(reclaim_path, &reclaim_token);
    result
}

pub fn acquire_lake_lock(
    workspace_dir: &Path,
    options: LakeLockOptions,
) -> OracleResult<LakeLockGuard> {
    let poll_ms = u64::try_from(options.poll.as_millis()).unwrap_or(0);
    let stale_ms = u64::try_from(options.stale.as_millis()).unwrap_or(0);
    let reclaim_stale_ms = u64::try_from(options.reclaim_stale.as_millis()).unwrap_or(0);
    let timeout_ms = u64::try_from(options.timeout.as_millis()).unwrap_or(u64::MAX);
    if poll_ms == 0 || stale_ms == 0 || reclaim_stale_ms == 0 {
        return Err("Lake lock poll/stale intervals must be >= 1ms".into());
    }
    let (lock_path, reclaim_path) = resolve_lock_paths(workspace_dir)?;
    let token = next_token();
    let started_at = now_epoch_ms();
    loop {
        let now = now_epoch_ms();
        let payload = format_record(std::process::id(), &token, now);
        if try_create_lock_file(&lock_path, &payload)? {
            return Ok(LakeLockGuard { lock_path, token });
        }
        let snapshot = match read_regular_lock_file(&lock_path)? {
            ReadOutcome::Missing => continue,
            ReadOutcome::File(snapshot) => snapshot,
        };
        let parsed = parse_record(&snapshot.raw);
        let stale = parsed.as_ref().map_or_else(
            || now.saturating_sub(snapshot.mtime_ms) >= stale_ms,
            |record| !is_pid_alive(record.pid),
        );
        if stale
            && try_reclaim_stale_lock(&lock_path, &reclaim_path, &snapshot, now, reclaim_stale_ms)?
        {
            continue;
        }
        if now.saturating_sub(started_at) >= timeout_ms {
            let holder = parsed.map_or_else(
                || String::from("uninitialized holder"),
                |record| format!("pid {}", record.pid),
            );
            return Err(format!(
                "timed out after {timeout_ms}ms waiting for Lake workspace lock {} held by {holder}",
                lock_path.display()
            )
            .into());
        }
        thread::sleep(options.poll);
    }
}

pub fn run_live_oracle(target: &str, script: &str, label: &str) -> OracleResult<Option<String>> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    let _lock = acquire_lake_lock(&dir, LakeLockOptions::default())?;
    let build = match Command::new("lake")
        .current_dir(&dir)
        .env("GIT_OPTIONAL_LOCKS", "0")
        .args(["build", target])
        .status()
    {
        Ok(status) => status,
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(None),
        Err(err) => return Err(err.into()),
    };
    if !build.success() {
        return Err(format!("Lean {label} build failed: {build}").into());
    }
    let mut child = Command::new("lake")
        .current_dir(&dir)
        .env("GIT_OPTIONAL_LOCKS", "0")
        .args(["env", "lean", "--stdin"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    child
        .stdin
        .take()
        .ok_or("missing Lean stdin")?
        .write_all(script.as_bytes())?;
    let output = child.wait_with_output()?;
    let rows = String::from_utf8(output.stdout)?;
    if !output.status.success() {
        return Err(format!("Lean {label} failed: {rows}").into());
    }
    Ok(Some(rows))
}
