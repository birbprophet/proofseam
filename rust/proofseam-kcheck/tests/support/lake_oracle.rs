use std::error::Error;
use std::fs::{self, File, OpenOptions, TryLockError};
use std::io::{self, ErrorKind, Read, Seek, SeekFrom, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, ExitStatus, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

#[cfg(unix)]
use std::os::unix::fs::{MetadataExt, OpenOptionsExt};

pub const LAKE_LOCK_FILE: &str = ".proofseam-lake.lock";
const MAX_LOCK_BYTES: u64 = 1024;
const DEFAULT_TIMEOUT_MS: u64 = 180_000;
const DEFAULT_POLL_MS: u64 = 50;

static TOKEN_COUNTER: AtomicU64 = AtomicU64::new(1);

type OracleResult<T> = std::result::Result<T, Box<dyn Error>>;

#[derive(Clone, Copy, Debug)]
pub struct LakeLockOptions {
    pub timeout: Duration,
    pub poll: Duration,
}

impl Default for LakeLockOptions {
    fn default() -> Self {
        Self {
            timeout: Duration::from_millis(DEFAULT_TIMEOUT_MS),
            poll: Duration::from_millis(DEFAULT_POLL_MS),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct LockRecord {
    pid: u32,
}

pub struct LakeLockGuard {
    file: File,
}

impl Drop for LakeLockGuard {
    fn drop(&mut self) {
        let _ = self.file.set_len(0);
        let _ = self.file.unlock();
    }
}

struct ChildGuard {
    child: Option<Child>,
}

impl ChildGuard {
    const fn new(child: Child) -> Self {
        Self { child: Some(child) }
    }

    fn take_stdin(&mut self) -> Option<ChildStdin> {
        self.child.as_mut().and_then(|child| child.stdin.take())
    }

    fn take_stdout(&mut self) -> Option<ChildStdout> {
        self.child.as_mut().and_then(|child| child.stdout.take())
    }

    fn wait(&mut self) -> io::Result<ExitStatus> {
        let Some(child) = self.child.as_mut() else {
            return Err(io::Error::other("child process already awaited"));
        };
        let status = child.wait()?;
        self.child = None;
        Ok(status)
    }
}

impl Drop for ChildGuard {
    fn drop(&mut self) {
        if let Some(mut child) = self.child.take() {
            let _ = child.kill();
            let _ = child.wait();
        }
    }
}

enum AcquireAttempt {
    Acquired(LakeLockGuard),
    Busy,
    Retry,
}

#[cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "x86", target_arch = "riscv64")
))]
const UNIX_OPEN_FLAGS: i32 = 0x2_0000 | 0x0800;

#[cfg(all(target_os = "linux", any(target_arch = "aarch64", target_arch = "arm")))]
const UNIX_OPEN_FLAGS: i32 = 0x1_0000 | 0x0800;

#[cfg(any(
    target_os = "macos",
    target_os = "ios",
    target_os = "freebsd",
    target_os = "netbsd",
    target_os = "openbsd"
))]
const UNIX_OPEN_FLAGS: i32 = 0x0100 | 0x0004;

#[cfg(all(
    unix,
    not(any(
        all(
            target_os = "linux",
            any(
                target_arch = "x86_64",
                target_arch = "x86",
                target_arch = "riscv64",
                target_arch = "aarch64",
                target_arch = "arm"
            )
        ),
        target_os = "macos",
        target_os = "ios",
        target_os = "freebsd",
        target_os = "netbsd",
        target_os = "openbsd"
    ))
))]
const UNIX_OPEN_FLAGS: i32 = 0;

fn now_epoch_ms() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .ok()
        .and_then(|dur| u64::try_from(dur.as_millis()).ok())
        .unwrap_or(0)
}

#[cfg(unix)]
fn file_identity(meta: &fs::Metadata) -> (u64, u64) {
    (meta.dev(), meta.ino())
}

#[cfg(not(unix))]
fn file_identity(meta: &fs::Metadata) -> (u64, u64) {
    (meta.len(), 0)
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
    Some(LockRecord { pid })
}

fn resolve_lock_path(workspace_dir: &Path) -> OracleResult<PathBuf> {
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
    Ok(lake_dir.join(LAKE_LOCK_FILE))
}

fn describe_lock_holder(lock_path: &Path) -> String {
    let mut opts = OpenOptions::new();
    opts.read(true);
    #[cfg(unix)]
    opts.custom_flags(UNIX_OPEN_FLAGS);
    let Ok(mut file) = opts.open(lock_path) else {
        return String::from("active holder");
    };
    let Ok(meta) = file.metadata() else {
        return String::from("active holder");
    };
    if !meta.is_file() || meta.len() == 0 || meta.len() > MAX_LOCK_BYTES {
        return String::from("active holder");
    }
    let mut bytes = Vec::new();
    if Read::by_ref(&mut file)
        .take(MAX_LOCK_BYTES.saturating_add(1))
        .read_to_end(&mut bytes)
        .is_err()
    {
        return String::from("active holder");
    }
    let Ok(raw) = String::from_utf8(bytes) else {
        return String::from("active holder");
    };
    parse_record(&raw).map_or_else(
        || String::from("active holder"),
        |record| format!("pid {}", record.pid),
    )
}

fn open_regular_lock_file(lock_path: &Path) -> OracleResult<File> {
    match fs::symlink_metadata(lock_path) {
        Ok(meta) => {
            if meta.file_type().is_symlink() {
                return Err(
                    format!("symlink rejected for Lake lock: {}", lock_path.display()).into(),
                );
            }
            if !meta.is_file() {
                return Err(format!(
                    "Lake lock path is not a regular file: {}",
                    lock_path.display()
                )
                .into());
            }
        }
        Err(err) if err.kind() == ErrorKind::NotFound => {}
        Err(err) => return Err(err.into()),
    }
    let mut opts = OpenOptions::new();
    opts.read(true).write(true).create(true);
    #[cfg(unix)]
    {
        opts.mode(0o600);
        opts.custom_flags(UNIX_OPEN_FLAGS);
    }
    let file = match opts.open(lock_path) {
        Ok(file) => file,
        Err(err) => {
            if fs::symlink_metadata(lock_path).is_ok_and(|meta| meta.file_type().is_symlink()) {
                return Err(
                    format!("symlink rejected for Lake lock: {}", lock_path.display()).into(),
                );
            }
            return Err(err.into());
        }
    };
    let opened_meta = file.metadata()?;
    if !opened_meta.is_file() {
        return Err(format!(
            "Lake lock descriptor is not a regular file: {}",
            lock_path.display()
        )
        .into());
    }
    Ok(file)
}

fn try_acquire_once(lock_path: &Path, token: &str) -> OracleResult<AcquireAttempt> {
    let mut file = open_regular_lock_file(lock_path)?;
    let opened_meta = file.metadata()?;
    match file.try_lock() {
        Ok(()) => {}
        Err(TryLockError::WouldBlock) => return Ok(AcquireAttempt::Busy),
        Err(TryLockError::Error(err)) => return Err(err.into()),
    }
    let path_meta = match fs::symlink_metadata(lock_path) {
        Ok(meta) => meta,
        Err(err) if err.kind() == ErrorKind::NotFound => return Ok(AcquireAttempt::Retry),
        Err(err) => return Err(err.into()),
    };
    if path_meta.file_type().is_symlink() {
        return Err(format!("symlink rejected for Lake lock: {}", lock_path.display()).into());
    }
    if !path_meta.is_file() {
        return Err(format!(
            "Lake lock path is not a regular file: {}",
            lock_path.display()
        )
        .into());
    }
    if file_identity(&path_meta) != file_identity(&opened_meta) {
        return Ok(AcquireAttempt::Retry);
    }
    let payload = format_record(std::process::id(), token, now_epoch_ms());
    file.set_len(0)?;
    file.seek(SeekFrom::Start(0))?;
    file.write_all(payload.as_bytes())?;
    file.flush()?;
    Ok(AcquireAttempt::Acquired(LakeLockGuard { file }))
}

fn timeout_error(lock_path: &Path, timeout_ms: u64) -> Box<dyn Error> {
    let holder = describe_lock_holder(lock_path);
    format!(
        "timed out after {timeout_ms}ms waiting for Lake workspace lock {} held by {holder}",
        lock_path.display()
    )
    .into()
}

pub fn acquire_lake_lock_with_hooks<FNow, FSleep>(
    workspace_dir: &Path,
    options: LakeLockOptions,
    mut elapsed_fn: FNow,
    mut sleep_fn: FSleep,
) -> OracleResult<LakeLockGuard>
where
    FNow: FnMut() -> Duration,
    FSleep: FnMut(Duration),
{
    if options.poll < Duration::from_millis(1) {
        return Err("Lake lock poll interval must be >= 1ms".into());
    }
    let timeout_ms = u64::try_from(options.timeout.as_millis()).unwrap_or(u64::MAX);
    let lock_path = resolve_lock_path(workspace_dir)?;
    let token = next_token();
    loop {
        match try_acquire_once(&lock_path, &token)? {
            AcquireAttempt::Acquired(guard) => return Ok(guard),
            AcquireAttempt::Busy | AcquireAttempt::Retry => {}
        }
        let elapsed = elapsed_fn();
        if elapsed >= options.timeout {
            return Err(timeout_error(&lock_path, timeout_ms));
        }
        let remaining = options.timeout.saturating_sub(elapsed);
        sleep_fn(options.poll.min(remaining));
        if elapsed_fn() >= options.timeout {
            return Err(timeout_error(&lock_path, timeout_ms));
        }
    }
}

pub fn acquire_lake_lock(
    workspace_dir: &Path,
    options: LakeLockOptions,
) -> OracleResult<LakeLockGuard> {
    let started_at = Instant::now();
    acquire_lake_lock_with_hooks(
        workspace_dir,
        options,
        || started_at.elapsed(),
        thread::sleep,
    )
}

pub fn run_child_with_stdin(
    cmd: &mut Command,
    input: &[u8],
) -> OracleResult<(ExitStatus, Vec<u8>)> {
    let spawned = cmd.stdin(Stdio::piped()).stdout(Stdio::piped()).spawn()?;
    let mut child = ChildGuard::new(spawned);
    {
        let mut stdin = child.take_stdin().ok_or("missing child stdin")?;
        stdin.write_all(input)?;
    }
    let mut stdout = child.take_stdout().ok_or("missing child stdout")?;
    let mut bytes = Vec::new();
    stdout.read_to_end(&mut bytes)?;
    let status = child.wait()?;
    Ok((status, bytes))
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
    let mut cmd = Command::new("lake");
    cmd.current_dir(&dir)
        .env("GIT_OPTIONAL_LOCKS", "0")
        .args(["env", "lean", "--stdin"]);
    let (status, stdout) = run_child_with_stdin(&mut cmd, script.as_bytes())?;
    let rows = String::from_utf8(stdout)?;
    if !status.success() {
        return Err(format!("Lean {label} failed: {rows}").into());
    }
    Ok(Some(rows))
}
