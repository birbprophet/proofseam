import { spawn } from "node:child_process";
import { isAbsolute, join, relative } from "node:path";
import { fileURLToPath } from "node:url";

import { expect, it } from "@effect/vitest";
import * as Effect from "effect/Effect";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { mutantTargetDir } from "./kcheck-mutant-harness.fake.ts";

class HarnessLockError extends Schema.TaggedError<
  HarnessLockError,
  { readonly brand: unique symbol }
>()("HarnessLockError", {
  message: Schema.String,
  cause: Schema.optional(Schema.Defect()),
}) {}

const ROOT = fileURLToPath(new URL("../../../../", import.meta.url));
const TARGET_DIR = join(ROOT, "rust", "target");
const SUITES = [
  "arena_boundary",
  "cli",
  "conformance",
  "session_boundary",
  "whnf_boundary",
  "proofseam-kcheck",
] as const;
const OPT_LEVELS = ["0", "1"] as const;
const INVALID_SUITES = [
  "",
  ".",
  "..",
  "../escape",
  "a/b",
  "a\\b",
  "suite name",
  "suite\u0000name",
] as const;
const isStrictlyInside = (parent: string, child: string): boolean => {
  const rel = relative(parent, child);
  return rel !== "" && !Str.startsWith("..")(rel) && !isAbsolute(rel);
};

const HARNESS = relative(
  ROOT,
  fileURLToPath(new URL("./kcheck-mutant-harness.fake.ts", import.meta.url))
);

const ASSERTION_EXIT = 42;

const COMPILE = `
import assert from "node:assert/strict";
import childProcess from "node:child_process";
import { statSync, writeFileSync } from "node:fs";
import { syncBuiltinESMExports } from "node:module";
import { join, sep } from "node:path";

const [, suite, optLevel] = process.argv;
const expected = join(process.cwd(), "rust", "target", "kcheck-mutants", "opt" + optLevel, suite);
const spawn = childProcess.spawnSync;
let invoked = false;
childProcess.spawnSync = (command, args, options) => {
  assert.equal(command, "cargo");
  assert.equal(args[args.indexOf("--target-dir") + 1], expected);
  assert.equal(options.env.CARGO_TARGET_DIR, expected);
  assert.equal(options.env.CARGO_BUILD_BUILD_DIR, expected);
  assert.equal(options.env.CARGO_PROFILE_DEV_OPT_LEVEL, optLevel);
  const flag = suite === "proofseam-kcheck" ? "--bin" : "--test";
  assert.equal(args[args.indexOf(flag) + 1], suite);
  invoked = true;
  return spawn(command, args, options);
};
syncBuiltinESMExports();
const { compileTarget } = await import(${JSON.stringify(`./${HARNESS}`)});
try {
const binary = compileTarget({ suite, optLevel });
assert(invoked);
assert(binary.startsWith(expected + sep), binary);
assert(statSync(binary).isFile());
if (suite === "conformance" && process.platform === "linux") {
  const helper = childProcess.spawn("sleep", ["135"], { detached: true, stdio: "ignore" });
  assert(helper.pid);
  writeFileSync("survivor", String(helper.pid));
  helper.unref();
}
} catch (error) {
  if (!(error instanceof assert.AssertionError)) throw error;
  console.error(error);
  process.exitCode = ${ASSERTION_EXIT};
}
`;

const HOLDER = `
import fcntl, pathlib, sys
files = []
for path in map(pathlib.Path, sys.argv[1:]):
    path.parent.mkdir(parents=True, exist_ok=True)
    stream = path.open("a+")
    fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
    files.append(stream)
print("READY", flush=True)
if sys.stdin.readline().strip() != "release":
    sys.exit(1)
`;

const SUPERVISE = `
import ctypes, fcntl, os, select, shutil, signal, subprocess, sys, tempfile, time
from pathlib import Path

node, holder_code, compile_code = sys.argv[1:]
if sys.platform == "linux":
    PR_SET_CHILD_SUBREAPER = 36
    if ctypes.CDLL(None).prctl(PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0):
        raise RuntimeError("cannot reap orphaned compilers")

cancelled = False

def cancel(signum, frame):
    global cancelled
    cancelled = True

for sig in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
    signal.signal(sig, cancel)

def probe(paths):
    for path in paths:
        with path.open("r+") as stream:
            try:
                fcntl.flock(stream, fcntl.LOCK_EX | fcntl.LOCK_NB)
            except BlockingIOError:
                continue
            raise RuntimeError(f"missing contention on {path}")

def check(holder, deadline):
    if status(holder) is not None:
        raise RuntimeError("lock holder exited early")
    if time.monotonic() >= deadline:
        raise TimeoutError("Cargo contention deadline exceeded")
    if cancelled or select.select([sys.stdin], [], [], 0)[0]:
        raise RuntimeError("contention test cancelled")

def status(child):
    event = os.waitid(os.P_PID, child.pid, os.WEXITED | os.WNOHANG | os.WNOWAIT)
    if event is None:
        return None
    return event.si_status if event.si_code == os.CLD_EXITED else -event.si_status

def run(root, children):
    target = root / "rust/target"
    paths = [base / "debug" / name for base in (target, target / "opt1")
             for name in (".cargo-build-lock", ".cargo-lock", ".cargo-artifact-lock")]
    holder = subprocess.Popen([sys.executable, "-c", holder_code, *paths],
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, start_new_session=True)
    children.append(holder)
    deadline = time.monotonic() + 5
    while not select.select([holder.stdout], [], [], 0.05)[0]:
        check(holder, deadline)
    if holder.stdout.readline().strip() != b"READY":
        raise RuntimeError("lock acquisition failed")
    probe(paths)
    deadline = time.monotonic() + 110
    env = {key: os.environ[key] for key in ("PATH", "HOME", "RUSTUP_HOME", "RUSTUP_TOOLCHAIN", "TMPDIR")
           if key in os.environ}
    env.update(CARGO_HOME=str(root / ".cargo"), CARGO_TARGET_DIR=str(target),
               CARGO_BUILD_BUILD_DIR=str(target))
    for suite, level in [("arena_boundary", "0"), ("whnf_boundary", "0"),
                         ("conformance", "1"), ("proofseam-kcheck", "1")]:
        children.append(subprocess.Popen([node, "--input-type=module", "-e", compile_code, suite, level],
            cwd=root, env=env, stdin=subprocess.DEVNULL, start_new_session=True))
    while True:
        check(holder, deadline)
        statuses = [status(child) for child in children[1:]]
        if any(statuses) and all(code in (None, 0, ${ASSERTION_EXIT}) for code in statuses):
            sys.exit(${ASSERTION_EXIT})
        if any(statuses):
            raise RuntimeError(f"compile failed: {statuses}")
        if None not in statuses:
            break
        time.sleep(0.05)
    probe(paths)
    check(holder, deadline)
    holder.stdin.write(b"release\\n")
    holder.stdin.close()
    deadline = time.monotonic() + 1
    while status(holder) is None:
        if time.monotonic() >= deadline:
            raise TimeoutError("lock holder did not exit")
        time.sleep(0.01)
    if status(holder) != 0:
        raise RuntimeError("lock holder failed at release")
    if sys.platform == "linux":
        return int((root / "survivor").read_text())

def stop_adopted():
    for entry in Path("/proc").iterdir():
        if not entry.name.isdecimal():
            continue
        try:
            pid = int(entry.name)
            if os.waitid(os.P_PID, pid, os.WEXITED | os.WNOHANG | os.WNOWAIT) is None:
                os.kill(pid, signal.SIGKILL)
        except (ChildProcessError, ProcessLookupError):
            continue

def reap(children):
    deadline = time.monotonic() + 2
    for child in children:
        try:
            os.killpg(child.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    killed = set()
    while time.monotonic() < deadline:
        try:
            pid, result = os.waitpid(-1, os.WNOHANG)
        except ChildProcessError:
            return killed
        if pid == 0:
            if sys.platform == "linux":
                stop_adopted()
            time.sleep(0.01)
        elif os.waitstatus_to_exitcode(result) == -signal.SIGKILL:
            killed.add(pid)
    raise TimeoutError("fixture descendants still running after cleanup")

root = Path(tempfile.mkdtemp(prefix="kcheck-locks-")).resolve()
children = []
try:
    rust = root / "rust"
    (rust / "src").mkdir(parents=True)
    (rust / "tests").mkdir()
    package = 'name = "proofseam-kcheck"\\nversion = "0.1.0"\\n'
    (rust / "Cargo.toml").write_text('[package]\\n' + package + 'edition = "2024"\\n')
    (rust / "Cargo.lock").write_text('version = 4\\n[[package]]\\n' + package)
    (rust / "src/main.rs").write_text("fn main() {}")
    for suite in ("arena_boundary", "whnf_boundary", "conformance"):
        (rust / "tests" / (suite + ".rs")).touch()
    for name in ("rust-toolchain.toml", "package.json", "packages/core/package.json",
                 "packages/core/src/exhaustive.fake.ts", ${JSON.stringify(HARNESS)}):
        (root / name).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(name, root / name)
    for name in ("node_modules", "packages/core/node_modules"):
        if Path(name).exists():
            (root / name).symlink_to(Path(name).resolve(), target_is_directory=True)
    survivor = run(root, children)
finally:
    killed = reap(children)
    shutil.rmtree(root)
if survivor is not None and survivor not in killed:
    raise RuntimeError("surviving compiler helper was not killed and reaped")
`;

const contention = Effect.callback<void, HarnessLockError>((resume) => {
  const child = spawn(
    "python3",
    ["-c", SUPERVISE, process.execPath, HOLDER, COMPILE],
    {
      cwd: ROOT,
      detached: true,
      stdio: ["pipe", "ignore", "pipe"],
    }
  );
  let stderr = "";
  child.stderr.on("data", (chunk: Buffer) => {
    stderr += chunk.toString("utf8");
  });
  child.once("error", (cause) => {
    resume(
      Effect.fail(HarnessLockError.make({ message: cause.message, cause }))
    );
  });
  const closed = new Promise<void>((resolve) => {
    child.once("close", (code) => {
      resolve();
      if (code === ASSERTION_EXIT) {
        resume(Effect.sync(() => expect(code, stderr).toBe(0)));
        return;
      }
      resume(
        code === 0
          ? Effect.void
          : Effect.fail(
              HarnessLockError.make({
                message: `Cargo contention failed: ${stderr}`,
              })
            )
      );
    });
  });
  return Effect.promise(() => {
    child.stdin.end();
    return closed;
  });
});

it.effect(
  "keeps target directories isolated, deterministic, bounded, and safe",
  () =>
    Effect.gen(function* () {
      const seen = new Map<string, string>();
      const valid = yield* exhaustive({
        axes: { suite: SUITES, optLevel: OPT_LEVELS },
        prop: ({ suite, optLevel }) =>
          Effect.sync(() => {
            const first = mutantTargetDir({ suite, optLevel });
            const second = mutantTargetDir({ suite, optLevel });
            expect(second).toBe(first);
            expect(isStrictlyInside(TARGET_DIR, first), first).toBe(true);
            expect(first).not.toBe(TARGET_DIR);
            expect(first).not.toBe(join(TARGET_DIR, "opt1"));
            const key = `${suite}:opt${optLevel}`;
            const prior = seen.get(first);
            expect(
              prior,
              `${key} shares ${first} with ${prior ?? ""}`
            ).toBeUndefined();
            seen.set(first, key);
          }),
      });
      expect(valid._tag, JSON.stringify(valid)).toBe("Passed");

      const invalid = yield* exhaustive({
        axes: { suite: INVALID_SUITES, optLevel: OPT_LEVELS },
        prop: ({ suite, optLevel }) =>
          Effect.sync(() => {
            expect(() => mutantTargetDir({ suite, optLevel }), suite).toThrow(
              "not a valid Cargo target name"
            );
          }),
      });
      expect(invalid._tag, JSON.stringify(invalid)).toBe("Passed");
    })
);

it.effect(
  "compiles concurrently while rust/target and rust/target/opt1 locks are held",
  () => contention,
  119_000
);
