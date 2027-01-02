import { spawn, spawnSync } from "node:child_process";
import {
  chmodSync,
  closeSync,
  constants,
  existsSync,
  lstatSync,
  mkdirSync,
  mkdtempSync,
  openSync,
  readFileSync,
  rmSync,
  symlinkSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { expect, it } from "@effect/vitest";
import * as E from "effect/Effect";
import * as Fiber from "effect/Fiber";
import * as R from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import {
  formatLakeLockRecord,
  LAKE_GIT_ENV,
  LAKE_WORKSPACE_LOCK_FILE,
  parseLakeLockRecord,
  resolveLakeLockPaths,
  withLakeWorkspaceLock,
  withLakeWorkspaceLockPromise,
} from "./lake-lock.ts";
import { auditLeanProofRoot } from "./lean-root-audit.ts";

const makeTmp = (prefix: string): string => mkdtempSync(join(tmpdir(), prefix));

it.effect(
  "parses formatted Lake lock records and rejects every malformed, NUL, oversized, or out-of-range record",
  () =>
    E.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          pid: [1, 42, 65_535, 0xffffffff] as const,
          token: [
            "0000000000000000",
            "0123456789abcdef",
            "deadbeefcafebabe",
          ] as const,
          startedMs: [0, 1, 1_700_000_000_000] as const,
        },
        prop: ({ pid, startedMs, token }) =>
          E.sync(() => {
            const raw = formatLakeLockRecord({ pid, token, startedMs });
            const parsed = parseLakeLockRecord(raw);
            expect(R.isSuccess(parsed)).toBe(true);
            if (R.isSuccess(parsed))
              expect(parsed.success).toEqual({ pid, token, startedMs });
          }),
      });
      expect(verdict._tag).toBe("Passed");

      const invalidCases = [
        "",
        "pid=0\ntoken=0123456789abcdef\nstarted_ms=1\n",
        "pid=01\ntoken=0123456789abcdef\nstarted_ms=1\n",
        "pid=4294967296\ntoken=0123456789abcdef\nstarted_ms=1\n",
        "pid=42\ntoken=0123456789abcde\nstarted_ms=1\n",
        "pid=42\ntoken=0123456789ABCDEF\nstarted_ms=1\n",
        "pid=42\ntoken=0123456789abcdef\nstarted_ms=-1\n",
        "pid=42\ntoken=0123456789abcdef\nstarted_ms=1\nextra=true\n",
        "pid=42\ntoken=0123456789abcdef\0\nstarted_ms=1\n",
        `pid=42\ntoken=0123456789abcdef\nstarted_ms=${Str.repeat(1100)("0")}1\n`,
        `${formatLakeLockRecord({ pid: 42, token: "0123456789abcdef", startedMs: 1 })}${Str.repeat(1100)("x")}`,
      ] as const;
      for (const bad of invalidCases) {
        expect(R.isFailure(parseLakeLockRecord(bad)), bad).toBe(true);
      }
      expect(LAKE_GIT_ENV).toEqual({ GIT_OPTIONAL_LOCKS: "0" });
    })
);

const expectFailCode = (
  res: R.Result<unknown, { readonly code: string }>,
  code: string
): void => {
  expect(R.isFailure(res)).toBe(true);
  if (R.isFailure(res)) expect(res.failure.code).toBe(code);
};

it.effect(
  "fails closed on invalid options, missing or symlinked workspace/.lake/lock paths, and non-regular lock entries",
  () =>
    E.gen(function* () {
      const tmp = makeTmp("ps-lake-lock-refusal-");
      try {
        const ws = join(tmp, "ws");
        mkdirSync(ws);

        const badOpts = [
          { workspaceDir: "", expected: "missing-workspace" },
          { workspaceDir: `${ws}\0bad`, expected: "missing-workspace" },
          { workspaceDir: join(tmp, "absent"), expected: "missing-workspace" },
          { workspaceDir: ws, timeoutMs: -1, expected: "invalid-options" },
          { workspaceDir: ws, pollMs: 0, expected: "invalid-options" },
        ] as const;
        for (const tc of badOpts) {
          const res = yield* withLakeWorkspaceLock({
            ...tc,
            effect: E.succeed("ok"),
          }).pipe(E.result);
          expectFailCode(res, tc.expected);
        }

        const fileAsWs = join(tmp, "not-dir");
        writeFileSync(fileAsWs, "x");
        expectFailCode(resolveLakeLockPaths(fileAsWs), "missing-workspace");

        const symWs = join(tmp, "sym-ws");
        symlinkSync(ws, symWs);
        expectFailCode(resolveLakeLockPaths(symWs), "symlink-rejected");

        const targetDir = join(tmp, "target");
        mkdirSync(targetDir);
        const wsLakeSym = join(tmp, "ws-lake-sym");
        mkdirSync(wsLakeSym);
        symlinkSync(targetDir, join(wsLakeSym, ".lake"));
        expectFailCode(resolveLakeLockPaths(wsLakeSym), "symlink-rejected");

        const wsLakeFile = join(tmp, "ws-lake-file");
        mkdirSync(wsLakeFile);
        writeFileSync(join(wsLakeFile, ".lake"), "not-a-dir");
        expectFailCode(resolveLakeLockPaths(wsLakeFile), "invalid-lock-file");

        const wsLockSym = join(tmp, "ws-lock-sym");
        mkdirSync(join(wsLockSym, ".lake"), { recursive: true });
        const decoy = join(targetDir, "decoy.lock");
        const decoyContent = formatLakeLockRecord({
          pid: 999_999,
          token: "0123456789abcdef",
          startedMs: 1,
        });
        writeFileSync(decoy, decoyContent);
        symlinkSync(decoy, join(wsLockSym, ".lake", LAKE_WORKSPACE_LOCK_FILE));
        const lockSymRes = yield* withLakeWorkspaceLock({
          workspaceDir: wsLockSym,
          timeoutMs: 200,
          pollMs: 10,
          effect: E.succeed("ok"),
        }).pipe(E.result);
        expectFailCode(lockSymRes, "symlink-rejected");
        expect(readFileSync(decoy, "utf8")).toBe(decoyContent);

        const wsLockDir = join(tmp, "ws-lock-dir");
        mkdirSync(join(wsLockDir, ".lake", LAKE_WORKSPACE_LOCK_FILE), {
          recursive: true,
        });
        const lockDirRes = yield* withLakeWorkspaceLock({
          workspaceDir: wsLockDir,
          timeoutMs: 200,
          pollMs: 10,
          effect: E.succeed("ok"),
        }).pipe(E.result);
        expectFailCode(lockDirRes, "invalid-lock-file");
      } finally {
        rmSync(tmp, { recursive: true, force: true });
      }
    })
);

it.effect(
  "serializes concurrent contenders with OS flock, preserves the lock inode without unlinking, enforces deadlines, and recovers immediately on crash, failure, or interruption",
  () =>
    E.gen(function* () {
      const tmp = makeTmp("ps-lake-lock-conc-");
      try {
        const ws = join(tmp, "ws");
        mkdirSync(ws);

        let active = 0;
        let maxActive = 0;
        const ran: Array<number> = [];
        const concRes = yield* E.forEach(
          [1, 2, 3, 4],
          (id) =>
            withLakeWorkspaceLock({
              workspaceDir: ws,
              timeoutMs: 2_000,
              pollMs: 10,
              effect: E.promise(async () => {
                active += 1;
                if (active > maxActive) maxActive = active;
                await new Promise((resolve) => setTimeout(resolve, 25));
                ran.push(id);
                active -= 1;
              }),
            }),
          { concurrency: 4, discard: true }
        ).pipe(E.result);
        expect(R.isSuccess(concRes)).toBe(true);
        expect(maxActive).toBe(1);
        expect(ran.length).toBe(4);
        const lockPath = join(ws, ".lake", LAKE_WORKSPACE_LOCK_FILE);
        expect(existsSync(lockPath)).toBe(true);
        const initialStat = lstatSync(lockPath);

        const heldResult = yield* withLakeWorkspaceLock({
          workspaceDir: ws,
          timeoutMs: 1_000,
          pollMs: 10,
          effect: E.gen(function* () {
            const heldMeta = readFileSync(lockPath, "utf8");
            expect(Str.includes(`pid=${String(process.pid)}\n`)(heldMeta)).toBe(
              true
            );
            const immediate = yield* withLakeWorkspaceLock({
              workspaceDir: ws,
              timeoutMs: 0,
              pollMs: 10,
              effect: E.succeed("should-not-run"),
            }).pipe(E.result);
            expect(R.isFailure(immediate)).toBe(true);
            if (R.isFailure(immediate)) {
              expect(immediate.failure.code).toBe("lock-timeout");
              expect(
                Str.includes(`pid ${String(process.pid)}`)(
                  immediate.failure.message
                )
              ).toBe(true);
            }
            return yield* withLakeWorkspaceLock({
              workspaceDir: ws,
              timeoutMs: 60,
              pollMs: 10,
              effect: E.succeed("should-not-run"),
            }).pipe(E.result);
          }),
        }).pipe(E.result);
        expect(R.isSuccess(heldResult)).toBe(true);
        if (R.isSuccess(heldResult)) {
          expect(R.isFailure(heldResult.success)).toBe(true);
          if (R.isFailure(heldResult.success))
            expect(heldResult.success.failure.code).toBe("lock-timeout");
        }
        const afterStat = lstatSync(lockPath);
        expect(afterStat.dev).toBe(initialStat.dev);
        expect(afterStat.ino).toBe(initialStat.ino);

        const failedEffect = yield* withLakeWorkspaceLock({
          workspaceDir: ws,
          timeoutMs: 1_000,
          pollMs: 10,
          effect: E.fail("boom"),
        }).pipe(E.result);
        expect(R.isFailure(failedEffect)).toBe(true);
        const afterFail = yield* withLakeWorkspaceLock({
          workspaceDir: ws,
          timeoutMs: 0,
          pollMs: 10,
          effect: E.succeed("reacquired"),
        }).pipe(E.result);
        expect(R.isSuccess(afterFail)).toBe(true);
        if (R.isSuccess(afterFail))
          expect(afterFail.success).toBe("reacquired");

        const acquiredFlag = join(tmp, "fiber-acquired");
        const fiber = yield* E.forkChild(
          withLakeWorkspaceLock({
            workspaceDir: ws,
            timeoutMs: 1_000,
            pollMs: 10,
            effect: E.sync(() => {
              writeFileSync(acquiredFlag, "yes");
            }).pipe(E.andThen(E.never)),
          })
        );
        yield* E.promise(async () => {
          for (let i = 0; i < 60 && !existsSync(acquiredFlag); i += 1)
            await new Promise((resolve) => setTimeout(resolve, 10));
        });
        expect(existsSync(acquiredFlag)).toBe(true);
        const whileHeld = yield* withLakeWorkspaceLock({
          workspaceDir: ws,
          timeoutMs: 0,
          pollMs: 10,
          effect: E.succeed("blocked"),
        }).pipe(E.result);
        expect(R.isFailure(whileHeld)).toBe(true);
        yield* Fiber.interrupt(fiber);
        const afterInterrupt = yield* withLakeWorkspaceLock({
          workspaceDir: ws,
          timeoutMs: 0,
          pollMs: 10,
          effect: E.succeed("unlocked"),
        }).pipe(E.result);
        expect(R.isSuccess(afterInterrupt)).toBe(true);
        if (R.isSuccess(afterInterrupt))
          expect(afterInterrupt.success).toBe("unlocked");

        const readyFlag = join(tmp, "child-ready");
        const holder = spawn(
          "python3",
          [
            "-c",
            'import fcntl, os, pathlib, sys, time\nf = open(sys.argv[1], "r+")\nfcntl.flock(f.fileno(), fcntl.LOCK_EX)\nf.seek(0)\nf.truncate()\nf.write(f"pid={os.getpid()}\\ntoken=deadbeef01234567\\nstarted_ms=1\\n")\nf.flush()\npathlib.Path(sys.argv[2]).write_text("ready")\ntime.sleep(30)\n',
            lockPath,
            readyFlag,
          ],
          { stdio: "ignore" }
        );
        try {
          yield* E.promise(async () => {
            for (let i = 0; i < 100 && !existsSync(readyFlag); i += 1)
              await new Promise((resolve) => setTimeout(resolve, 10));
          });
          expect(existsSync(readyFlag)).toBe(true);
          const blockedByChild = yield* withLakeWorkspaceLock({
            workspaceDir: ws,
            timeoutMs: 60,
            pollMs: 10,
            effect: E.succeed("blocked"),
          }).pipe(E.result);
          expect(R.isFailure(blockedByChild)).toBe(true);
          if (R.isFailure(blockedByChild))
            expect(blockedByChild.failure.code).toBe("lock-timeout");
          holder.kill("SIGKILL");
          yield* E.promise(
            () =>
              new Promise<void>((resolve) => {
                holder.once("exit", () => resolve());
              })
          );
          const recovered = yield* withLakeWorkspaceLock({
            workspaceDir: ws,
            timeoutMs: 1_000,
            pollMs: 10,
            effect: E.sync(() => readFileSync(lockPath, "utf8")),
          });
          expect(Str.includes(`pid=${String(process.pid)}\n`)(recovered)).toBe(
            true
          );
          expect(Str.includes("deadbeef01234567")(recovered)).toBe(false);
        } finally {
          holder.kill("SIGKILL");
        }

        const promised = yield* E.promise(() =>
          withLakeWorkspaceLockPromise({
            workspaceDir: ws,
            timeoutMs: 1_000,
            pollMs: 10,
            run: () => {
              expect(
                Str.includes(`pid=${String(process.pid)}\n`)(
                  readFileSync(lockPath, "utf8")
                )
              ).toBe(true);
              return Promise.resolve(42);
            },
          })
        );
        expect(promised).toBe(42);
      } finally {
        rmSync(tmp, { recursive: true, force: true });
      }
    })
);

it.effect(
  "auditLeanProofRoot serializes concurrent Lake runs on one proof root with GIT_OPTIONAL_LOCKS=0 and fails closed on lock errors",
  () =>
    E.gen(function* () {
      const tmp = makeTmp("ps-lake-audit-lock-");
      try {
        const rootDir = join(tmp, "proof-root");
        mkdirSync(rootDir, { recursive: true });
        writeFileSync(join(rootDir, "lakefile.toml"), 'name = "demo"\n');
        writeFileSync(
          join(rootDir, "Demo.lean"),
          "theorem ok : True := trivial\n"
        );

        const stateDir = join(tmp, "state");
        mkdirSync(stateDir, { recursive: true });
        const activeFile = join(stateDir, "active");
        const overlapFile = join(stateDir, "overlap");
        const gitEnvFile = join(stateDir, "git-env");
        const fakeLake = join(tmp, "fake-lake");
        writeFileSync(
          fakeLake,
          `#!/bin/sh
set -eu
printf '%s\\n' "\${GIT_OPTIONAL_LOCKS:-unset}" >> "${gitEnvFile}"
if [ -f "${activeFile}" ]; then
  echo "overlap" >> "${overlapFile}"
  exit 9
fi
echo "$$" > "${activeFile}"
sleep 0.05
if [ "$1" = "--wfail" ]; then
  rm -f "${activeFile}"
  exit 0
fi
input="$(cat)"
nonce="$(printf '%s' "$input" | sed -n 's/.*AX_BEGIN:\\([A-Za-z0-9_]*\\):0:.*/\\1/p' | head -n 1)"
printf 'AX_BEGIN:%s:0:ok\\n' "$nonce"
printf 'AX_META:%s:0:ok:theorem:Demo\\n' "$nonce"
printf "'ok' does not depend on any axioms\\n"
printf 'AX_END:%s:0\\n' "$nonce"
printf 'AX_DONE:%s:1\\n' "$nonce"
rm -f "${activeFile}"
`,
          { mode: 0o755 }
        );
        chmodSync(fakeLake, 0o755);

        const [first, second] = yield* E.all(
          [
            auditLeanProofRoot({
              rootDir,
              imports: ["Demo"],
              theorems: ["ok"],
              lakeBin: fakeLake,
              timeoutMs: 10_000,
            }),
            auditLeanProofRoot({
              rootDir,
              imports: ["Demo"],
              theorems: ["ok"],
              lakeBin: fakeLake,
              timeoutMs: 10_000,
            }),
          ],
          { concurrency: 2 }
        );
        expect(first.ok, first.error).toBe(true);
        expect(second.ok, second.error).toBe(true);
        expect(existsSync(overlapFile)).toBe(false);
        const recordedEnv = Str.split("\n")(
          Str.trim(readFileSync(gitEnvFile, "utf8"))
        );
        expect(recordedEnv.length).toBe(4);
        for (const value of recordedEnv) expect(value).toBe("0");

        const timedOut = yield* withLakeWorkspaceLock({
          workspaceDir: rootDir,
          timeoutMs: 1_000,
          pollMs: 10,
          effect: auditLeanProofRoot({
            rootDir,
            imports: ["Demo"],
            theorems: ["ok"],
            lakeBin: fakeLake,
            timeoutMs: 80,
          }),
        });
        expect(timedOut.ok).toBe(false);
        expect(timedOut.errorCode).toBe("timeout");

        const symRoot = join(tmp, "sym-root");
        mkdirSync(symRoot, { recursive: true });
        writeFileSync(join(symRoot, "lakefile.toml"), 'name = "demo"\n');
        writeFileSync(
          join(symRoot, "Demo.lean"),
          "theorem ok : True := trivial\n"
        );
        symlinkSync(stateDir, join(symRoot, ".lake"));
        const symAudit = yield* auditLeanProofRoot({
          rootDir: symRoot,
          imports: ["Demo"],
          theorems: ["ok"],
          lakeBin: fakeLake,
          timeoutMs: 1_000,
        });
        expect(symAudit.ok).toBe(false);
        expect(symAudit.errorCode).toBe("symlink-rejected");
      } finally {
        rmSync(tmp, { recursive: true, force: true });
      }
    })
);

const holdFlockFd = (lockPath: string): number => {
  const fd = openSync(lockPath, constants.O_RDWR | constants.O_CREAT, 0o600);
  const res = spawnSync(
    "python3",
    ["-c", "import fcntl; fcntl.flock(3, fcntl.LOCK_EX | fcntl.LOCK_NB)"],
    { stdio: ["ignore", "ignore", "ignore", fd] }
  );
  if (res.status !== 0) closeSync(fd);
  expect(res.status).toBe(0);
  return fd;
};

const runDeadlineCase = (
  ws: string,
  lockPath: string,
  afterSleepDelta: number
) =>
  E.gen(function* () {
    const fd = holdFlockFd(lockPath);
    const state = { calls: 0, entered: false, released: false };
    const release = (): void => {
      if (state.released) return;
      state.released = true;
      closeSync(fd);
    };
    try {
      const result = yield* withLakeWorkspaceLock({
        workspaceDir: ws,
        timeoutMs: 50,
        pollMs: 1,
        nowMs: () => {
          state.calls += 1;
          if (state.calls === 1) return 1_000;
          if (state.calls === 2) {
            release();
            return 1_010;
          }
          return 1_000 + afterSleepDelta;
        },
        effect: E.sync(() => {
          state.entered = true;
          return "acquired";
        }),
      }).pipe(E.result);
      return { result, ...state };
    } finally {
      release();
    }
  });

it.effect(
  "rejects expired deadlines before retrying after sleep even when the lock becomes free",
  () =>
    E.gen(function* () {
      const tmp = makeTmp("ps-lake-lock-deadline-");
      try {
        const ws = join(tmp, "ws");
        mkdirSync(join(ws, ".lake"), { recursive: true });
        const lockPath = join(ws, ".lake", LAKE_WORKSPACE_LOCK_FILE);

        const expired = yield* runDeadlineCase(ws, lockPath, 50);
        expect(R.isFailure(expired.result)).toBe(true);
        if (R.isFailure(expired.result))
          expect(expired.result.failure.code).toBe("lock-timeout");
        expect(expired.entered).toBe(false);
        expect(expired.calls).toBe(3);
        expect(expired.released).toBe(true);

        const immediate = yield* withLakeWorkspaceLock({
          workspaceDir: ws,
          timeoutMs: 0,
          pollMs: 1,
          effect: E.succeed("immediate-ok"),
        }).pipe(E.result);
        expect(R.isSuccess(immediate)).toBe(true);
        if (R.isSuccess(immediate))
          expect(immediate.success).toBe("immediate-ok");

        const before = yield* runDeadlineCase(ws, lockPath, 49);
        expect(R.isSuccess(before.result)).toBe(true);
        if (R.isSuccess(before.result))
          expect(before.result.success).toBe("acquired");
        expect(before.entered).toBe(true);
        expect(before.calls).toBe(3);
        expect(before.released).toBe(true);
      } finally {
        rmSync(tmp, { recursive: true, force: true });
      }
    })
);
