import { spawn } from "node:child_process";
import {
  chmodSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  symlinkSync,
  utimesSync,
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
  classifyLakeLockState,
  defaultIsPidAlive,
  formatLakeLockRecord,
  LAKE_GIT_ENV,
  LAKE_WORKSPACE_LOCK_FILE,
  LAKE_WORKSPACE_RECLAIM_FILE,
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
      expect(defaultIsPidAlive(process.pid)).toBe(true);
      expect(defaultIsPidAlive(0)).toBe(false);
      expect(defaultIsPidAlive(-1)).toBe(false);
      expect(defaultIsPidAlive(0x1_0000_0000)).toBe(false);
      expect(LAKE_GIT_ENV).toEqual({ GIT_OPTIONAL_LOCKS: "0" });
    })
);

it.effect(
  "classifies live, dead-PID, young-uninitialized, and expired Lake locks across every state combination",
  () =>
    E.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          hasRecord: [true, false] as const,
          pidAlive: [true, false] as const,
          ageRelation: ["young", "boundary", "old"] as const,
        },
        prop: ({ ageRelation, hasRecord, pidAlive }) =>
          E.sync(() => {
            const staleMs = 1_000;
            const mtimeMs = 10_000;
            let nowMs = mtimeMs + staleMs + 500;
            if (ageRelation === "young") nowMs = mtimeMs + staleMs - 1;
            else if (ageRelation === "boundary") nowMs = mtimeMs + staleMs;
            const record = hasRecord
              ? {
                  pid: 99_999,
                  token: "0123456789abcdef",
                  startedMs: mtimeMs,
                }
              : undefined;
            const state = classifyLakeLockState({
              record,
              nowMs,
              mtimeMs,
              staleMs,
              isPidAlive: () => pidAlive,
            });
            let expected: "busy" | "stale-dead-pid" | "stale-expired";
            if (hasRecord) expected = pidAlive ? "busy" : "stale-dead-pid";
            else expected = ageRelation === "young" ? "busy" : "stale-expired";
            expect(state).toBe(expected);
          }),
      });
      expect(verdict._tag).toBe("Passed");
    })
);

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
          { workspaceDir: ws, staleMs: 0, expected: "invalid-options" },
          { workspaceDir: ws, reclaimStaleMs: 0, expected: "invalid-options" },
        ] as const;
        for (const tc of badOpts) {
          const res = yield* withLakeWorkspaceLock({
            ...tc,
            effect: E.succeed("ok"),
          }).pipe(E.result);
          expect(R.isFailure(res)).toBe(true);
          if (R.isFailure(res)) expect(res.failure.code).toBe(tc.expected);
        }

        const fileAsWs = join(tmp, "not-dir");
        writeFileSync(fileAsWs, "x");
        const notDirRes = resolveLakeLockPaths(fileAsWs);
        expect(R.isFailure(notDirRes)).toBe(true);
        if (R.isFailure(notDirRes))
          expect(notDirRes.failure.code).toBe("missing-workspace");

        const symWs = join(tmp, "sym-ws");
        symlinkSync(ws, symWs);
        const symWsRes = resolveLakeLockPaths(symWs);
        expect(R.isFailure(symWsRes)).toBe(true);
        if (R.isFailure(symWsRes))
          expect(symWsRes.failure.code).toBe("symlink-rejected");

        const targetDir = join(tmp, "target");
        mkdirSync(targetDir);
        const wsLakeSym = join(tmp, "ws-lake-sym");
        mkdirSync(wsLakeSym);
        symlinkSync(targetDir, join(wsLakeSym, ".lake"));
        const symLakeRes = resolveLakeLockPaths(wsLakeSym);
        expect(R.isFailure(symLakeRes)).toBe(true);
        if (R.isFailure(symLakeRes))
          expect(symLakeRes.failure.code).toBe("symlink-rejected");

        const wsLakeFile = join(tmp, "ws-lake-file");
        mkdirSync(wsLakeFile);
        writeFileSync(join(wsLakeFile, ".lake"), "not-a-dir");
        const fileLakeRes = resolveLakeLockPaths(wsLakeFile);
        expect(R.isFailure(fileLakeRes)).toBe(true);
        if (R.isFailure(fileLakeRes))
          expect(fileLakeRes.failure.code).toBe("invalid-lock-file");

        const wsLockSym = join(tmp, "ws-lock-sym");
        mkdirSync(join(wsLockSym, ".lake"), { recursive: true });
        const decoy = join(targetDir, "decoy.lock");
        writeFileSync(
          decoy,
          formatLakeLockRecord({
            pid: 999_999,
            token: "0123456789abcdef",
            startedMs: 1,
          })
        );
        symlinkSync(decoy, join(wsLockSym, ".lake", LAKE_WORKSPACE_LOCK_FILE));
        const lockSymRes = yield* withLakeWorkspaceLock({
          workspaceDir: wsLockSym,
          timeoutMs: 200,
          pollMs: 10,
          effect: E.succeed("ok"),
        }).pipe(E.result);
        expect(R.isFailure(lockSymRes)).toBe(true);
        if (R.isFailure(lockSymRes))
          expect(lockSymRes.failure.code).toBe("symlink-rejected");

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
        expect(R.isFailure(lockDirRes)).toBe(true);
        if (R.isFailure(lockDirRes))
          expect(lockDirRes.failure.code).toBe("invalid-lock-file");

        const wsReclaimSym = join(tmp, "ws-reclaim-sym");
        mkdirSync(join(wsReclaimSym, ".lake"), { recursive: true });
        writeFileSync(
          join(wsReclaimSym, ".lake", LAKE_WORKSPACE_LOCK_FILE),
          formatLakeLockRecord({
            pid: 999_999,
            token: "deadbeef01234567",
            startedMs: 1,
          })
        );
        symlinkSync(
          decoy,
          join(wsReclaimSym, ".lake", LAKE_WORKSPACE_RECLAIM_FILE)
        );
        const reclaimSymRes = yield* withLakeWorkspaceLock({
          workspaceDir: wsReclaimSym,
          timeoutMs: 200,
          pollMs: 10,
          isPidAlive: () => false,
          effect: E.succeed("ok"),
        }).pipe(E.result);
        expect(R.isFailure(reclaimSymRes)).toBe(true);
        if (R.isFailure(reclaimSymRes))
          expect(reclaimSymRes.failure.code).toBe("symlink-rejected");
      } finally {
        rmSync(tmp, { recursive: true, force: true });
      }
    })
);

it.effect(
  "serializes concurrent contenders, times out fail-closed on live holders, reclaims stale locks, and releases on failure or interruption",
  () =>
    E.gen(function* () {
      const tmp = makeTmp("ps-lake-lock-conc-");
      try {
        const ws = join(tmp, "ws");
        mkdirSync(ws);

        let active = 0;
        let maxActive = 0;
        const ran: Array<number> = [];
        yield* E.forEach(
          [1, 2, 3, 4],
          (id) =>
            withLakeWorkspaceLock({
              workspaceDir: ws,
              timeoutMs: 5_000,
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
        );
        expect(maxActive).toBe(1);
        expect(ran.length).toBe(4);
        const lockPath = join(ws, ".lake", LAKE_WORKSPACE_LOCK_FILE);
        expect(existsSync(lockPath)).toBe(false);

        const heldResult = yield* withLakeWorkspaceLock({
          workspaceDir: ws,
          timeoutMs: 1_000,
          pollMs: 10,
          effect: withLakeWorkspaceLock({
            workspaceDir: ws,
            timeoutMs: 60,
            pollMs: 10,
            effect: E.succeed("should-not-run"),
          }).pipe(E.result),
        });
        expect(R.isFailure(heldResult)).toBe(true);
        if (R.isFailure(heldResult))
          expect(heldResult.failure.code).toBe("lock-timeout");
        expect(existsSync(lockPath)).toBe(false);

        const failedEffect = yield* withLakeWorkspaceLock({
          workspaceDir: ws,
          timeoutMs: 1_000,
          pollMs: 10,
          effect: E.fail("boom"),
        }).pipe(E.result);
        expect(R.isFailure(failedEffect)).toBe(true);
        expect(existsSync(lockPath)).toBe(false);

        const fiber = yield* E.forkChild(
          withLakeWorkspaceLock({
            workspaceDir: ws,
            timeoutMs: 1_000,
            pollMs: 10,
            effect: E.never,
          })
        );
        yield* E.promise(async () => {
          for (let i = 0; i < 40 && !existsSync(lockPath); i += 1)
            await new Promise((resolve) => setTimeout(resolve, 10));
        });
        expect(existsSync(lockPath)).toBe(true);
        yield* Fiber.interrupt(fiber);
        expect(existsSync(lockPath)).toBe(false);

        writeFileSync(
          lockPath,
          formatLakeLockRecord({
            pid: 999_999,
            token: "0123456789abcdef",
            startedMs: 1,
          })
        );
        const reclaimedDead = yield* withLakeWorkspaceLock({
          workspaceDir: ws,
          timeoutMs: 1_000,
          pollMs: 10,
          isPidAlive: (pid) => pid === process.pid,
          effect: E.sync(() => readFileSync(lockPath, "utf8")),
        });
        expect(
          Str.includes(`pid=${String(process.pid)}\n`)(reclaimedDead)
        ).toBe(true);
        expect(existsSync(lockPath)).toBe(false);

        writeFileSync(lockPath, "corrupt-uninitialized");
        const oldTime = new Date(Date.now() - 60_000);
        utimesSync(lockPath, oldTime, oldTime);
        const reclaimedExpired = yield* withLakeWorkspaceLock({
          workspaceDir: ws,
          timeoutMs: 1_000,
          pollMs: 10,
          staleMs: 5_000,
          effect: E.succeed("expired-reclaimed"),
        });
        expect(reclaimedExpired).toBe("expired-reclaimed");
        expect(existsSync(lockPath)).toBe(false);

        const replacedToken = "fedcba9876543210";
        const preserveReplaced = yield* withLakeWorkspaceLock({
          workspaceDir: ws,
          timeoutMs: 1_000,
          pollMs: 10,
          effect: E.sync(() => {
            writeFileSync(
              lockPath,
              formatLakeLockRecord({
                pid: process.pid,
                token: replacedToken,
                startedMs: Date.now(),
              })
            );
            return "done";
          }),
        });
        expect(preserveReplaced).toBe("done");
        expect(existsSync(lockPath)).toBe(true);
        expect(
          Str.includes(replacedToken)(readFileSync(lockPath, "utf8"))
        ).toBe(true);
        rmSync(lockPath);

        const promised = yield* E.promise(() =>
          withLakeWorkspaceLockPromise({
            workspaceDir: ws,
            timeoutMs: 1_000,
            pollMs: 10,
            run: () => {
              expect(existsSync(lockPath)).toBe(true);
              return Promise.resolve(42);
            },
          })
        );
        expect(promised).toBe(42);
        expect(existsSync(lockPath)).toBe(false);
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

        const lockPath = join(rootDir, ".lake", LAKE_WORKSPACE_LOCK_FILE);
        const sleeper = spawn("sleep", ["5"], { stdio: "ignore" });
        try {
          const holderPid = sleeper.pid ?? process.pid;
          writeFileSync(
            lockPath,
            formatLakeLockRecord({
              pid: holderPid,
              token: "1122334455667788",
              startedMs: Date.now(),
            })
          );
          const timedOut = yield* auditLeanProofRoot({
            rootDir,
            imports: ["Demo"],
            theorems: ["ok"],
            lakeBin: fakeLake,
            timeoutMs: 80,
          });
          expect(timedOut.ok).toBe(false);
          expect(timedOut.errorCode).toBe("timeout");
        } finally {
          sleeper.kill("SIGKILL");
          rmSync(lockPath, { force: true });
        }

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
