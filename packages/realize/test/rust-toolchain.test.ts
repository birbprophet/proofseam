import {
  chmodSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  watch,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { describe, expect, it } from "@effect/vitest";
import {
  findAeneasTools,
  parsePinnedLeanKernelVersion,
  runProcAsync,
} from "@proofseam/realize/rust-toolchain";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Fiber from "effect/Fiber";
import * as Str from "effect/String";

const isPidAlive = (pid: number): boolean => {
  try {
    process.kill(pid, 0);
    return true;
  } catch {
    return false;
  }
};

const forceKillPid = (pid: number): boolean => {
  if (pid <= 0 || !isPidAlive(pid)) return false;
  try {
    process.kill(pid, "SIGKILL");
    return true;
  } catch {
    return false;
  }
};

const spawnGrandchildScript = (pidFile: string): string =>
  `const fs=require("node:fs");const {spawn}=require("node:child_process");const gc=spawn(process.execPath,["-e","process.on('SIGTERM',()=>{});setInterval(()=>{},60000)"],{stdio:"ignore"});const tmp=${JSON.stringify(`${pidFile}.tmp`)};fs.writeFileSync(tmp,String(gc.pid));fs.renameSync(tmp,${JSON.stringify(pidFile)});setInterval(()=>{},60000);`;

const readPidIfReady = (pidFile: string): number | undefined => {
  if (!existsSync(pidFile)) return undefined;
  const parsed = Number.parseInt(Str.trim(readFileSync(pidFile, "utf8")), 10);
  return Number.isInteger(parsed) && parsed > 0 ? parsed : undefined;
};

const watchForPidFile = (dir: string, pidFile: string): Effect.Effect<number> =>
  Effect.callback<number>((resume) => {
    const immediate = readPidIfReady(pidFile);
    if (immediate !== undefined) {
      resume(Effect.succeed(immediate));
      return;
    }
    let done = false;
    const watcher = watch(dir, () => {
      if (done) return;
      const pid = readPidIfReady(pidFile);
      if (pid === undefined) return;
      done = true;
      watcher.close();
      resume(Effect.succeed(pid));
    });
    const afterWatch = readPidIfReady(pidFile);
    if (afterWatch !== undefined) {
      done = true;
      watcher.close();
      resume(Effect.succeed(afterWatch));
      return;
    }
    return Effect.sync(() => {
      done = true;
      watcher.close();
    });
  });

describe("runProcAsync stdin handling", () => {
  it.effect(
    "resolves with exit code when child exits before stdin drains",
    () =>
      Effect.gen(function* () {
        const r = yield* runProcAsync({
          cmd: process.execPath,
          args: ["-e", "process.exit(2)"],
          cwd: import.meta.dirname,
          input: Str.repeat(4 * 1024 * 1024)("x"),
        });
        expect(r.code).toBe(2);
      })
  );

  it.effect("round-trips stdin to stdout on the happy path", () =>
    Effect.gen(function* () {
      const r = yield* runProcAsync({
        cmd: process.execPath,
        args: [
          "-e",
          "let d='';process.stdin.on('data',c=>d+=c);process.stdin.on('end',()=>process.stdout.write(d))",
        ],
        cwd: import.meta.dirname,
        input: "hello\n",
      });
      expect(r.code).toBe(0);
      expect(r.stdout).toBe("hello\n");
    })
  );

  it.live.skipIf(process.platform === "win32")(
    "terminates grandchild subprocess on fiber interruption",
    () =>
      Effect.gen(function* () {
        const tmp = mkdtempSync(join(tmpdir(), "proofseam-pgkill-int-"));
        const pidFile = join(tmp, "gc.pid");
        let gcPid = 0;
        try {
          const pidFiber = yield* Effect.forkChild(
            watchForPidFile(tmp, pidFile)
          );
          const fiber = yield* Effect.forkChild(
            runProcAsync({
              cmd: process.execPath,
              args: ["-e", spawnGrandchildScript(pidFile)],
              cwd: tmp,
            })
          );
          gcPid = yield* Fiber.join(pidFiber);
          expect(gcPid).toBeGreaterThan(0);
          expect(isPidAlive(gcPid)).toBe(true);
          yield* Fiber.interrupt(fiber);
          expect(isPidAlive(gcPid)).toBe(false);
        } finally {
          forceKillPid(gcPid);
          rmSync(tmp, { recursive: true, force: true });
        }
      })
  );

  it.live.skipIf(process.platform === "win32")(
    "terminates grandchild subprocess on timeout",
    () =>
      Effect.gen(function* () {
        const tmp = mkdtempSync(join(tmpdir(), "proofseam-pgkill-to-"));
        const pidFile = join(tmp, "gc.pid");
        let gcPid = 0;
        try {
          const exit = yield* Effect.exit(
            runProcAsync({
              cmd: process.execPath,
              args: ["-e", spawnGrandchildScript(pidFile)],
              cwd: tmp,
              timeoutMs: 1_200,
            })
          );
          expect(Exit.isFailure(exit)).toBe(true);
          expect(existsSync(pidFile)).toBe(true);
          gcPid = Number.parseInt(Str.trim(readFileSync(pidFile, "utf8")), 10);
          expect(gcPid).toBeGreaterThan(0);
          expect(isPidAlive(gcPid)).toBe(false);
        } finally {
          forceKillPid(gcPid);
          rmSync(tmp, { recursive: true, force: true });
        }
      })
  );
});

describe("findAeneasTools Lake layouts", () => {
  it("discovers dependency olean paths in sibling and nested Lake package layouts", () => {
    const tmp = mkdtempSync(join(tmpdir(), "proofseam-aeneas-paths-"));
    try {
      const pkgRoot = join(tmp, "lake-packages", "default");
      const aeneasLean = join(pkgRoot, "aeneas", "backends", "lean");
      const aLib = join(aeneasLean, ".lake", "build", "lib", "lean");
      const directLib = join(
        pkgRoot,
        "mathlib",
        ".lake",
        "build",
        "lib",
        "lean"
      );
      const nestedLib = join(
        aeneasLean,
        ".lake",
        "packages",
        "batteries",
        ".lake",
        "build",
        "lib",
        "lean"
      );
      mkdirSync(aLib, { recursive: true });
      mkdirSync(directLib, { recursive: true });
      mkdirSync(nestedLib, { recursive: true });
      writeFileSync(join(aLib, "Aeneas.olean"), "", "utf8");
      const macho = Buffer.from([0xcf, 0xfa, 0xed, 0xfe]);
      const charon = join(tmp, "charon");
      const aeneas = join(tmp, "aeneas");
      writeFileSync(charon, macho);
      writeFileSync(aeneas, macho);
      chmodSync(charon, 0o755);
      chmodSync(aeneas, 0o755);
      const found = findAeneasTools({
        workspaceRoot: tmp,
        charonBinary: charon,
        aeneasBinary: aeneas,
        aeneasLakePackagesDir: pkgRoot,
      });
      expect(found?.charon).toBe(charon);
      expect(found?.aeneas).toBe(aeneas);
      expect(found?.leanPaths).toContain(aLib);
      expect(found?.leanPaths).toContain(directLib);
      expect(found?.leanPaths).toContain(nestedLib);
    } finally {
      rmSync(tmp, { recursive: true, force: true });
    }
  });

  it("honors PROOFSEAM_AENEAS_CACHE when discovering Charon, Aeneas, and Lake packages", () => {
    const tmp = mkdtempSync(join(tmpdir(), "proofseam-aeneas-env-"));
    const prev = process.env["PROOFSEAM_AENEAS_CACHE"];
    try {
      const binDir = join(tmp, "v99", "bin");
      const aLib = join(
        tmp,
        "v99",
        "lake-packages",
        "default",
        "aeneas",
        "backends",
        "lean",
        ".lake",
        "build",
        "lib",
        "lean"
      );
      mkdirSync(binDir, { recursive: true });
      mkdirSync(aLib, { recursive: true });
      writeFileSync(join(aLib, "Aeneas.olean"), "", "utf8");
      const macho = Buffer.from([0xcf, 0xfa, 0xed, 0xfe]);
      const charon = join(binDir, "charon");
      const aeneas = join(binDir, "aeneas");
      writeFileSync(charon, macho);
      writeFileSync(aeneas, macho);
      chmodSync(charon, 0o755);
      chmodSync(aeneas, 0o755);
      process.env["PROOFSEAM_AENEAS_CACHE"] = tmp;
      const found = findAeneasTools({ workspaceRoot: tmp });
      expect(found?.charon).toBe(charon);
      expect(found?.aeneas).toBe(aeneas);
      expect(found?.leanPaths).toContain(aLib);
    } finally {
      if (prev === undefined) delete process.env["PROOFSEAM_AENEAS_CACHE"];
      else process.env["PROOFSEAM_AENEAS_CACHE"] = prev;
      rmSync(tmp, { recursive: true, force: true });
    }
  });
});

describe("parsePinnedLeanKernelVersion provenance gate", () => {
  it("accepts exact pinned Lean 4.36.0 version banner and truncates commit to 12 hex chars", () => {
    expect(
      parsePinnedLeanKernelVersion(
        "Lean (version 4.36.0, arm64-apple-darwin, commit 0123456789abcdef0123, Release)\n"
      )
    ).toBe("leanchecker:4.36.0+0123456789ab");
    expect(
      parsePinnedLeanKernelVersion(
        "Lean (version 4.36.0, commit deadbeef1234)\n"
      )
    ).toBe("leanchecker:4.36.0+deadbeef1234");
  });

  it("rejects prerelease, build-metadata, and mismatched Lean version banners", () => {
    const rejected = [
      "Lean (version 4.36.0-rc1, arm64-apple-darwin, commit 0123456789abcdef, Release)",
      "Lean (version 4.36.0+foo, arm64-apple-darwin, commit 0123456789abcdef, Release)",
      "Lean (version 4.36.0-rc1+foo, commit 0123456789abcdef)",
      "Lean (version 4.36.1, commit 0123456789abcdef)",
      "Lean (version 4.35.0, commit 0123456789abcdef)",
      "Lean (version 04.36.0, commit 0123456789abcdef)",
      "Lean (version 4.36.0, commit 123456)",
    ];
    for (const banner of rejected) {
      expect(parsePinnedLeanKernelVersion(banner), banner).toBeUndefined();
    }
  });
});
