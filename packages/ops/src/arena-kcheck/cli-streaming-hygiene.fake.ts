import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { checkStreamingAndSignals } from "./cli-streaming-signals.fake.ts";
import {
  arenaSupportOps,
  isPidAlive,
  type PidProbeOps,
} from "./support.fake.ts";

const { isPidAliveWith, makeStub } = arenaSupportOps;

const readUtf8 = (filePath: string): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(fs.readFileSync(filePath));

const checkLimitsCliHygiene = ({
  dir,
  f1,
  script,
  streamBin,
}: {
  readonly dir: string;
  readonly f1: string;
  readonly script: string;
  readonly streamBin: string;
}): void => {
  for (const forbidden of ["--jobs=8", "-j"] as const) {
    const rejectedRes = spawnSync(
      "bun",
      [
        "run",
        script,
        "limits",
        "--ref",
        streamBin,
        "--bin",
        streamBin,
        "--files",
        f1,
        "--flags",
        "steps",
        "--max-cap",
        "1",
        "--extra-arg",
        forbidden,
      ],
      { encoding: "utf8" }
    );
    assert.strictEqual(
      rejectedRes.status,
      2,
      rejectedRes.stdout + rejectedRes.stderr
    );
  }

  const argvLog = path.join(dir, "argv.log");
  const argvBin = makeStub(
    dir,
    "argv.sh",
    Arr.join(
      [`printf "%s\\n" "$@" >> "${argvLog}"`, 'echo "ok"', "exit 0"],
      "\n"
    )
  );
  const argvRes = spawnSync(
    "bun",
    [
      "run",
      script,
      "limits",
      "--ref",
      argvBin,
      "--bin",
      argvBin,
      "--files",
      f1,
      "--flags",
      "steps",
      "--max-cap",
      "1",
      "--jobs",
      "2",
      "--extra-arg",
      "--strict-axioms",
    ],
    { encoding: "utf8" }
  );
  assert.strictEqual(argvRes.status, 0, argvRes.stdout + argvRes.stderr);
  const argvLines = Arr.filter(
    Str.split("\n")(readUtf8(argvLog)),
    (line) => line !== ""
  );
  const strictIdx = argvLines.indexOf("--strict-axioms");
  const jobsIdx = argvLines.indexOf("--jobs");
  assert.isTrue(strictIdx !== -1);
  assert.isTrue(jobsIdx > strictIdx);
  assert.strictEqual(argvLines[jobsIdx + 1], "1");

  const isolatedTmp = path.join(dir, "isolated-tmp");
  fs.mkdirSync(isolatedTmp, { recursive: true });
  const failBin = makeStub(dir, "fail.sh", "exit 1");
  const failRes = spawnSync(
    "bun",
    [
      "run",
      script,
      "limits",
      "--ref",
      failBin,
      "--bin",
      failBin,
      "--files",
      f1,
      "--flags",
      "steps",
      "--max-cap",
      "1",
    ],
    {
      encoding: "utf8",
      env: {
        ...process.env,
        TMPDIR: isolatedTmp,
        TMP: isolatedTmp,
        TEMP: isolatedTmp,
      },
    }
  );
  assert.strictEqual(failRes.status, 1, failRes.stdout + failRes.stderr);
  const leftovers = Arr.filter(fs.readdirSync(isolatedTmp), (entry) =>
    Str.startsWith("arena-limits-")(entry)
  );
  assert.deepStrictEqual(leftovers, []);

  const emptyCorpusDir = path.join(dir, "empty-corpus");
  fs.mkdirSync(emptyCorpusDir, { recursive: true });
  const emptyCorpusRes = spawnSync(
    "bun",
    [
      "run",
      script,
      "limits",
      "--ref",
      streamBin,
      "--bin",
      streamBin,
      "--corpus-dir",
      emptyCorpusDir,
      "--flags",
      "steps",
      "--max-cap",
      "1",
    ],
    {
      encoding: "utf8",
      env: {
        ...process.env,
        TMPDIR: isolatedTmp,
        TMP: isolatedTmp,
        TEMP: isolatedTmp,
      },
    }
  );
  assert.strictEqual(
    emptyCorpusRes.status,
    1,
    emptyCorpusRes.stdout + emptyCorpusRes.stderr
  );
  assert.isTrue(
    Str.includes("no .ndjson files found")(emptyCorpusRes.stderr),
    emptyCorpusRes.stderr
  );
  const emptyLeftovers = Arr.filter(fs.readdirSync(isolatedTmp), (entry) =>
    Str.startsWith("arena-limits-")(entry)
  );
  assert.deepStrictEqual(emptyLeftovers, []);

  const badArchive = path.join(dir, "corrupt-round.tar.gz");
  fs.writeFileSync(badArchive, "not a gzip archive\n");
  const emptyCacheDir = path.join(dir, "empty-cache");
  fs.mkdirSync(emptyCacheDir, { recursive: true });
  const badArchiveRes = spawnSync(
    "bun",
    [
      "run",
      script,
      "limits",
      "--ref",
      streamBin,
      "--bin",
      streamBin,
      "--cache-dir",
      emptyCacheDir,
      "--corpus",
      "round-2026-12",
      "--round-archive",
      badArchive,
      "--flags",
      "steps",
      "--max-cap",
      "1",
    ],
    {
      encoding: "utf8",
      env: {
        ...process.env,
        TMPDIR: isolatedTmp,
        TMP: isolatedTmp,
        TEMP: isolatedTmp,
      },
    }
  );
  assert.strictEqual(
    badArchiveRes.status,
    1,
    badArchiveRes.stdout + badArchiveRes.stderr
  );
  assert.isTrue(
    Str.includes("failed to extract archive")(badArchiveRes.stderr),
    badArchiveRes.stderr
  );
  const archiveLeftovers = Arr.filter(fs.readdirSync(isolatedTmp), (entry) =>
    Str.startsWith("arena-limits-")(entry)
  );
  assert.deepStrictEqual(archiveLeftovers, []);
};

export const testLimitsCliStreaming = (script: string) =>
  Effect.acquireUseRelease(
    Effect.sync(() =>
      fs.realpathSync(
        fs.mkdtempSync(path.join(os.tmpdir(), "arena-limits-stream-mbt-"))
      )
    ),
    (dir) =>
      Effect.promise(async () => {
        const { f1, streamBin } = await checkStreamingAndSignals({
          dir,
          script,
        });
        checkLimitsCliHygiene({ dir, f1, script, streamBin });
      }),
    (dir) =>
      Effect.sync(() => {
        fs.rmSync(dir, { recursive: true, force: true });
      })
  );

const errnoError = (code: string): Error & { readonly code: string } =>
  Object.assign(new Error(code), { code });

const PID_PLATFORMS = ["linux", "darwin", "freebsd", "win32"] as const;
const PID_LIVENESS = ["alive", "esrch", "racedExit", "eperm"] as const;
const PID_PROBES = [
  "running",
  "zombie",
  "dead",
  "empty",
  "nonzero1",
  "nonzero2",
  "signalNull",
  "spawnError",
  "thrown",
] as const;

type PidLiveness = (typeof PID_LIVENESS)[number];
type PidProbe = (typeof PID_PROBES)[number];

const buildPidProbeOps = (
  platform: (typeof PID_PLATFORMS)[number],
  liveness: PidLiveness,
  probe: PidProbe
): PidProbeOps => {
  let signalCalls = 0;
  return {
    platform,
    signalZero: () => {
      signalCalls += 1;
      if (liveness === "esrch") throw errnoError("ESRCH");
      if (liveness === "eperm") throw errnoError("EPERM");
      if (liveness === "racedExit" && signalCalls > 1)
        throw errnoError("ESRCH");
    },
    readProcStat: () => {
      if (probe === "running") return "42 (sh) S 1 1 1";
      if (probe === "zombie") return "42 (sh) Z 1 1 1";
      if (probe === "dead") return "42 (sh) X 1 1 1";
      if (probe === "empty") return "";
      if (probe === "nonzero1" || probe === "nonzero2")
        throw errnoError("ENOENT");
      if (probe === "signalNull") throw errnoError("ESRCH");
      throw errnoError("EACCES");
    },
    runPsStat: () => {
      if (probe === "running") return { status: 0, stdout: "S+\n" };
      if (probe === "zombie") return { status: 0, stdout: "Z+\n" };
      if (probe === "dead") return { status: 0, stdout: "X\n" };
      if (probe === "empty") return { status: 0, stdout: "  \n" };
      if (probe === "nonzero1") return { status: 1, stdout: "" };
      if (probe === "nonzero2") return { status: 2, stdout: "" };
      if (probe === "signalNull") return { status: null, stdout: "" };
      if (probe === "spawnError")
        return { status: null, stdout: "", error: errnoError("ENOENT") };
      throw new Error("ps probe threw");
    },
  };
};

export const testPidAliveProbe = () =>
  Effect.gen(function* () {
    const completedEsrch = new Set<string>();
    const completedEperm = new Set<string>();
    const completedWin32 = new Set<string>();
    const completedLinuxFailed = new Set<string>();
    const completedLinuxChecked = new Set<string>();
    const completedUnixAlive = new Set<string>();
    const completedUnixExited = new Set<string>();
    const verdict = yield* exhaustive({
      axes: {
        platform: PID_PLATFORMS,
        liveness: PID_LIVENESS,
        probe: PID_PROBES,
      },
      prop: ({ platform, liveness, probe }) =>
        Effect.sync(() => {
          const key = `${platform}:${liveness}:${probe}`;
          const outcome = Result.try({
            try: () =>
              isPidAliveWith(42, buildPidProbeOps(platform, liveness, probe)),
            catch: (error) => error,
          });
          if (liveness === "esrch") {
            assert.deepStrictEqual(outcome, Result.succeed(false), key);
            completedEsrch.add(key);
            return;
          }
          if (liveness === "eperm") {
            assert.isTrue(Result.isFailure(outcome), key);
            if (Result.isFailure(outcome)) {
              assert.include(String(outcome.failure), "EPERM", key);
              completedEperm.add(key);
            }
            return;
          }
          if (platform === "win32") {
            assert.deepStrictEqual(outcome, Result.succeed(true), key);
            completedWin32.add(key);
            return;
          }
          if (platform === "linux") {
            if (probe === "spawnError" || probe === "thrown") {
              assert.isTrue(Result.isFailure(outcome), key);
              if (Result.isFailure(outcome)) {
                assert.include(String(outcome.failure), "EACCES", key);
                completedLinuxFailed.add(key);
              }
            } else {
              const expected = probe === "running" || probe === "empty";
              assert.deepStrictEqual(outcome, Result.succeed(expected), key);
              completedLinuxChecked.add(key);
            }
            return;
          }
          const certifiedExit =
            probe === "zombie" ||
            probe === "dead" ||
            (liveness === "racedExit" &&
              (probe === "empty" ||
                probe === "nonzero1" ||
                probe === "nonzero2" ||
                probe === "signalNull"));
          assert.deepStrictEqual(outcome, Result.succeed(!certifiedExit), key);
          if (certifiedExit) completedUnixExited.add(key);
          else completedUnixAlive.add(key);
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    const expectedEsrch: Array<string> = [];
    const expectedEperm: Array<string> = [];
    const expectedWin32: Array<string> = [];
    const expectedLinuxFailed: Array<string> = [];
    const expectedLinuxChecked: Array<string> = [];
    const expectedUnixAlive: Array<string> = [];
    const expectedUnixExited: Array<string> = [];
    for (const platform of PID_PLATFORMS) {
      for (const liveness of PID_LIVENESS) {
        for (const probe of PID_PROBES) {
          const key = `${platform}:${liveness}:${probe}`;
          if (liveness === "esrch") expectedEsrch.push(key);
          else if (liveness === "eperm") expectedEperm.push(key);
          else if (platform === "win32") expectedWin32.push(key);
          else if (platform === "linux") {
            if (probe === "spawnError" || probe === "thrown")
              expectedLinuxFailed.push(key);
            else expectedLinuxChecked.push(key);
          } else {
            const certifiedExit =
              probe === "zombie" ||
              probe === "dead" ||
              (liveness === "racedExit" &&
                (probe === "empty" ||
                  probe === "nonzero1" ||
                  probe === "nonzero2" ||
                  probe === "signalNull"));
            if (certifiedExit) expectedUnixExited.push(key);
            else expectedUnixAlive.push(key);
          }
        }
      }
    }
    assert.sameMembers([...completedEsrch], expectedEsrch);
    assert.sameMembers([...completedEperm], expectedEperm);
    assert.sameMembers([...completedWin32], expectedWin32);
    assert.sameMembers([...completedLinuxFailed], expectedLinuxFailed);
    assert.sameMembers([...completedLinuxChecked], expectedLinuxChecked);
    assert.sameMembers([...completedUnixExited], expectedUnixExited);
    assert.sameMembers([...completedUnixAlive], expectedUnixAlive);
    assert.strictEqual(completedUnixAlive.size + completedUnixExited.size, 36);
    assert.strictEqual(completedUnixExited.size, 16);
    assert.strictEqual(completedUnixAlive.size, 20);
    for (const platform of ["darwin", "freebsd"] as const) {
      const thrownAlive = isPidAliveWith(
        42,
        buildPidProbeOps(platform, "alive", "thrown")
      );
      assert.isTrue(thrownAlive, platform);
      for (const probe of [
        "nonzero1",
        "nonzero2",
        "signalNull",
        "spawnError",
        "empty",
      ] as const) {
        assert.strictEqual(
          isPidAliveWith(42, buildPidProbeOps(platform, "alive", probe)),
          thrownAlive,
          `${platform}:${probe}`
        );
      }
    }
    yield* Effect.acquireUseRelease(
      Effect.sync(() => {
        const dir = fs.realpathSync(
          fs.mkdtempSync(path.join(os.tmpdir(), "arena-pid-probe-"))
        );
        const prevPlatform = process.platform;
        const prevPath = process.env["PATH"];
        return { dir, prevPlatform, prevPath };
      }),
      ({ dir }) =>
        Effect.sync(() => {
          Object.defineProperty(process, "platform", { value: "darwin" });
          process.env["PATH"] = dir;
          makeStub(dir, "ps", "exit 1");
          assert.isTrue(isPidAlive(process.pid));
          makeStub(dir, "ps", 'echo "S+"');
          assert.isTrue(isPidAlive(process.pid));
          makeStub(dir, "ps", 'echo "Z+"');
          assert.isFalse(isPidAlive(process.pid));
        }),
      ({ dir, prevPlatform, prevPath }) =>
        Effect.sync(() => {
          Object.defineProperty(process, "platform", { value: prevPlatform });
          if (prevPath === undefined) delete process.env["PATH"];
          else process.env["PATH"] = prevPath;
          fs.rmSync(dir, { recursive: true, force: true });
        })
    );
  });
