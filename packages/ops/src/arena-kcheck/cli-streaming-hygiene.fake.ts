import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { checkStreamingAndSignals } from "./cli-streaming-signals.fake.ts";
import { arenaSupportOps } from "./support.fake.ts";

const { makeStub } = arenaSupportOps;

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
  const emptyLeftovers = Arr.filter(
    fs.readdirSync(isolatedTmp),
    (entry) => Str.startsWith("arena-limits-")(entry)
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
  const archiveLeftovers = Arr.filter(
    fs.readdirSync(isolatedTmp),
    (entry) => Str.startsWith("arena-limits-")(entry)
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
