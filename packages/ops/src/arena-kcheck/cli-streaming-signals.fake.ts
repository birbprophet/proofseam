import { spawn, spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Str from "effect/String";

import { DEFAULT_SAMPLE_FILE_TIMEOUT_MS } from "../arena-kcheck.ts";
import { arenaSupportOps, isPidAlive } from "./support.fake.ts";

const { makeStub, waitUntil } = arenaSupportOps;

const readUtf8 = (filePath: string): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(fs.readFileSync(filePath));

export const checkStreamingAndSignals = async ({
  dir,
  script,
}: {
  readonly dir: string;
  readonly script: string;
}): Promise<{ readonly f1: string; readonly streamBin: string }> => {
  const f1 = path.join(dir, "01-fast.ndjson");
  const f2 = path.join(dir, "02-gated.ndjson");
  const marker = path.join(dir, "released.marker");
  fs.writeFileSync(f1, "{}\n");
  fs.writeFileSync(f2, "{}\n");

  const streamBin = makeStub(
    dir,
    "stream.sh",
    Arr.join(
      [
        'for a in "$@"; do f="$a"; done',
        'case "$f" in',
        "  *02-gated.ndjson)",
        "    i=0",
        `    while [ ! -f "${marker}" ] && [ "$i" -lt 200 ]; do`,
        "      sleep 0.05",
        "      i=$((i+1))",
        "    done",
        `    if [ ! -f "${marker}" ]; then echo "marker timeout" >&2; exit 2; fi`,
        "    ;;",
        "esac",
        'echo "ok"',
        "exit 0",
      ],
      "\n"
    )
  );

  const streamChild = spawn(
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
      f2,
      "--flags",
      "steps",
      "--max-cap",
      "8",
      "--jobs",
      "1",
    ],
    { stdio: ["ignore", "pipe", "pipe"] }
  );
  let streamOut = "";
  let sawRowBeforeFooter = false;
  streamChild.stdout.on("data", (chunk: Buffer) => {
    streamOut += chunk.toString("utf8");
    if (
      !sawRowBeforeFooter &&
      Str.includes("01-fast.ndjson\tmax-steps\t1\t1\t0\tSAME")(streamOut) &&
      !Str.includes("checked=")(streamOut)
    ) {
      sawRowBeforeFooter = true;
      fs.writeFileSync(marker, "go\n");
    }
  });
  const streamCode = await new Promise<number | null>((resolveExit) => {
    streamChild.on("close", (code) => {
      resolveExit(code);
    });
  });
  assert.isTrue(sawRowBeforeFooter);
  assert.strictEqual(streamCode, 0);
  assert.isTrue(
    Str.includes("02-gated.ndjson\tmax-steps\t1\t1\t0\tSAME")(streamOut)
  );
  assert.isTrue(Str.includes("file_timeout_ms=none")(streamOut));
  assert.isTrue(Str.includes("checked=2")(streamOut));

  const readyA = path.join(dir, "ready-a");
  const readyB = path.join(dir, "ready-b");
  const parA = path.join(dir, "par-a.ndjson");
  const parB = path.join(dir, "par-b.ndjson");
  fs.writeFileSync(parA, "{}\n");
  fs.writeFileSync(parB, "{}\n");
  const barrierBin = makeStub(
    dir,
    "barrier.sh",
    Arr.join(
      [
        'for a in "$@"; do f="$a"; done',
        'case "$f" in',
        `  *par-a.ndjson) me="${readyA}"; other="${readyB}";;`,
        `  *par-b.ndjson) me="${readyB}"; other="${readyA}";;`,
        `  *) echo "ok"; exit 0;;`,
        "esac",
        'echo ok > "$me"',
        "i=0",
        'while [ ! -f "$other" ] && [ "$i" -lt 100 ]; do',
        "  sleep 0.05",
        "  i=$((i+1))",
        "done",
        'if [ ! -f "$other" ]; then echo "not parallel" >&2; exit 2; fi',
        'echo "ok"',
        "exit 0",
      ],
      "\n"
    )
  );
  const parRes = spawnSync(
    "bun",
    [
      "run",
      script,
      "limits",
      "--ref",
      barrierBin,
      "--bin",
      barrierBin,
      "--files",
      parA,
      parB,
      "--flags",
      "steps",
      "--max-cap",
      "8",
      "--jobs",
      "2",
    ],
    { encoding: "utf8" }
  );
  assert.strictEqual(parRes.status, 0, parRes.stdout + parRes.stderr);
  assert.isTrue(Str.includes("jobs=2")(parRes.stdout));
  assert.isTrue(Str.includes("checked=2")(parRes.stdout));

  const makeHangBin = (name: string, pidFile: string): string =>
    makeStub(
      dir,
      name,
      Arr.join(
        [
          'for a in "$@"; do f="$a"; done',
          'case "$f" in',
          "  *hang.ndjson)",
          "    sleep 60 &",
          "    child=$!",
          `    printf "%s %s\\n" "$$" "$child" > "${pidFile}"`,
          '    wait "$child"',
          "    exit 1",
          "    ;;",
          "esac",
          'echo "ok"',
          "exit 0",
        ],
        "\n"
      )
    );

  const hangFile = path.join(dir, "02-hang.ndjson");
  fs.writeFileSync(hangFile, "{}\n");

  const budgetPidFile = path.join(dir, "budget.pids");
  const budgetBin = makeHangBin("budget.sh", budgetPidFile);
  const budgetRes = spawnSync(
    "bun",
    [
      "run",
      script,
      "limits",
      "--ref",
      budgetBin,
      "--bin",
      budgetBin,
      "--files",
      f1,
      hangFile,
      "--flags",
      "steps,depth",
      "--max-cap",
      "1",
      "--timeout-ms",
      "10000",
      "--file-timeout-ms",
      "500",
      "--no-fail-on-regression",
    ],
    { encoding: "utf8" }
  );
  assert.strictEqual(budgetRes.status, 1, budgetRes.stdout + budgetRes.stderr);
  assert.isTrue(
    Str.includes("01-fast.ndjson\tmax-steps\t1\t1\t0\tSAME")(budgetRes.stdout),
    budgetRes.stdout
  );
  assert.isTrue(
    Str.includes("02-hang.ndjson\tmax-steps\t-\t-\t-\tBUDGET")(
      budgetRes.stdout
    ),
    budgetRes.stdout
  );
  assert.isTrue(Str.includes("budgeted=1")(budgetRes.stdout), budgetRes.stdout);
  assert.isTrue(
    Str.includes("file_timeout_ms=500")(budgetRes.stdout),
    budgetRes.stdout
  );
  const budgetPids = Arr.map(
    Arr.filter(
      Str.split(/\s+/u)(Str.trim(readUtf8(budgetPidFile))),
      (s) => s !== ""
    ),
    (s) => Number(s)
  );
  assert.isTrue(budgetPids.length === 2);
  const budgetDead = await waitUntil(
    () => Arr.every(budgetPids, (pid) => !isPidAlive(pid)),
    2000
  );
  assert.isTrue(budgetDead);

  const timeoutPidFile = path.join(dir, "timeout.pids");
  const timeoutBin = makeHangBin("timeout.sh", timeoutPidFile);
  const timeoutRes = spawnSync(
    "bun",
    [
      "run",
      script,
      "limits",
      "--ref",
      timeoutBin,
      "--bin",
      timeoutBin,
      "--files",
      f1,
      hangFile,
      "--flags",
      "steps,depth",
      "--max-cap",
      "1",
      "--timeout-ms",
      "400",
      "--no-fail-on-regression",
    ],
    { encoding: "utf8" }
  );
  assert.strictEqual(
    timeoutRes.status,
    1,
    timeoutRes.stdout + timeoutRes.stderr
  );
  assert.isTrue(
    Str.includes("01-fast.ndjson\tmax-steps\t1\t1\t0\tSAME")(timeoutRes.stdout),
    timeoutRes.stdout
  );
  assert.isTrue(
    Str.includes("02-hang.ndjson\tmax-steps\t-\t-\t-\tTIMEOUT")(
      timeoutRes.stdout
    ),
    timeoutRes.stdout
  );
  assert.isTrue(
    Str.includes("timed_out=1")(timeoutRes.stdout),
    timeoutRes.stdout
  );
  const timeoutPids = Arr.map(
    Arr.filter(
      Str.split(/\s+/u)(Str.trim(readUtf8(timeoutPidFile))),
      (s) => s !== ""
    ),
    (s) => Number(s)
  );
  assert.isTrue(timeoutPids.length === 2);
  const timeoutDead = await waitUntil(
    () => Arr.every(timeoutPids, (pid) => !isPidAlive(pid)),
    2000
  );
  assert.isTrue(timeoutDead);

  const corpusDir = path.join(dir, "corpus");
  fs.mkdirSync(path.join(corpusDir, "good"), { recursive: true });
  fs.writeFileSync(path.join(corpusDir, "good", "x.ndjson"), "{}\n");
  const sampleRes = spawnSync(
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
      corpusDir,
      "--sample",
      "1",
      "--flags",
      "steps",
      "--max-cap",
      "8",
    ],
    { encoding: "utf8" }
  );
  assert.strictEqual(sampleRes.status, 0, sampleRes.stderr);
  assert.isTrue(
    Str.includes(`file_timeout_ms=${String(DEFAULT_SAMPLE_FILE_TIMEOUT_MS)}`)(
      sampleRes.stdout
    )
  );
  assert.isTrue(Str.includes("file_timeout_ms=300000")(sampleRes.stdout));

  const sampleRaisedRes = spawnSync(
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
      corpusDir,
      "--sample",
      "1",
      "--flags",
      "steps",
      "--max-cap",
      "8",
      "--timeout-ms",
      "450000",
    ],
    { encoding: "utf8" }
  );
  assert.strictEqual(sampleRaisedRes.status, 0, sampleRaisedRes.stderr);
  assert.isTrue(Str.includes("file_timeout_ms=450000")(sampleRaisedRes.stdout));

  const sampleOverrideRes = spawnSync(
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
      corpusDir,
      "--sample",
      "1",
      "--flags",
      "steps",
      "--max-cap",
      "8",
      "--timeout-ms",
      "450000",
      "--file-timeout-ms",
      "1500",
    ],
    { encoding: "utf8" }
  );
  assert.strictEqual(sampleOverrideRes.status, 0, sampleOverrideRes.stderr);
  assert.isTrue(Str.includes("file_timeout_ms=1500")(sampleOverrideRes.stdout));

  for (const sig of ["SIGTERM", "SIGINT"] as const) {
    const sigPidFile = path.join(dir, `sig-${sig}.pids`);
    const sigBin = makeHangBin(`sig-${sig}.sh`, sigPidFile);
    const proc = spawn(
      "bun",
      [
        "run",
        script,
        "limits",
        "--ref",
        sigBin,
        "--bin",
        sigBin,
        "--files",
        f1,
        hangFile,
        "--flags",
        "steps",
        "--max-cap",
        "8",
        "--timeout-ms",
        "30000",
      ],
      { stdio: ["ignore", "pipe", "pipe"] }
    );
    let sigOut = "";
    proc.stdout.on("data", (chunk: Buffer) => {
      sigOut += chunk.toString("utf8");
    });
    const ready = await waitUntil(
      () =>
        Str.includes("01-fast.ndjson\tmax-steps\t1\t1\t0\tSAME")(sigOut) &&
        fs.existsSync(sigPidFile) &&
        Arr.filter(
          Str.split(/\s+/u)(Str.trim(readUtf8(sigPidFile))),
          (s) => s !== ""
        ).length === 2,
      5000
    );
    assert.isTrue(ready, `hang stub did not start for ${sig}`);
    const spawnedPids = Arr.map(
      Arr.filter(
        Str.split(/\s+/u)(Str.trim(readUtf8(sigPidFile))),
        (s) => s !== ""
      ),
      (s) => Number(s)
    );
    proc.kill(sig);
    const exitCode = await new Promise<number | null>((resolveExit) => {
      proc.on("close", (code) => {
        resolveExit(code);
      });
    });
    const expectedCode = sig === "SIGTERM" ? 143 : 130;
    assert.strictEqual(exitCode, expectedCode, sigOut);
    assert.isTrue(
      Str.includes("01-fast.ndjson\tmax-steps\t1\t1\t0\tSAME")(sigOut)
    );
    assert.isTrue(Str.includes(`interrupted by ${sig}`)(sigOut), sigOut);
    const allDead = await waitUntil(
      () => Arr.every(spawnedPids, (pid) => !isPidAlive(pid)),
      2000
    );
    assert.isTrue(
      allDead,
      `leftover child PIDs after ${sig}: ${JSON.stringify(spawnedPids)}`
    );
  }
  return { f1, streamBin };
};
