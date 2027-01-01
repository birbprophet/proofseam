import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { arenaSupportOps } from "./support.fake.ts";
import type { TargetCpu } from "./types.ts";

const GNU_HOST = "x86_64-unknown-linux-gnu";
const MUSL_HOST = "x86_64-unknown-linux-musl";
const SELECT_FLAG = "-C llvm-args=-pgo-instr-select=false";

const CPU_PREFIX: ReadonlyArray<readonly [TargetCpu, string]> = [
  ["portable", ""],
  ["x86-64-v3", "-C target-cpu=x86-64-v3 "],
  ["native", "-C target-cpu=native "],
];

const TUNABLES: ReadonlyArray<readonly [string, string]> = [
  ["", "glibc.malloc.hugetlb=1"],
  ["glibc.malloc.hugetlb=0", "glibc.malloc.hugetlb=1"],
  [
    "glibc.malloc.hugetlb=2:glibc.malloc.arena_max=4",
    "glibc.malloc.arena_max=4:glibc.malloc.hugetlb=1",
  ],
];

const readLines = (filePath: string): ReadonlyArray<string> =>
  Arr.filter(
    Str.split("\n")(
      new TextDecoder("utf-8", { fatal: true }).decode(
        fs.readFileSync(filePath)
      )
    ),
    (line) => line !== ""
  );

const checkBuild = (dir: string, script: string): void => {
  const stubs = path.join(dir, "stubs");
  fs.mkdirSync(stubs, { recursive: true });
  const cargoLog = path.join(dir, "cargo.log");
  const trainer = arenaSupportOps.makeStub(
    stubs,
    "trainer",
    'echo profile > "$LLVM_PROFILE_FILE"'
  );
  arenaSupportOps.makeStub(
    stubs,
    "rustc",
    `printf "host: ${GNU_HOST}\\nLLVM version: 1.2.3\\n"`
  );
  arenaSupportOps.makeStub(
    stubs,
    "cargo",
    Arr.join(
      [
        `printf "%s|%s\\n" "$CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS" "$RUSTFLAGS" >> "${cargoLog}"`,
        `mkdir -p "$CARGO_TARGET_DIR/${GNU_HOST}/release"`,
        `cp "${trainer}" "$CARGO_TARGET_DIR/${GNU_HOST}/release/proofseam-kcheck"`,
      ],
      "\n"
    )
  );
  const profdata = arenaSupportOps.makeStub(
    stubs,
    "profdata",
    'if [ "$1" = "--version" ]; then echo "LLVM version 1.2.3"; else echo merged > "$3"; fi'
  );
  const init = path.join(dir, "init.ndjson");
  const std = path.join(dir, "std.ndjson");
  fs.writeFileSync(init, "init\n");
  fs.writeFileSync(std, "std\n");

  for (const [targetCpu, prefix] of CPU_PREFIX) {
    fs.rmSync(cargoLog, { force: true });
    const outDir = path.join(dir, `out-${targetCpu}`);
    const res = spawnSync(
      "bun",
      [
        "run",
        script,
        "build",
        "--out-dir",
        outDir,
        "--target-cpu",
        targetCpu,
        init,
        std,
      ],
      {
        encoding: "utf8",
        env: {
          ...process.env,
          LLVM_PROFDATA: profdata,
          PATH: `${stubs}${path.delimiter}${process.env["PATH"] ?? ""}`,
        },
      }
    );
    assert.strictEqual(res.status, 0, res.stdout + res.stderr);
    const calls = readLines(cargoLog);
    assert.strictEqual(calls.length, 2);
    const codegen = `${prefix}${SELECT_FLAG}`;
    for (const [idx, stage] of ["generate", "use"].entries()) {
      assert.isTrue(
        Str.startsWith(`true|${codegen} -C profile-${stage}=`)(
          calls[idx] ?? ""
        ),
        calls[idx]
      );
    }
    const info = readLines(path.join(outDir, "build-info.txt"));
    assert.isTrue(info.includes("profile_overflow_checks=true"));
    assert.isTrue(info.includes(`rustflags=${codegen}`));
  }
};

const checkRun = (dir: string, script: string): void => {
  const outDir = path.join(dir, "run");
  const runArena = (
    host: string,
    args: ReadonlyArray<string>,
    tunables: string
  ) => {
    const binDir = path.join(outDir, host, "release");
    fs.mkdirSync(binDir, { recursive: true });
    fs.writeFileSync(path.join(outDir, "host"), `${host}\n`);
    arenaSupportOps.makeStub(
      binDir,
      "proofseam-kcheck",
      'printf "%s\\n" "${GLIBC_TUNABLES-}" "$@"'
    );
    return spawnSync(
      "bun",
      ["run", script, "run", "--out-dir", outDir, ...args],
      {
        encoding: "utf8",
        env: { ...process.env, GLIBC_TUNABLES: tunables },
      }
    );
  };

  for (const [current, expected] of TUNABLES) {
    const on = runArena(GNU_HOST, ["--hugetlb", "--jobs", "8", "x"], current);
    assert.strictEqual(on.stdout, `${expected}\n--jobs\n8\nx\n`, on.stderr);
    const off = runArena(GNU_HOST, ["--jobs", "8", "x"], current);
    assert.strictEqual(off.stdout, `${current}\n--jobs\n8\nx\n`, off.stderr);
  }

  const forwarded = runArena(GNU_HOST, ["--", "--hugetlb"], "");
  assert.strictEqual(forwarded.stdout, "\n--jobs\n1\n--hugetlb\n");

  const refused = runArena(MUSL_HOST, ["--hugetlb", "x"], "");
  assert.strictEqual(refused.status, 2, refused.stdout + refused.stderr);
  assert.strictEqual(refused.stdout, "");
};

export const testBuildAndRunCli = (script: string) =>
  Effect.acquireUseRelease(
    Effect.sync(() =>
      fs.realpathSync(
        fs.mkdtempSync(path.join(os.tmpdir(), "arena-build-run-mbt-"))
      )
    ),
    (dir) =>
      Effect.sync(() => {
        checkBuild(dir, script);
        checkRun(dir, script);
      }),
    (dir) =>
      Effect.sync(() => {
        fs.rmSync(dir, { recursive: true, force: true });
      })
  );
