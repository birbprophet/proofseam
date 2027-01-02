import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Duration from "effect/Duration";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import { runCli } from "./index.ts";
import {
  lookupAndRestoreSeamArtifacts,
  storeSeamArtifacts,
} from "./seam-artifact-cache.ts";
import { checkBuildPreconditions } from "./seam-preconditions.ts";
import type { SeamCommandExecutor } from "./seam-runner-exec.ts";
import { runSeamRunner, SEAM_RUN_USAGE } from "./seam-runner.ts";

const VALID_WASM = new Uint8Array([
  0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00, 0x01, 0x04,
]);
const VALID_OLEAN = new Uint8Array([
  0x6f, 0x6c, 0x65, 0x61, 0x6e, 0x04, 0x00, 0x01, 0x02,
]);
const VALID_ELF = new Uint8Array([
  0x7f, 0x45, 0x4c, 0x46, 0x02, 0x01, 0x01, 0x00,
]);

const writeBytes = (
  root: string,
  rel: string,
  bytes: Uint8Array,
  mode = 0o644
) => {
  const full = path.join(root, rel);
  fs.mkdirSync(path.dirname(full), { recursive: true });
  fs.writeFileSync(full, bytes, { mode });
  fs.chmodSync(full, mode);
  return full;
};

describe("@proofseam/cli incremental parallel seam runner MBT", () => {
  it.live(
    "restores .olean and .wasm artifacts from content-addressed CoW cache and fails closed on every corruption mode",
    () =>
      withConsumer((dir) =>
        Effect.gen(function* () {
          const corruptionModes = [
            "corrupt-json",
            "manifest-digest-mismatch",
            "missing-blob",
            "blob-size-mismatch",
            "blob-digest-mismatch",
            "hmac-rejected",
            "symlink-entry",
            "symlink-blob",
          ] as const;

          const verdict = yield* exhaustive({
            axes: { mode: corruptionModes },
            prop: ({ mode }) =>
              Effect.gen(function* () {
                const ws = fs.mkdtempSync(path.join(dir, `cache-${mode}-`));
                const cacheDir = path.join(ws, ".cache");
                putFile(ws)(
                  "src/math.ts",
                  "export function f() { return 1; }\n"
                );
                const manifest: C.SeamRunnerManifest = {
                  schemaVersion: C.SEAM_RUNNER_SCHEMA_VERSION,
                  seams: [
                    {
                      id: "build-artifacts",
                      kind: "wasm",
                      anchors: [{ file: "src/math.ts", symbol: "f" }],
                      command: ["fake-build"],
                      artifacts: [
                        { relPath: "build/mod.wasm", kind: "wasm" },
                        { relPath: "build/Mod.olean", kind: "olean" },
                      ],
                    },
                  ],
                };
                let execCalls = 0;
                const executor: SeamCommandExecutor = ({ cwd }) =>
                  Effect.sync(() => {
                    execCalls += 1;
                    writeBytes(cwd, "build/mod.wasm", VALID_WASM);
                    writeBytes(cwd, "build/Mod.olean", VALID_OLEAN);
                    return {
                      exitCode: 0,
                      timedOut: false,
                      elapsedMs: 1,
                      output: "built",
                    };
                  });

                const first = yield* runSeamRunner({
                  cwd: ws,
                  manifest,
                  cacheDir,
                  hmacKey: "seam-hmac-key",
                  executor,
                });
                assert.isTrue(first.ok, mode);
                assert.strictEqual(execCalls, 1, mode);
                assert.strictEqual(first.seams[0]?.status, "passed", mode);

                fs.rmSync(path.join(ws, "build"), {
                  recursive: true,
                  force: true,
                });

                const hit = yield* runSeamRunner({
                  cwd: ws,
                  manifest,
                  cacheDir,
                  hmacKey: "seam-hmac-key",
                  executor,
                });
                assert.isTrue(hit.ok, mode);
                assert.strictEqual(execCalls, 1, mode);
                assert.strictEqual(hit.seams[0]?.status, "cached", mode);
                assert.strictEqual(hit.seams[0]?.cacheStatus, "hit", mode);
                assert.isTrue(
                  hit.seams[0]?.materializationMode === "cow" ||
                    hit.seams[0]?.materializationMode === "copy",
                  mode
                );
                assert.deepStrictEqual(
                  new Uint8Array(
                    fs.readFileSync(path.join(ws, "build/mod.wasm"))
                  ),
                  VALID_WASM,
                  mode
                );
                assert.deepStrictEqual(
                  new Uint8Array(
                    fs.readFileSync(path.join(ws, "build/Mod.olean"))
                  ),
                  VALID_OLEAN,
                  mode
                );

                fs.rmSync(path.join(ws, "build"), {
                  recursive: true,
                  force: true,
                });
                const keyHex = Str.slice("sha256:".length)(
                  hit.seams[0]?.cacheKey ?? ""
                );
                const entryPath = path.join(
                  cacheDir,
                  "entries",
                  `${keyHex}.json`
                );
                const wasmBlobHex = Str.slice("sha256:".length)(
                  C.sha256Digest(VALID_WASM)
                );
                const wasmBlobPath = path.join(cacheDir, "blobs", wasmBlobHex);
                const oleanBlobHex = Str.slice("sha256:".length)(
                  C.sha256Digest(VALID_OLEAN)
                );
                const oleanBlobPath = path.join(
                  cacheDir,
                  "blobs",
                  oleanBlobHex
                );
                const rawText = new TextDecoder("utf-8", {
                  fatal: true,
                }).decode(fs.readFileSync(entryPath));

                let expectedReason: string = mode;
                if (mode === "corrupt-json") {
                  fs.chmodSync(entryPath, 0o600);
                  fs.writeFileSync(entryPath, "{not-valid-json");
                } else if (mode === "manifest-digest-mismatch") {
                  fs.chmodSync(entryPath, 0o600);
                  const obj = yield* Schema.decodeEffect(
                    Schema.fromJsonString(C.ArtifactCacheEntry)
                  )(rawText);
                  const d = obj.manifestDigest;
                  const flipped = `${Str.slice(0, -1)(d)}${Str.endsWith("0")(d) ? "1" : "0"}`;
                  fs.writeFileSync(
                    entryPath,
                    JSON.stringify({ ...obj, manifestDigest: flipped })
                  );
                } else if (mode === "missing-blob") {
                  fs.rmSync(wasmBlobPath);
                } else if (mode === "blob-size-mismatch") {
                  fs.chmodSync(wasmBlobPath, 0o600);
                  fs.writeFileSync(wasmBlobPath, VALID_WASM.slice(0, 4));
                } else if (mode === "blob-digest-mismatch") {
                  fs.chmodSync(oleanBlobPath, 0o600);
                  const flippedBytes = new Uint8Array(VALID_OLEAN);
                  flippedBytes[flippedBytes.length - 1] =
                    (flippedBytes[flippedBytes.length - 1] ?? 0) ^ 0xff;
                  fs.writeFileSync(oleanBlobPath, flippedBytes);
                } else if (mode === "hmac-rejected") {
                  fs.chmodSync(entryPath, 0o600);
                  const obj = yield* Schema.decodeEffect(
                    Schema.fromJsonString(C.ArtifactCacheEntry)
                  )(rawText);
                  fs.writeFileSync(
                    entryPath,
                    JSON.stringify({
                      ...obj,
                      hmacSha256: C.sha256Digest("forged"),
                    })
                  );
                } else if (mode === "symlink-entry") {
                  expectedReason = "unsafe-path";
                  const decoy = path.join(ws, "decoy-entry.json");
                  fs.writeFileSync(decoy, rawText);
                  fs.rmSync(entryPath);
                  fs.symlinkSync(decoy, entryPath);
                } else {
                  expectedReason = "unsafe-path";
                  const decoy = path.join(ws, "decoy-blob.bin");
                  fs.writeFileSync(decoy, VALID_WASM);
                  fs.rmSync(wasmBlobPath);
                  fs.symlinkSync(decoy, wasmBlobPath);
                }

                const corrupted = yield* runSeamRunner({
                  cwd: ws,
                  manifest,
                  cacheDir,
                  hmacKey: "seam-hmac-key",
                  executor,
                });
                assert.isFalse(corrupted.ok, mode);
                assert.strictEqual(
                  execCalls,
                  1,
                  `must not silently re-run on ${mode}`
                );
                assert.strictEqual(
                  corrupted.seams[0]?.status,
                  "cache-corrupted",
                  mode
                );
                assert.include(
                  corrupted.seams[0]?.message ?? "",
                  expectedReason,
                  mode
                );
                assert.strictEqual(corrupted.counts.cacheCorrupted, 1, mode);
                assert.isFalse(
                  fs.existsSync(path.join(ws, "build/mod.wasm")),
                  `must not materialize corrupt artifact on ${mode}`
                );
              }),
          });
          assert.strictEqual(verdict._tag, "Passed");

          const ws2 = fs.mkdtempSync(path.join(dir, "store-invalid-"));
          writeBytes(ws2, "bad.wasm", new Uint8Array([1, 2, 3, 4]));
          const badStore = storeSeamArtifacts({
            cacheDir: path.join(ws2, ".cache"),
            cwd: ws2,
            cacheKey: C.sha256Digest("k"),
            inputDigest: C.sha256Digest("i"),
            seamId: "s",
            kind: "wasm",
            artifacts: [{ relPath: "bad.wasm", kind: "wasm" }],
          });
          assert.isTrue(Result.isFailure(badStore));
          const badDirLookup = lookupAndRestoreSeamArtifacts({
            cacheDir: "../escape",
            cwd: ws2,
            expectedCacheKey: C.sha256Digest("k"),
            expectedInputDigest: C.sha256Digest("i"),
            expectedSeamId: "s",
            expectedArtifacts: [],
          });
          assert.isTrue(Result.isFailure(badDirLookup));
        })
      ).pipe(Effect.provide(NodeServices.layer)),
    30_000
  );

  it.live(
    "enforces declarative build-artifact preconditions fail-fast across missing, corrupt, non-executable, symlink, and digest-mismatch matrices",
    () =>
      withConsumer((dir) =>
        Effect.gen(function* () {
          const preCases = [
            "ok-wasm",
            "ok-native",
            "ok-olean",
            "missing",
            "not-regular-file",
            "symlink",
            "too-small",
            "not-executable",
            "invalid-wasm-header",
            "invalid-olean-header",
            "invalid-native-header",
            "digest-mismatch",
          ] as const;

          const verdict = yield* exhaustive({
            axes: { tc: preCases },
            prop: ({ tc }) =>
              Effect.gen(function* () {
                const ws = fs.mkdtempSync(path.join(dir, `pre-${tc}-`));
                putFile(ws)("src/app.ts", "export const v = 1;\n");
                let precondition: C.BuildPrecondition;
                let expectStatus: C.PreconditionCheckStatus = "ok";
                if (tc === "ok-wasm") {
                  writeBytes(ws, "bin/kernel.wasm", VALID_WASM);
                  precondition = {
                    id: "wasm-bin",
                    path: "bin/kernel.wasm",
                    kind: "wasm",
                    sha256: C.sha256Digest(VALID_WASM),
                    minBytes: 8,
                  };
                } else if (tc === "ok-native") {
                  writeBytes(ws, "bin/kcheck", VALID_ELF, 0o755);
                  precondition = {
                    id: "native-bin",
                    path: "bin/kcheck",
                    kind: "native",
                  };
                } else if (tc === "ok-olean") {
                  writeBytes(ws, "lean/Mod.olean", VALID_OLEAN);
                  precondition = {
                    id: "olean-bin",
                    path: "lean/Mod.olean",
                    kind: "olean",
                  };
                } else if (tc === "missing") {
                  expectStatus = "missing";
                  precondition = {
                    id: "missing-wasm",
                    path: "bin/missing.wasm",
                    kind: "wasm",
                    hint: "cargo build --target wasm32-unknown-unknown",
                  };
                } else if (tc === "not-regular-file") {
                  expectStatus = "not-regular-file";
                  fs.mkdirSync(path.join(ws, "bin/dir.wasm"), {
                    recursive: true,
                  });
                  precondition = {
                    id: "dir-wasm",
                    path: "bin/dir.wasm",
                    kind: "wasm",
                  };
                } else if (tc === "symlink") {
                  expectStatus = "symlink";
                  const real = writeBytes(ws, "bin/real.wasm", VALID_WASM);
                  fs.symlinkSync(real, path.join(ws, "bin/link.wasm"));
                  precondition = {
                    id: "link-wasm",
                    path: "bin/link.wasm",
                    kind: "wasm",
                  };
                } else if (tc === "too-small") {
                  expectStatus = "too-small";
                  writeBytes(ws, "bin/tiny.wasm", VALID_WASM);
                  precondition = {
                    id: "tiny-wasm",
                    path: "bin/tiny.wasm",
                    kind: "wasm",
                    minBytes: 64,
                  };
                } else if (tc === "not-executable") {
                  expectStatus = "not-executable";
                  writeBytes(ws, "bin/kcheck", VALID_ELF, 0o644);
                  precondition = {
                    id: "noexec-bin",
                    path: "bin/kcheck",
                    kind: "native",
                  };
                } else if (tc === "invalid-wasm-header") {
                  expectStatus = "invalid-wasm-header";
                  writeBytes(
                    ws,
                    "bin/bad.wasm",
                    new Uint8Array([1, 2, 3, 4, 5, 6, 7, 8])
                  );
                  precondition = {
                    id: "bad-wasm",
                    path: "bin/bad.wasm",
                    kind: "wasm",
                  };
                } else if (tc === "invalid-olean-header") {
                  expectStatus = "invalid-olean-header";
                  writeBytes(
                    ws,
                    "lean/bad.olean",
                    new Uint8Array([1, 2, 3, 4, 5, 6])
                  );
                  precondition = {
                    id: "bad-olean",
                    path: "lean/bad.olean",
                    kind: "olean",
                  };
                } else if (tc === "invalid-native-header") {
                  expectStatus = "invalid-native-header";
                  writeBytes(
                    ws,
                    "bin/bad-native",
                    new Uint8Array([9, 9, 9, 9, 9]),
                    0o755
                  );
                  precondition = {
                    id: "bad-native",
                    path: "bin/bad-native",
                    kind: "native",
                  };
                } else {
                  expectStatus = "digest-mismatch";
                  writeBytes(ws, "bin/kernel.wasm", VALID_WASM);
                  precondition = {
                    id: "pin-wasm",
                    path: "bin/kernel.wasm",
                    kind: "wasm",
                    sha256: C.sha256Digest("stale-digest"),
                  };
                }

                const direct = checkBuildPreconditions({
                  cwd: ws,
                  targets: [{ seamId: "s1", precondition }],
                });
                assert.strictEqual(direct.ok, expectStatus === "ok", tc);
                assert.strictEqual(direct.results[0]?.status, expectStatus, tc);

                let calls = 0;
                const report = yield* runSeamRunner({
                  cwd: ws,
                  manifest: {
                    schemaVersion: C.SEAM_RUNNER_SCHEMA_VERSION,
                    preconditions: [precondition],
                    seams: [
                      {
                        id: "s1",
                        kind: "wasm",
                        anchors: [{ file: "src/app.ts", symbol: "v" }],
                        command: ["noop"],
                      },
                    ],
                  },
                  noCache: true,
                  executor: () =>
                    Effect.sync(() => {
                      calls += 1;
                      return {
                        exitCode: 0,
                        timedOut: false,
                        elapsedMs: 1,
                        output: "ok",
                      };
                    }),
                });
                assert.strictEqual(report.ok, expectStatus === "ok", tc);
                assert.strictEqual(
                  calls,
                  expectStatus === "ok" ? 1 : 0,
                  `fail-fast violated for ${tc}`
                );
                if (expectStatus !== "ok") {
                  assert.strictEqual(
                    report.seams[0]?.status,
                    "precondition-failed",
                    tc
                  );
                  if (tc === "missing")
                    assert.include(
                      report.seams[0]?.message ?? "",
                      "cargo build --target wasm32-unknown-unknown"
                    );
                }
              }),
          });
          assert.strictEqual(verdict._tag, "Passed");
        })
      ).pipe(Effect.provide(NodeServices.layer)),
    30_000
  );

  it.live(
    "executes independent seams in parallel with DAG ordering, enforces per-seam and total wall-clock caps, and exposes proofseam seam-run CLI",
    () =>
      withConsumer((dir) =>
        Effect.gen(function* () {
          const parWs = fs.mkdtempSync(path.join(dir, "parallel-"));
          putFile(parWs)("src/a.ts", "export const a = 1;\n");
          putFile(parWs)("src/b.ts", "export const b = 2;\n");
          putFile(parWs)("src/c.ts", "export const c = 3;\n");
          putFile(parWs)("src/d.ts", "export const d = 4;\n");
          const parManifest: C.SeamRunnerManifest = {
            schemaVersion: C.SEAM_RUNNER_SCHEMA_VERSION,
            concurrency: 3,
            seams: [
              {
                id: "s-a",
                kind: "contract",
                anchors: [{ file: "src/a.ts", symbol: "a" }],
                command: ["run-a"],
              },
              {
                id: "s-b",
                kind: "contract",
                anchors: [{ file: "src/b.ts", symbol: "b" }],
                command: ["run-b"],
              },
              {
                id: "s-c",
                kind: "contract",
                anchors: [{ file: "src/c.ts", symbol: "c" }],
                command: ["run-c"],
              },
              {
                id: "s-after",
                kind: "contract",
                anchors: [{ file: "src/d.ts", symbol: "d" }],
                dependsOn: ["s-a", "s-b"],
                command: ["run-after"],
              },
            ],
          };
          let active = 0;
          let maxActive = 0;
          const finished = new Set<string>();
          let depOrderOk = true;
          const parExecutor: SeamCommandExecutor = ({ seam }) =>
            Effect.gen(function* () {
              if (
                seam.id === "s-after" &&
                (!finished.has("s-a") || !finished.has("s-b"))
              )
                depOrderOk = false;
              active += 1;
              if (active > maxActive) maxActive = active;
              yield* Effect.sleep(Duration.millis(40));
              active -= 1;
              finished.add(seam.id);
              return {
                exitCode: 0,
                timedOut: false,
                elapsedMs: 40,
                output: seam.id,
              };
            });
          const parReport = yield* runSeamRunner({
            cwd: parWs,
            manifest: parManifest,
            noCache: true,
            executor: parExecutor,
          });
          assert.isTrue(parReport.ok);
          assert.isTrue(depOrderOk);
          assert.isAtLeast(maxActive, 2);
          assert.strictEqual(parReport.counts.passed, 4);

          const timeoutWs = fs.mkdtempSync(path.join(dir, "timeout-"));
          putFile(timeoutWs)("src/slow.ts", "export const slow = 1;\n");
          const slowManifest: C.SeamRunnerManifest = {
            schemaVersion: C.SEAM_RUNNER_SCHEMA_VERSION,
            seams: [
              {
                id: "slow-seam",
                kind: "native",
                anchors: [{ file: "src/slow.ts", symbol: "slow" }],
                command: [
                  process.execPath,
                  "-e",
                  "setInterval(() => {}, 1000)",
                ],
                wallClockCapMs: 120,
              },
            ],
          };
          const slowReport = yield* runSeamRunner({
            cwd: timeoutWs,
            manifest: slowManifest,
            cacheDir: path.join(timeoutWs, ".cache"),
          });
          assert.isFalse(slowReport.ok);
          assert.strictEqual(slowReport.seams[0]?.status, "timed-out");
          assert.isTrue(slowReport.seams[0]?.timedOut);
          assert.strictEqual(slowReport.counts.timedOut, 1);
          assert.isFalse(
            fs.existsSync(path.join(timeoutWs, ".cache", "entries")) &&
              fs.readdirSync(path.join(timeoutWs, ".cache", "entries")).length >
                0
          );

          const budgetReport = yield* runSeamRunner({
            cwd: parWs,
            manifest: {
              ...parManifest,
              concurrency: 1,
              totalWallClockCapMs: 60,
            },
            noCache: true,
            executor: () =>
              Effect.gen(function* () {
                yield* Effect.sleep(Duration.millis(45));
                return {
                  exitCode: 0,
                  timedOut: false,
                  elapsedMs: 45,
                  output: "ok",
                };
              }),
          });
          assert.isFalse(budgetReport.ok);
          assert.isTrue(budgetReport.totalBudgetExceeded);

          const cliBase = fs.mkdtempSync(path.join(dir, "cli-base-"));
          const cliHead = fs.mkdtempSync(path.join(dir, "cli-head-"));
          putFile(cliBase)(
            "src/math.ts",
            "export function add(x: number) { return x + 1; }\nexport function mul(x: number) { return x * 2; }\n"
          );
          putFile(cliHead)(
            "src/math.ts",
            'export { add } from "./add.ts";\nexport { mul } from "./mul.ts";\n'
          );
          putFile(cliHead)(
            "src/add.ts",
            "export function add(x: number) { return x + 1; }\n"
          );
          putFile(cliHead)(
            "src/mul.ts",
            "export function mul(x: number) { return x * 3; }\n"
          );
          writeBytes(cliHead, "bin/tool.wasm", VALID_WASM);
          const emitScript =
            'const fs=require("node:fs");fs.mkdirSync("out",{recursive:true});fs.writeFileSync("out/mul.wasm",Buffer.from([0,97,115,109,1,0,0,0]));';
          const cliManifest: C.SeamRunnerManifest = {
            schemaVersion: C.SEAM_RUNNER_SCHEMA_VERSION,
            preconditions: [
              { id: "tool-wasm", path: "bin/tool.wasm", kind: "wasm" },
            ],
            seams: [
              {
                id: "seam-add",
                kind: "contract",
                anchors: [{ file: "src/math.ts", symbol: "add" }],
                command: [process.execPath, "-e", "process.exit(0)"],
              },
              {
                id: "seam-mul",
                kind: "wasm",
                anchors: [{ file: "src/math.ts", symbol: "mul" }],
                command: [process.execPath, "-e", emitScript],
                artifacts: [{ relPath: "out/mul.wasm", kind: "wasm" }],
              },
            ],
          };
          putFile(cliHead)("proofseam.seams.json", JSON.stringify(cliManifest));

          const helpRes = yield* Effect.result(runCli(["seam-run", "--help"]));
          assert.isTrue(Result.isSuccess(helpRes));
          if (Result.isSuccess(helpRes)) {
            assert.strictEqual(helpRes.success.exitCode, 0);
            assert.strictEqual(helpRes.success.output, SEAM_RUN_USAGE);
          }

          const badJobs = yield* Effect.result(
            runCli(["seam-run", "--cwd", cliHead, "--jobs", "0"])
          );
          assert.isTrue(Result.isFailure(badJobs));
          if (Result.isFailure(badJobs))
            assert.strictEqual(badJobs.failure.code, "usage");

          const incFirst = yield* runCli([
            "seam-run",
            "--cwd",
            cliHead,
            "--base-dir",
            cliBase,
            "--jobs",
            "2",
            "--json",
          ]);
          assert.strictEqual(incFirst.exitCode, 0, incFirst.output);
          assert.isDefined(incFirst.seamRun);
          assert.strictEqual(incFirst.seamRun.mode, "incremental");
          assert.deepStrictEqual(incFirst.seamRun.scope.selectedSeams, [
            "seam-mul",
          ]);
          assert.deepStrictEqual(incFirst.seamRun.scope.skippedSeams, [
            "seam-add",
          ]);
          assert.strictEqual(incFirst.seamRun.counts.passed, 1);
          assert.strictEqual(incFirst.seamRun.counts.skipped, 1);

          fs.rmSync(path.join(cliHead, "out/mul.wasm"));
          const incSecond = yield* runCli([
            "seam-run",
            "--cwd",
            cliHead,
            "--base-dir",
            cliBase,
            "--jobs",
            "2",
          ]);
          assert.strictEqual(incSecond.exitCode, 0, incSecond.output);
          assert.isDefined(incSecond.seamRun);
          assert.strictEqual(incSecond.seamRun.counts.cached, 1);
          assert.include(incSecond.output, "proofseam seam-run: PASS");
          assert.isTrue(fs.existsSync(path.join(cliHead, "out/mul.wasm")));

          fs.rmSync(path.join(cliHead, "bin/tool.wasm"));
          const missingPre = yield* runCli([
            "seam-run",
            "--cwd",
            cliHead,
            "--base-dir",
            cliBase,
            "--json",
          ]);
          assert.strictEqual(missingPre.exitCode, 2);
          assert.strictEqual(missingPre.seamRun?.counts.preconditionFailed, 1);
          assert.isTrue(
            Arr.some(
              missingPre.seamRun?.preconditions ?? [],
              (p) => p.status === "missing"
            )
          );
        })
      ).pipe(Effect.provide(NodeServices.layer)),
    30_000
  );

  it.live(
    "hashes global invalidators fail-closed, selects cache.extraInputs with dependents, tracks Lean multi-module imports, and separates flags from argv",
    () =>
      withConsumer((dir) =>
        Effect.gen(function* () {
          const gWs = fs.mkdtempSync(path.join(dir, "global-inv-"));
          const gCache = path.join(gWs, ".cache");
          putFile(gWs)("src/math.ts", "export function calc() { return 1; }\n");
          putFile(gWs)(
            "tsconfig.json",
            '{"compilerOptions":{"strict":true}}\n'
          );
          const gManifest: C.SeamRunnerManifest = {
            schemaVersion: C.SEAM_RUNNER_SCHEMA_VERSION,
            globalInvalidators: ["tsconfig.json"],
            seams: [
              {
                id: "seam-calc",
                kind: "wasm",
                anchors: [{ file: "src/math.ts", symbol: "calc" }],
                command: ["fake-build"],
                artifacts: [{ relPath: "build/calc.wasm", kind: "wasm" }],
              },
            ],
          };
          let gCalls = 0;
          const gExec: SeamCommandExecutor = ({ cwd }) =>
            Effect.sync(() => {
              gCalls += 1;
              writeBytes(
                cwd,
                "build/calc.wasm",
                new Uint8Array([
                  0x00,
                  0x61,
                  0x73,
                  0x6d,
                  0x01,
                  0x00,
                  0x00,
                  0x00,
                  gCalls,
                ])
              );
              return {
                exitCode: 0,
                timedOut: false,
                elapsedMs: 1,
                output: "ok",
              };
            });

          const gRun1 = yield* runSeamRunner({
            cwd: gWs,
            manifest: gManifest,
            cacheDir: gCache,
            executor: gExec,
          });
          assert.isTrue(gRun1.ok);
          assert.strictEqual(gCalls, 1);
          assert.strictEqual(gRun1.seams[0]?.status, "passed");

          fs.rmSync(path.join(gWs, "build"), { recursive: true, force: true });
          const gHit = yield* runSeamRunner({
            cwd: gWs,
            manifest: gManifest,
            cacheDir: gCache,
            executor: gExec,
          });
          assert.isTrue(gHit.ok);
          assert.strictEqual(gCalls, 1);
          assert.strictEqual(gHit.seams[0]?.status, "cached");
          assert.strictEqual(gHit.seams[0]?.cacheKey, gRun1.seams[0]?.cacheKey);

          putFile(gWs)(
            "tsconfig.json",
            '{"compilerOptions":{"strict":false}}\n'
          );
          fs.rmSync(path.join(gWs, "build"), { recursive: true, force: true });
          const gChanged = yield* runSeamRunner({
            cwd: gWs,
            manifest: gManifest,
            cacheDir: gCache,
            changedFiles: ["tsconfig.json"],
            executor: gExec,
          });
          assert.isTrue(gChanged.ok);
          assert.strictEqual(gCalls, 2);
          assert.strictEqual(gChanged.seams[0]?.status, "passed");
          assert.strictEqual(gChanged.seams[0]?.cacheStatus, "miss");
          assert.notStrictEqual(
            gChanged.seams[0]?.cacheKey,
            gRun1.seams[0]?.cacheKey
          );

          const badGlobalVerdict = yield* exhaustive({
            axes: {
              fault: ["missing", "symlink", "directory"] as const,
            },
            prop: ({ fault }) =>
              Effect.gen(function* () {
                const ws = fs.mkdtempSync(path.join(dir, `gfail-${fault}-`));
                putFile(ws)(
                  "src/math.ts",
                  "export function calc() { return 1; }\n"
                );
                const target = path.join(ws, "tsconfig.json");
                if (fault === "symlink") {
                  putFile(ws)("decoy.json", "{}");
                  fs.symlinkSync(path.join(ws, "decoy.json"), target);
                } else if (fault === "directory") {
                  fs.mkdirSync(target, { recursive: true });
                }
                let calls = 0;
                const rep = yield* runSeamRunner({
                  cwd: ws,
                  manifest: gManifest,
                  cacheDir: gCache,
                  executor: () =>
                    Effect.sync(() => {
                      calls += 1;
                      return {
                        exitCode: 0,
                        timedOut: false,
                        elapsedMs: 1,
                        output: "ok",
                      };
                    }),
                });
                assert.isFalse(rep.ok, fault);
                assert.strictEqual(calls, 0, fault);
                assert.strictEqual(rep.seams[0]?.status, "failed", fault);
                assert.isFalse(
                  fs.existsSync(path.join(ws, "build/calc.wasm")),
                  fault
                );
              }),
          });
          assert.strictEqual(badGlobalVerdict._tag, "Passed");

          const eWs = fs.mkdtempSync(path.join(dir, "extra-inputs-"));
          putFile(eWs)("src/base.ts", "export const baseVal = 1;\n");
          putFile(eWs)("src/dep.ts", "export const depVal = 2;\n");
          putFile(eWs)("src/other.ts", "export const otherVal = 3;\n");
          putFile(eWs)("config.json", '{"v":1}\n');
          const eManifest: C.SeamRunnerManifest = {
            schemaVersion: C.SEAM_RUNNER_SCHEMA_VERSION,
            seams: [
              {
                id: "seam-base",
                kind: "contract",
                anchors: [{ file: "src/base.ts", symbol: "baseVal" }],
                command: [process.execPath, "-e", "process.exit(0)"],
                cache: {
                  toolchain: { node: "22" },
                  extraInputs: ["config.json"],
                },
              },
              {
                id: "seam-dep",
                kind: "trace",
                anchors: [{ file: "src/dep.ts", symbol: "depVal" }],
                dependsOn: ["seam-base"],
                command: [process.execPath, "-e", "process.exit(0)"],
              },
              {
                id: "seam-other",
                kind: "contract",
                anchors: [{ file: "src/other.ts", symbol: "otherVal" }],
                command: [process.execPath, "-e", "process.exit(0)"],
              },
            ],
          };
          putFile(eWs)("proofseam.seams.json", JSON.stringify(eManifest));
          const extraRun1 = yield* runCli([
            "seam-run",
            "--cwd",
            eWs,
            "--changed",
            "config.json",
            "--json",
          ]);
          assert.strictEqual(extraRun1.exitCode, 0, extraRun1.output);
          assert.isDefined(extraRun1.seamRun);
          assert.deepStrictEqual(extraRun1.seamRun.scope.selectedSeams, [
            "seam-base",
            "seam-dep",
          ]);
          assert.deepStrictEqual(extraRun1.seamRun.scope.skippedSeams, [
            "seam-other",
          ]);
          assert.strictEqual(extraRun1.seamRun.counts.passed, 2);
          assert.strictEqual(extraRun1.seamRun.counts.skipped, 1);

          const baseKeyV1 = extraRun1.seamRun.seams.find(
            (s) => s.seamId === "seam-base"
          )?.cacheKey;
          putFile(eWs)("config.json", '{"v":2}\n');
          const extraRun2 = yield* runCli([
            "seam-run",
            "--cwd",
            eWs,
            "--changed",
            "config.json",
            "--json",
          ]);
          assert.strictEqual(extraRun2.exitCode, 0, extraRun2.output);
          assert.isDefined(extraRun2.seamRun);
          const baseOutcomeV2 = extraRun2.seamRun.seams.find(
            (s) => s.seamId === "seam-base"
          );
          assert.strictEqual(baseOutcomeV2?.status, "passed");
          assert.strictEqual(baseOutcomeV2?.cacheStatus, "miss");
          assert.notStrictEqual(baseOutcomeV2?.cacheKey, baseKeyV1);

          const leanWs = fs.mkdtempSync(path.join(dir, "lean-multi-"));
          putFile(leanWs)("lean/Main.lean", "public import all SubA SubB\n");
          putFile(leanWs)(
            "lean/SubA.lean",
            "namespace Alpha\ntheorem theoremA : Nat := 1\nend Alpha\n"
          );
          putFile(leanWs)(
            "lean/SubB.lean",
            "namespace Beta\ntheorem theoremB : Nat := 2\nend Beta\n"
          );
          const leanManifest: C.SeamRunnerManifest = {
            schemaVersion: C.SEAM_RUNNER_SCHEMA_VERSION,
            seams: [
              {
                id: "lean-alpha",
                kind: "lean-olean",
                anchors: [{ file: "lean/Main.lean", symbol: "Alpha.theoremA" }],
                command: ["fake-lean-a"],
              },
              {
                id: "lean-beta",
                kind: "lean-olean",
                anchors: [{ file: "lean/Main.lean", symbol: "Beta.theoremB" }],
                command: ["fake-lean-b"],
              },
            ],
          };
          const leanRan: Array<string> = [];
          const leanRes = yield* runSeamRunner({
            cwd: leanWs,
            manifest: leanManifest,
            changedFiles: ["lean/SubB.lean"],
            noCache: true,
            executor: ({ seam }) =>
              Effect.sync(() => {
                leanRan.push(seam.id);
                return {
                  exitCode: 0,
                  timedOut: false,
                  elapsedMs: 1,
                  output: "ok",
                };
              }),
          });
          assert.isTrue(leanRes.ok);
          assert.deepStrictEqual(leanRes.scope.selectedSeams, ["lean-beta"]);
          assert.deepStrictEqual(leanRan, ["lean-beta"]);

          const cmdWs = fs.mkdtempSync(path.join(dir, "flags-argv-"));
          const cmdCache = path.join(cmdWs, ".cache");
          putFile(cmdWs)("src/check.ts", "export const ok = true;\n");
          const makeCmdManifest = (
            flags: ReadonlyArray<string>,
            command: readonly [string, ...Array<string>]
          ): C.SeamRunnerManifest => ({
            schemaVersion: C.SEAM_RUNNER_SCHEMA_VERSION,
            seams: [
              {
                id: "seam-cmd",
                kind: "wasm",
                anchors: [{ file: "src/check.ts", symbol: "ok" }],
                command,
                artifacts: [{ relPath: "out/cmd.wasm", kind: "wasm" }],
                cache: {
                  toolchain: { node: "22" },
                  flags,
                },
              },
            ],
          });
          let cmdCalls = 0;
          const cmdExec: SeamCommandExecutor = ({ cwd }) =>
            Effect.sync(() => {
              cmdCalls += 1;
              writeBytes(cwd, "out/cmd.wasm", VALID_WASM);
              return {
                exitCode: 0,
                timedOut: false,
                elapsedMs: 1,
                output: "ok",
              };
            });

          const cmdA = yield* runSeamRunner({
            cwd: cmdWs,
            manifest: makeCmdManifest([], ["node", "check.js"]),
            cacheDir: cmdCache,
            executor: cmdExec,
          });
          assert.isTrue(cmdA.ok);
          assert.strictEqual(cmdCalls, 1);
          assert.strictEqual(cmdA.seams[0]?.status, "passed");

          fs.rmSync(path.join(cmdWs, "out"), { recursive: true, force: true });
          const cmdB = yield* runSeamRunner({
            cwd: cmdWs,
            manifest: makeCmdManifest(["node"], ["check.js"]),
            cacheDir: cmdCache,
            executor: cmdExec,
          });
          assert.isTrue(cmdB.ok);
          assert.strictEqual(cmdCalls, 2);
          assert.strictEqual(cmdB.seams[0]?.status, "passed");
          assert.strictEqual(cmdB.seams[0]?.cacheStatus, "miss");
          assert.notStrictEqual(
            cmdB.seams[0]?.cacheKey,
            cmdA.seams[0]?.cacheKey
          );
        })
      ).pipe(Effect.provide(NodeServices.layer)),
    30_000
  );
});
