import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { putFile, withConsumer } from "../consumer-harness.fake.ts";
import {
  lookupAndRestoreSeamArtifacts,
  storeSeamArtifacts,
} from "../seam-artifact-cache.ts";
import type { SeamCommandExecutor } from "../seam-runner-exec.ts";
import { runSeamRunner } from "../seam-runner.ts";
import { VALID_OLEAN, VALID_WASM, writeBytes } from "./fixtures.fake.ts";

export const testCacheCorruption = () =>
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
            putFile(ws)("src/math.ts", "export function f() { return 1; }\n");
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
                writeBytes({
                  root: cwd,
                  rel: "build/mod.wasm",
                  bytes: VALID_WASM,
                });
                writeBytes({
                  root: cwd,
                  rel: "build/Mod.olean",
                  bytes: VALID_OLEAN,
                });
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
              new Uint8Array(fs.readFileSync(path.join(ws, "build/mod.wasm"))),
              VALID_WASM,
              mode
            );
            assert.deepStrictEqual(
              new Uint8Array(fs.readFileSync(path.join(ws, "build/Mod.olean"))),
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
            const entryPath = path.join(cacheDir, "entries", `${keyHex}.json`);
            const wasmBlobHex = Str.slice("sha256:".length)(
              C.sha256Digest(VALID_WASM)
            );
            const wasmBlobPath = path.join(cacheDir, "blobs", wasmBlobHex);
            const oleanBlobHex = Str.slice("sha256:".length)(
              C.sha256Digest(VALID_OLEAN)
            );
            const oleanBlobPath = path.join(cacheDir, "blobs", oleanBlobHex);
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
      writeBytes({
        root: ws2,
        rel: "bad.wasm",
        bytes: new Uint8Array([1, 2, 3, 4]),
      });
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
  ).pipe(Effect.provide(NodeServices.layer));
