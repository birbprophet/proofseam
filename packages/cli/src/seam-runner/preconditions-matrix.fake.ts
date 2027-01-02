import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { putFile, withConsumer } from "../consumer-harness.fake.ts";
import { checkBuildPreconditions } from "../seam-preconditions.ts";
import { runSeamRunner } from "../seam-runner.ts";
import {
  VALID_ELF,
  VALID_OLEAN,
  VALID_WASM,
  writeBytes,
} from "./fixtures.fake.ts";

export const testPreconditionsMatrix = () =>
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
              writeBytes({
                root: ws,
                rel: "bin/kernel.wasm",
                bytes: VALID_WASM,
              });
              precondition = {
                id: "wasm-bin",
                path: "bin/kernel.wasm",
                kind: "wasm",
                sha256: C.sha256Digest(VALID_WASM),
                minBytes: 8,
              };
            } else if (tc === "ok-native") {
              writeBytes({
                root: ws,
                rel: "bin/kcheck",
                bytes: VALID_ELF,
                mode: 0o755,
              });
              precondition = {
                id: "native-bin",
                path: "bin/kcheck",
                kind: "native",
              };
            } else if (tc === "ok-olean") {
              writeBytes({
                root: ws,
                rel: "lean/Mod.olean",
                bytes: VALID_OLEAN,
              });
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
              const real = writeBytes({
                root: ws,
                rel: "bin/real.wasm",
                bytes: VALID_WASM,
              });
              fs.symlinkSync(real, path.join(ws, "bin/link.wasm"));
              precondition = {
                id: "link-wasm",
                path: "bin/link.wasm",
                kind: "wasm",
              };
            } else if (tc === "too-small") {
              expectStatus = "too-small";
              writeBytes({
                root: ws,
                rel: "bin/tiny.wasm",
                bytes: VALID_WASM,
              });
              precondition = {
                id: "tiny-wasm",
                path: "bin/tiny.wasm",
                kind: "wasm",
                minBytes: 64,
              };
            } else if (tc === "not-executable") {
              expectStatus = "not-executable";
              writeBytes({
                root: ws,
                rel: "bin/kcheck",
                bytes: VALID_ELF,
                mode: 0o644,
              });
              precondition = {
                id: "noexec-bin",
                path: "bin/kcheck",
                kind: "native",
              };
            } else if (tc === "invalid-wasm-header") {
              expectStatus = "invalid-wasm-header";
              writeBytes({
                root: ws,
                rel: "bin/bad.wasm",
                bytes: new Uint8Array([1, 2, 3, 4, 5, 6, 7, 8]),
              });
              precondition = {
                id: "bad-wasm",
                path: "bin/bad.wasm",
                kind: "wasm",
              };
            } else if (tc === "invalid-olean-header") {
              expectStatus = "invalid-olean-header";
              writeBytes({
                root: ws,
                rel: "lean/bad.olean",
                bytes: new Uint8Array([1, 2, 3, 4, 5, 6]),
              });
              precondition = {
                id: "bad-olean",
                path: "lean/bad.olean",
                kind: "olean",
              };
            } else if (tc === "invalid-native-header") {
              expectStatus = "invalid-native-header";
              writeBytes({
                root: ws,
                rel: "bin/bad-native",
                bytes: new Uint8Array([9, 9, 9, 9, 9]),
                mode: 0o755,
              });
              precondition = {
                id: "bad-native",
                path: "bin/bad-native",
                kind: "native",
              };
            } else {
              expectStatus = "digest-mismatch";
              writeBytes({
                root: ws,
                rel: "bin/kernel.wasm",
                bytes: VALID_WASM,
              });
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
  ).pipe(Effect.provide(NodeServices.layer));
