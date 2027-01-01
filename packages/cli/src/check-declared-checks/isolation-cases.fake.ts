import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import { putFile, withConsumer } from "../consumer-harness.fake.ts";
import { runCli } from "../index.ts";
import {
  setupValidRepo,
  TRACE_DIVERGED,
  TRACE_REF,
  WF_YAML,
} from "./fixtures.fake.ts";

const FAIL_MODES = [
  "missing-boundary",
  "refused-boundary",
  "escape-boundary-cwd",
  "symlink-boundary",
  "missing-lock",
  "refused-lock",
  "missing-trace-ref",
  "symlink-trace-ref",
  "symlink-trace-out",
  "diverged-trace",
  "missing-audit-manifest",
  "symlink-audit-receipt",
  "escape-audit-entry",
  "refused-audit",
] as const;

export const runDeclaredChecksIsolation = () =>
  withConsumer((root) =>
    Effect.gen(function* () {
      const outside = fs.mkdtempSync(path.join(root, "outside-"));
      putFile(outside)("secret.json", "{}");
      putFile(outside)("secret.jsonl", TRACE_REF);
      const verdict = yield* exhaustive({
        axes: { mode: FAIL_MODES },
        prop: ({ mode }) =>
          Effect.gen(function* () {
            const dir = fs.mkdtempSync(path.join(root, `case-${mode}-`));
            const fx = setupValidRepo(dir);
            assert.isDefined(fx);
            const traceDiffs = [
              {
                seam: "pool",
                refTrace: "traces/ref.jsonl",
                portTrace: "traces/port.jsonl",
                refEntry: "src/pool.ts",
                portEntry: "src/app.ts",
                outReceipt: ".proofseam/pool.json",
              },
            ];
            const config = {
              version: 1,
              mode: "gate",
              gates: [{ kind: "boundary", input: ".proofseam/boundary.json" }],
              contractLocks: [
                {
                  manifest: ".github/contract-lock.json",
                  baseManifest: ".proofseam/base-lock.json",
                },
              ],
              traceChecks: {
                diffs: traceDiffs,
                audits: [
                  {
                    manifest: "formal/trace-seams.json",
                    receipts: [".proofseam/pool.json"],
                  },
                ],
              },
            };
            putFile(dir)("proofseam.json", JSON.stringify(config));
            let expectedKind: string = "gate:boundary";
            let otherMustPass: ReadonlyArray<string> = [
              "contract-lock",
              "trace-diff",
              "trace-audit",
            ];
            switch (mode) {
              case "missing-boundary":
                fs.rmSync(path.join(dir, ".proofseam/boundary.json"));
                break;
              case "refused-boundary":
                putFile(dir)(
                  "src/pure.ts",
                  "export const now = () => Date.now();\n"
                );
                break;
              case "escape-boundary-cwd": {
                putFile(root)(
                  "src/pure.ts",
                  "export const add = (a: number, b: number) => a + b;\n"
                );
                putFile(dir)(
                  ".proofseam/boundary.json",
                  JSON.stringify({
                    cwd: "..",
                    roots: ["src/pure.ts"],
                    seamDependencies: Rec.fromEntries([["require", true]]),
                  })
                );
                break;
              }
              case "symlink-boundary":
                fs.rmSync(path.join(dir, ".proofseam/boundary.json"));
                fs.symlinkSync(
                  path.join(outside, "secret.json"),
                  path.join(dir, ".proofseam/boundary.json")
                );
                break;
              case "missing-lock":
                expectedKind = "contract-lock";
                otherMustPass = ["gate:boundary", "trace-diff", "trace-audit"];
                fs.rmSync(path.join(dir, ".github/contract-lock.json"));
                break;
              case "refused-lock":
                expectedKind = "contract-lock";
                otherMustPass = ["gate:boundary", "trace-diff", "trace-audit"];
                putFile(dir)(
                  ".github/workflows/ci.yml",
                  Str.replace("contents: read", "contents: write")(WF_YAML)
                );
                break;
              case "missing-trace-ref":
                expectedKind = "trace-diff";
                otherMustPass = ["gate:boundary", "contract-lock"];
                fs.rmSync(path.join(dir, "traces/ref.jsonl"));
                break;
              case "symlink-trace-ref":
                expectedKind = "trace-diff";
                otherMustPass = ["gate:boundary", "contract-lock"];
                fs.rmSync(path.join(dir, "traces/ref.jsonl"));
                fs.symlinkSync(
                  path.join(outside, "secret.jsonl"),
                  path.join(dir, "traces/ref.jsonl")
                );
                break;
              case "symlink-trace-out":
                expectedKind = "trace-diff";
                otherMustPass = ["gate:boundary", "contract-lock"];
                fs.mkdirSync(path.join(dir, "out"));
                fs.rmSync(path.join(dir, "out"), {
                  recursive: true,
                  force: true,
                });
                fs.symlinkSync(outside, path.join(dir, "out"));
                putFile(dir)(
                  "proofseam.json",
                  JSON.stringify({
                    ...config,
                    traceChecks: {
                      diffs: [
                        {
                          seam: "pool",
                          refTrace: "traces/ref.jsonl",
                          portTrace: "traces/port.jsonl",
                          outReceipt: "out/pool.json",
                        },
                      ],
                      audits: [
                        {
                          manifest: "formal/trace-seams.json",
                          receipts: [".proofseam/pool.json"],
                        },
                      ],
                    },
                  })
                );
                break;
              case "diverged-trace":
                expectedKind = "trace-diff";
                otherMustPass = ["gate:boundary", "contract-lock"];
                putFile(dir)("traces/port.jsonl", TRACE_DIVERGED);
                break;
              case "missing-audit-manifest":
                expectedKind = "trace-audit";
                otherMustPass = [
                  "gate:boundary",
                  "contract-lock",
                  "trace-diff",
                ];
                fs.rmSync(path.join(dir, "formal/trace-seams.json"));
                break;
              case "symlink-audit-receipt":
                expectedKind = "trace-audit";
                otherMustPass = [
                  "gate:boundary",
                  "contract-lock",
                  "trace-diff",
                ];
                fs.symlinkSync(
                  path.join(outside, "secret.json"),
                  path.join(dir, ".proofseam/linked-receipt.json")
                );
                putFile(dir)(
                  "proofseam.json",
                  JSON.stringify({
                    ...config,
                    traceChecks: {
                      diffs: traceDiffs,
                      audits: [
                        {
                          manifest: "formal/trace-seams.json",
                          receipts: [".proofseam/linked-receipt.json"],
                        },
                      ],
                    },
                  })
                );
                break;
              case "escape-audit-entry":
                expectedKind = "trace-audit";
                otherMustPass = [
                  "gate:boundary",
                  "contract-lock",
                  "trace-diff",
                ];
                putFile(dir)(
                  "formal/trace-seams.json",
                  JSON.stringify({
                    schemaVersion: C.TRACE_SEAMS_SCHEMA_VERSION,
                    seams: [
                      {
                        seamId: "pool",
                        referenceEntrypoint: "../outside.ts",
                        portEntrypoint: "src/app.ts",
                        minTicks: 1,
                        tolerance: { mode: "exact" },
                      },
                    ],
                  })
                );
                break;
              case "refused-audit":
                expectedKind = "trace-audit";
                otherMustPass = [
                  "gate:boundary",
                  "contract-lock",
                  "trace-diff",
                ];
                putFile(dir)(
                  "proofseam.json",
                  JSON.stringify({
                    ...config,
                    traceChecks: {
                      diffs: traceDiffs,
                      audits: [
                        {
                          manifest: "formal/trace-seams.json",
                        },
                      ],
                    },
                  })
                );
                break;
            }
            const res = yield* runCli(["check", "--cwd", dir, "--json"]);
            assert.strictEqual(res.exitCode, 2, `${mode}: ${res.output}`);
            assert.isDefined(res.check);
            assert.isFalse(res.check.ok, mode);
            const checks = res.check.checks ?? [];
            const hit = Arr.findFirst(checks, (c) => c.kind === expectedKind);
            assert.isTrue(
              hit._tag === "Some",
              `${mode}: missing ${expectedKind}`
            );
            if (hit._tag === "Some") {
              assert.isFalse(hit.value.ok, `${mode}: ${expectedKind} passed`);
              if (mode === "escape-boundary-cwd")
                assert.include(hit.value.summary, "escapes repo root");
              if (mode === "symlink-trace-out") {
                assert.include(hit.value.summary, "symlink");
                assert.isFalse(fs.existsSync(path.join(outside, "pool.json")));
              }
              if (mode === "escape-audit-entry")
                assert.include(hit.value.summary, "escapes repo root");
            }
            for (const k of otherMustPass) {
              const other = Arr.findFirst(checks, (c) => c.kind === k);
              assert.isTrue(other._tag === "Some", `${mode}: skipped ${k}`);
              if (other._tag === "Some")
                assert.isTrue(
                  other.value.ok,
                  `${mode}: ${k} failed: ${other.value.summary}`
                );
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
  ).pipe(Effect.provide(NodeServices.layer));
