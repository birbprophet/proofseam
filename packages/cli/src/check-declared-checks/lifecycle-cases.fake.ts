import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import { runCli as runRealizeCli } from "@proofseam/core/realize/cli";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { putFile, withConsumer } from "../consumer-harness.fake.ts";
import { renderCheck, runCli } from "../index.ts";
import { readUtf8, setupValidRepo } from "./fixtures.fake.ts";

export const runRealizeAcceptsDeclaredChecks = () =>
  withConsumer((dir) =>
    Effect.gen(function* () {
      setupValidRepo(dir);
      putFile(dir)(
        "rust/seam/Cargo.toml",
        '[package]\nname = "seam"\nversion = "0.1.0"\nedition = "2021"\n'
      );
      putFile(dir)(
        "rust/seam/src/lib.rs",
        "#![no_std]\n#![forbid(unsafe_code)]\n\npub fn step(x: u32) -> u32 {\n    x\n}\n"
      );
      putFile(dir)(
        "proofseam.json",
        JSON.stringify({
          version: 1,
          mode: "gate",
          realize: { crates: [{ path: "rust/seam" }] },
          gates: [{ kind: "boundary", input: ".proofseam/boundary.json" }],
          contractLocks: [
            {
              manifest: ".github/contract-lock.json",
              baseManifest: ".proofseam/base-lock.json",
            },
          ],
          traceChecks: {
            diffs: [
              {
                seam: "pool",
                refTrace: "traces/ref.jsonl",
                portTrace: "traces/port.jsonl",
                refEntry: "src/pool.ts",
                portEntry: "src/app.ts",
                outReceipt: ".proofseam/pool.json",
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
      const res = yield* runRealizeCli(["audit", "--cwd", dir]);
      assert.strictEqual(res.exitCode, 0, res.output);
      assert.isTrue(res.audit?.ok);
    })
  ).pipe(Effect.provide(NodeServices.layer));

export const runCheckEndToEnd = () =>
  withConsumer((dir) =>
    Effect.gen(function* () {
      setupValidRepo(dir);
      putFile(dir)(
        "proofseam.json",
        JSON.stringify({ version: 1, mode: "gate" })
      );
      const emptyRes = yield* runCli(["check", "--cwd", dir, "--json"]);
      assert.strictEqual(emptyRes.exitCode, 2);
      assert.isUndefined(emptyRes.check?.checks);

      putFile(dir)(
        "proofseam.json",
        JSON.stringify({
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
            diffs: [
              {
                seam: "pool",
                refTrace: "traces/ref.jsonl",
                portTrace: "traces/port.jsonl",
                refEntry: "src/pool.ts",
                portEntry: "src/app.ts",
                outReceipt: ".proofseam/pool.json",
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
      const res = yield* runCli([
        "check",
        "--cwd",
        dir,
        "--audit-timeout-ms",
        "5000",
        "--json",
      ]);
      assert.strictEqual(res.exitCode, 0, res.output);
      const checkReport = res.check;
      assert.isDefined(checkReport);
      assert.isTrue(checkReport.ok);
      const checks = checkReport.checks ?? [];
      assert.strictEqual(checks.length, 4);
      assert.deepStrictEqual(
        Arr.map(checks, (c) => c.kind),
        ["gate:boundary", "contract-lock", "trace-diff", "trace-audit"]
      );
      assert.isTrue(Arr.every(checks, (c) => c.ok));
      const rendered = renderCheck(checkReport);
      assert.include(
        rendered,
        "gate:boundary (.proofseam/boundary.json): PASS"
      );
      assert.include(rendered, "trace-audit (formal/trace-seams.json): PASS");
    })
  ).pipe(Effect.provide(NodeServices.layer));

export const runAuditTimeoutPropagation = () =>
  withConsumer((dir) =>
    Effect.gen(function* () {
      setupValidRepo(dir);
      putFile(dir)(
        "proofseam.json",
        JSON.stringify({
          version: 1,
          mode: "gate",
          gates: [{ kind: "boundary", input: ".proofseam/boundary.json" }],
          traceChecks: {
            diffs: [
              {
                seam: "slow",
                refCmd: `${JSON.stringify(process.execPath)} -e "setTimeout(()=>{},5000)"`,
                portTrace: "traces/port.jsonl",
              },
            ],
          },
        })
      );
      const res = yield* runCli([
        "check",
        "--cwd",
        dir,
        "--audit-timeout-ms",
        "50",
        "--json",
      ]);
      assert.strictEqual(res.exitCode, 2, res.output);
      const checks = res.check?.checks ?? [];
      assert.strictEqual(checks.length, 2);
      const [firstCheck, secondCheck] = checks;
      assert.isDefined(firstCheck);
      assert.isDefined(secondCheck);
      assert.isTrue(firstCheck.ok);
      assert.isFalse(secondCheck.ok);
      assert.isTrue(
        Str.includes("timed out")(secondCheck.summary) ||
          Str.includes("TIMEOUT")(secondCheck.summary),
        secondCheck.summary
      );
    })
  ).pipe(Effect.provide(NodeServices.layer));

export const runRejectsFlagLikeTraceArgs = () =>
  withConsumer((dir) =>
    Effect.gen(function* () {
      setupValidRepo(dir);
      const badConfigs: ReadonlyArray<readonly [string, unknown]> = [
        [
          "seam-help",
          {
            version: 1,
            traceChecks: {
              diffs: [
                {
                  seam: "--help",
                  refTrace: "traces/ref.jsonl",
                  portTrace: "traces/port.jsonl",
                },
              ],
            },
          },
        ],
        [
          "receipt-help",
          {
            version: 1,
            traceChecks: {
              audits: [
                {
                  manifest: "formal/trace-seams.json",
                  receipts: ["--help"],
                },
              ],
            },
          },
        ],
        [
          "receipt-empty",
          {
            version: 1,
            traceChecks: {
              audits: [
                {
                  manifest: "formal/trace-seams.json",
                  receipts: [],
                },
              ],
            },
          },
        ],
      ];
      for (const [label, cfg] of badConfigs) {
        putFile(dir)("proofseam.json", JSON.stringify(cfg));
        const res = yield* Effect.result(
          runCli(["check", "--cwd", dir, "--json"])
        );
        if (Result.isFailure(res)) {
          assert.strictEqual(
            res.failure.code,
            "config",
            `${label}: ${res.failure.message}`
          );
        } else {
          assert.notStrictEqual(
            res.success.exitCode,
            0,
            `${label}: ${res.success.output}`
          );
          assert.isTrue(
            res.success.check === undefined || !res.success.check.ok,
            `${label}: check unexpectedly passed`
          );
        }
      }
    })
  ).pipe(Effect.provide(NodeServices.layer));

export const runRefusesStaleReceipts = () =>
  withConsumer((dir) =>
    Effect.gen(function* () {
      setupValidRepo(dir);
      putFile(dir)(
        "formal/trace-seams-indep.json",
        JSON.stringify({
          schemaVersion: C.TRACE_SEAMS_SCHEMA_VERSION,
          seams: [
            {
              seamId: "indep",
              referenceEntrypoint: "src/pool.ts",
              portEntrypoint: "src/app.ts",
              minTicks: 2,
              tolerance: { mode: "exact" },
            },
          ],
        })
      );
      putFile(dir)(
        "proofseam.json",
        JSON.stringify({
          version: 1,
          mode: "gate",
          gates: [{ kind: "boundary", input: ".proofseam/boundary.json" }],
          traceChecks: {
            diffs: [
              {
                seam: "pool",
                refTrace: "traces/ref.jsonl",
                portTrace: "traces/port.jsonl",
                refEntry: "src/pool.ts",
                portEntry: "src/app.ts",
                outReceipt: ".proofseam/pool.json",
              },
              {
                seam: "indep",
                refTrace: "traces/port.jsonl",
                portTrace: "traces/port.jsonl",
                refEntry: "src/pool.ts",
                portEntry: "src/app.ts",
                outReceipt: ".proofseam/indep.json",
              },
            ],
            audits: [
              {
                manifest: "formal/trace-seams.json",
                receipts: [".proofseam/pool.json"],
              },
              {
                manifest: "formal/trace-seams-indep.json",
                receipts: [".proofseam/indep.json"],
              },
            ],
          },
        })
      );
      const first = yield* runCli(["check", "--cwd", dir, "--json"]);
      assert.strictEqual(first.exitCode, 0, first.output);
      assert.isTrue(first.check?.ok);
      const receiptPath = path.join(dir, ".proofseam/pool.json");
      assert.isTrue(fs.existsSync(receiptPath));
      const priorReceipt = readUtf8(receiptPath);

      putFile(dir)("traces/ref.jsonl", "not-valid-jsonl\n");
      const second = yield* runCli(["check", "--cwd", dir, "--json"]);
      assert.strictEqual(second.exitCode, 2, second.output);
      assert.strictEqual(readUtf8(receiptPath), priorReceipt);
      assert.isDefined(second.check);
      assert.isFalse(second.check.ok);
      const checks = second.check.checks ?? [];
      const byKey = (kind: string, id: string) =>
        Arr.findFirst(checks, (c) => c.kind === kind && c.id === id);

      const boundary = byKey("gate:boundary", ".proofseam/boundary.json");
      assert.isTrue(boundary._tag === "Some" && boundary.value.ok);

      const poolDiff = byKey("trace-diff", "pool");
      assert.isTrue(poolDiff._tag === "Some" && !poolDiff.value.ok);

      const poolAudit = byKey("trace-audit", "formal/trace-seams.json");
      assert.isTrue(poolAudit._tag === "Some" && !poolAudit.value.ok);
      if (poolAudit._tag === "Some") {
        assert.include(
          poolAudit.value.summary,
          "stale receipt: producer trace-diff failed for .proofseam/pool.json"
        );
      }

      const indepDiff = byKey("trace-diff", "indep");
      assert.isTrue(indepDiff._tag === "Some" && indepDiff.value.ok);

      const indepAudit = byKey("trace-audit", "formal/trace-seams-indep.json");
      assert.isTrue(indepAudit._tag === "Some" && indepAudit.value.ok);
    })
  ).pipe(Effect.provide(NodeServices.layer));

export const runRefusesHardLinkedStaleReceipts = () =>
  withConsumer((dir) =>
    Effect.gen(function* () {
      setupValidRepo(dir);
      const makeConfig = (auditReceipt: string) =>
        JSON.stringify({
          version: 1,
          mode: "gate",
          gates: [{ kind: "boundary", input: ".proofseam/boundary.json" }],
          traceChecks: {
            diffs: [
              {
                seam: "pool",
                refTrace: "traces/ref.jsonl",
                portTrace: "traces/port.jsonl",
                refEntry: "src/pool.ts",
                portEntry: "src/app.ts",
                outReceipt: ".proofseam/pool.json",
              },
            ],
            audits: [
              {
                manifest: "formal/trace-seams.json",
                receipts: [auditReceipt],
              },
            ],
          },
        });
      putFile(dir)("proofseam.json", makeConfig(".proofseam/pool.json"));
      const first = yield* runCli(["check", "--cwd", dir, "--json"]);
      assert.strictEqual(first.exitCode, 0, first.output);
      assert.isTrue(first.check?.ok);
      const receiptPath = path.join(dir, ".proofseam/pool.json");
      const aliasPath = path.join(dir, ".proofseam/pool-alias.json");
      assert.isTrue(fs.existsSync(receiptPath));
      const priorReceipt = readUtf8(receiptPath);
      fs.linkSync(receiptPath, aliasPath);

      putFile(dir)("proofseam.json", makeConfig(".proofseam/pool-alias.json"));
      putFile(dir)("traces/ref.jsonl", "not-valid-jsonl\n");

      const second = yield* runCli(["check", "--cwd", dir, "--json"]);
      assert.strictEqual(second.exitCode, 2, second.output);
      assert.strictEqual(readUtf8(aliasPath), priorReceipt);
      assert.isDefined(second.check);
      assert.isFalse(second.check.ok);
      const checks = second.check.checks ?? [];
      const byKey = (kind: string, id: string) =>
        Arr.findFirst(checks, (c) => c.kind === kind && c.id === id);

      const boundary = byKey("gate:boundary", ".proofseam/boundary.json");
      assert.isTrue(boundary._tag === "Some" && boundary.value.ok);

      const poolDiff = byKey("trace-diff", "pool");
      assert.isTrue(poolDiff._tag === "Some" && !poolDiff.value.ok);

      const poolAudit = byKey("trace-audit", "formal/trace-seams.json");
      assert.isTrue(poolAudit._tag === "Some" && !poolAudit.value.ok);
      if (poolAudit._tag === "Some") {
        assert.include(
          poolAudit.value.summary,
          "stale receipt: producer trace-diff failed for .proofseam/pool-alias.json"
        );
      }
    })
  ).pipe(Effect.provide(NodeServices.layer));
