import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import {
  diffTrace,
  diffTraceDetailed,
  formatTraceDiffMarkdown,
  formatTraceDiffText,
} from "@proofseam/core/realize";
import { runCli as runRealizeCli } from "@proofseam/core/realize/cli";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { baseOpts } from "./fixtures.fake.ts";

export const registerCliAndDiffTests = () => {
  it.live(
    "realize CLI trace-diff --require-state-revisit and trace-audit enforce coverage end-to-end",
    () =>
      Effect.gen(function* () {
        const dir = fs.mkdtempSync(
          path.join(fs.realpathSync(os.tmpdir()), "ps-trace-revisit-")
        );
        try {
          const write = (rel: string, content: string) => {
            const full = path.join(dir, rel);
            fs.writeFileSync(full, content, "utf8");
            return full;
          };
          write("ref.ts", "export const step = (x: number) => x;\n");
          write("port.ts", "export const step = (x: number) => x;\n");
          write(
            "forward.jsonl",
            '{"tick":0,"state":{"x":0}}\n{"tick":1,"state":{"x":1}}\n{"tick":2,"state":{"x":2}}\n'
          );
          write(
            "revisit.jsonl",
            '{"tick":0,"state":{"x":0}}\n{"tick":1,"state":{"x":1}}\n{"tick":2,"state":{"x":0}}\n'
          );
          const fwdRes = yield* runRealizeCli([
            "trace-diff",
            "--cwd",
            dir,
            "--seam",
            "ball",
            "--ref-trace",
            "forward.jsonl",
            "--port-trace",
            "forward.jsonl",
            "--ref-entry",
            "ref.ts",
            "--port-entry",
            "port.ts",
            "--min-ticks",
            "3",
            "--require-state-revisit",
            "--out-receipt",
            "fwd.receipt.json",
            "--json",
          ]);
          assert.strictEqual(fwdRes.exitCode, 1);
          assert.strictEqual(fwdRes.traceDiff?.verdict, "diverged");

          const legacyRes = yield* runRealizeCli([
            "trace-diff",
            "--cwd",
            dir,
            "--seam",
            "ball",
            "--ref-trace",
            "forward.jsonl",
            "--port-trace",
            "forward.jsonl",
            "--ref-entry",
            "ref.ts",
            "--port-entry",
            "port.ts",
            "--min-ticks",
            "3",
            "--out-receipt",
            "legacy.receipt.json",
            "--json",
          ]);
          assert.strictEqual(legacyRes.exitCode, 0);
          assert.strictEqual(legacyRes.traceDiff?.verdict, "equivalent");
          assert.isUndefined(legacyRes.traceDiff?.coverage);

          const revRes = yield* runRealizeCli([
            "trace-diff",
            "--cwd",
            dir,
            "--seam",
            "ball",
            "--ref-trace",
            "revisit.jsonl",
            "--port-trace",
            "revisit.jsonl",
            "--ref-entry",
            "ref.ts",
            "--port-entry",
            "port.ts",
            "--min-ticks",
            "3",
            "--require-state-revisit",
            "--out-receipt",
            "rev.receipt.json",
            "--json",
          ]);
          assert.strictEqual(revRes.exitCode, 0);
          assert.strictEqual(revRes.traceDiff?.verdict, "equivalent");
          assert.isTrue(revRes.traceDiff?.coverage?.stateRevisited);

          write(
            "manifest-revisit.json",
            JSON.stringify({
              schemaVersion: C.TRACE_SEAMS_SCHEMA_VERSION,
              coverage: { requireStateRevisit: true },
              seams: [
                {
                  seamId: "ball",
                  referenceEntrypoint: "ref.ts",
                  portEntrypoint: "port.ts",
                  minTicks: 3,
                  tolerance: { mode: "exact" },
                },
              ],
            })
          );
          const auditPass = yield* runRealizeCli([
            "trace-audit",
            "--cwd",
            dir,
            "--manifest",
            "manifest-revisit.json",
            "rev.receipt.json",
            "--json",
          ]);
          assert.strictEqual(auditPass.exitCode, 0);
          assert.isTrue(auditPass.traceAudit?.ok);

          const auditRefuseLegacy = yield* runRealizeCli([
            "trace-audit",
            "--cwd",
            dir,
            "--manifest",
            "manifest-revisit.json",
            "legacy.receipt.json",
            "--json",
          ]);
          assert.strictEqual(auditRefuseLegacy.exitCode, 1);
          assert.isDefined(auditRefuseLegacy.traceAudit);
          assert.isFalse(auditRefuseLegacy.traceAudit.ok);
          assert.strictEqual(
            auditRefuseLegacy.traceAudit.refusals[0]?.reason,
            "missing-state-revisit"
          );

          write(
            "manifest-dup.json",
            '{"schemaVersion":"proofseam.trace-seams.v1","seams":[],"seams":[]}'
          );
          const dupRes = yield* Effect.result(
            runRealizeCli([
              "trace-audit",
              "--cwd",
              dir,
              "--manifest",
              "manifest-dup.json",
              "--json",
            ])
          );
          assert.isTrue(Result.isFailure(dupRes));
        } finally {
          fs.rmSync(dir, { recursive: true, force: true });
        }
      })
  );

  it.live(
    "trace-diff enforces coverage.requireStateRevisit while remaining backwards-compatible when omitted or false",
    () =>
      Effect.gen(function* () {
        const patterns = [
          "forwardOnly",
          "revisitFrame0",
          "revisitMidCycle",
          "revisitKeyOrderPermuted",
        ] as const;
        const seen = new Set<(typeof patterns)[number]>();
        const verdict = yield* checkTape({
          seed: 0x563_1001,
          runs: 80,
          gen: (t) => ({
            pattern: t.pick(patterns) ?? "forwardOnly",
            policyMode: t.pick(["omitted", "false", "true"] as const) ?? "true",
            len: t.int(3, 6),
            baseVal: t.int(0, 50),
          }),
          prop: ({ pattern, policyMode, len, baseVal }) =>
            Effect.sync(() => {
              seen.add(pattern);
              const steps: Array<{
                readonly tick: number;
                readonly state: { readonly a: number; readonly b: number };
              }> = [];
              for (let i = 0; i < len; i += 1) {
                let state = {
                  a: baseVal + i,
                  b: (baseVal + i) * 2,
                };
                if (pattern === "revisitFrame0" && i === len - 1) {
                  state = { a: baseVal, b: baseVal * 2 };
                } else if (pattern === "revisitMidCycle" && i === len - 1) {
                  state = { a: baseVal + 1, b: (baseVal + 1) * 2 };
                } else if (
                  pattern === "revisitKeyOrderPermuted" &&
                  i === len - 1
                ) {
                  state = { b: baseVal * 2, a: baseVal };
                }
                steps.push({ tick: i, state });
              }
              const coverage =
                policyMode === "omitted"
                  ? undefined
                  : { requireStateRevisit: policyMode === "true" };
              const outcome = diffTraceDetailed(steps, steps, {
                ...baseOpts,
                expectedMinTicks: len,
                ...(coverage === undefined ? {} : { coverage }),
              });
              const { receipt } = outcome;
              assert.strictEqual(
                C.computeTraceDiffReceiptDigest(receipt),
                receipt.receiptDigest
              );
              if (policyMode !== "true") {
                assert.strictEqual(receipt.verdict, "equivalent");
                assert.isUndefined(receipt.coverage);
                assert.isTrue(
                  Result.isSuccess(C.decodeTraceDiffReceipt(receipt))
                );
                return;
              }
              assert.isDefined(receipt.coverage);
              assert.isTrue(receipt.coverage.requireStateRevisit);
              assert.strictEqual(
                receipt.coverage.uniqueStates + receipt.coverage.revisitCount,
                receipt.ticksChecked
              );
              if (pattern === "forwardOnly") {
                assert.strictEqual(receipt.verdict, "diverged");
                assert.isFalse(receipt.coverage.stateRevisited);
                assert.strictEqual(receipt.coverage.revisitCount, 0);
                assert.strictEqual(receipt.coverage.uniqueStates, len);
                assert.isUndefined(receipt.coverage.firstSeenTick);
                assert.isUndefined(receipt.coverage.firstRevisitTick);
                assert.isUndefined(receipt.coverage.revisitedStateDigest);
                assert.isNotNull(receipt.firstDivergence);
                assert.strictEqual(
                  receipt.firstDivergence.fieldPath,
                  "$coverage.requireStateRevisit"
                );
                assert.isNotNull(outcome.vector);
              } else {
                assert.strictEqual(receipt.verdict, "equivalent");
                assert.isTrue(receipt.coverage.stateRevisited);
                assert.strictEqual(receipt.coverage.revisitCount, 1);
                assert.strictEqual(receipt.coverage.uniqueStates, len - 1);
                assert.strictEqual(
                  receipt.coverage.firstSeenTick,
                  pattern === "revisitMidCycle" ? 1 : 0
                );
                assert.strictEqual(receipt.coverage.firstRevisitTick, len - 1);
                assert.isDefined(receipt.coverage.revisitedStateDigest);
                assert.isNull(outcome.vector);
                assert.include(
                  formatTraceDiffText(receipt),
                  "stateRevisited=true"
                );
                assert.include(
                  formatTraceDiffMarkdown(receipt),
                  "State revisit:"
                );
              }
              if (pattern === "revisitKeyOrderPermuted") {
                const canonSteps = A.map(steps, (s, idx) =>
                  idx === len - 1
                    ? { tick: s.tick, state: { a: baseVal, b: baseVal * 2 } }
                    : s
                );
                const canonReceipt = diffTrace(canonSteps, canonSteps, {
                  ...baseOpts,
                  expectedMinTicks: len,
                  coverage: { requireStateRevisit: true },
                });
                assert.strictEqual(
                  receipt.coverage.revisitedStateDigest,
                  canonReceipt.coverage?.revisitedStateDigest
                );
                assert.strictEqual(
                  receipt.receiptDigest,
                  canonReceipt.receiptDigest
                );
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.sameMembers([...seen], [...patterns]);
      })
  );
};
