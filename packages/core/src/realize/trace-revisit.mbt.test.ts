import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import {
  auditTraceSeamCoverage,
  decodeTraceCoveragePolicy,
  decodeTraceDiffReceiptWithCoverage,
  decodeTraceSeamCoverageManifest,
  diffTrace,
  diffTraceDetailed,
  diffTraceJsonl,
  formatTraceDiffMarkdown,
  formatTraceDiffText,
  hashEntrypointFile,
  parseTraceJsonl,
  type TraceCoverageEvidence,
  type TraceDiffReceiptWithCoverage,
  type TraceSeamAuditRefusal,
  TraceSeamCoverageManifest,
  type TraceSeamCoverageRequirement,
} from "@proofseam/core/realize";
import { runCli as runRealizeCli } from "@proofseam/core/realize/cli";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as O from "effect/Option";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { readEntrypoint } from "./trace-diff.ts";

const REF_DIGEST = C.sha256Digest("ref-entrypoint-v1");

const PORT_DIGEST = C.sha256Digest("port-entrypoint-v1");

const baseOpts = {
  seamId: "clonkers-replay",
  reference: { entrypoint: "ref.ts", digest: REF_DIGEST },
  port: { entrypoint: "port.ts", digest: PORT_DIGEST },
} as const;

const liveDigests = new Map<string, string>([
  ["ref.ts", REF_DIGEST],
  ["port.ts", PORT_DIGEST],
]);

const protoObj = (key: "__proto__" | "constructor" | "prototype"): unknown => {
  const out = { x: 1 };
  Object.defineProperty(out, key, {
    value: { bad: true },
    enumerable: true,
    configurable: true,
    writable: true,
  });
  return out;
};

it.live(
  "trace-audit enforces coverage.requireStateRevisit, rejects tampering, weakening, and prototype pollution with order-invariant refusals",
  () =>
    Effect.gen(function* () {
      const revisitSteps = [
        { tick: 0, state: { frame: 0, pos: 0 } },
        { tick: 1, state: { frame: 1, pos: 5 } },
        { tick: 2, state: { frame: 0, pos: 0 } },
      ];
      const forwardSteps = [
        { tick: 0, state: { frame: 0, pos: 0 } },
        { tick: 1, state: { frame: 1, pos: 5 } },
        { tick: 2, state: { frame: 2, pos: 10 } },
      ];
      const legacyReceipt = diffTrace(forwardSteps, forwardSteps, {
        ...baseOpts,
        expectedMinTicks: 3,
      });
      const revisitReceipt = diffTrace(revisitSteps, revisitSteps, {
        ...baseOpts,
        expectedMinTicks: 3,
        coverage: { requireStateRevisit: true },
      });
      const forwardRejectedReceipt = diffTrace(forwardSteps, forwardSteps, {
        ...baseOpts,
        expectedMinTicks: 3,
        coverage: { requireStateRevisit: true },
      });

      const reqLegacy: TraceSeamCoverageRequirement = {
        seamId: "clonkers-replay",
        referenceEntrypoint: "ref.ts",
        portEntrypoint: "port.ts",
        minTicks: 3,
        tolerance: { mode: "exact" },
      };
      const reqRevisit: TraceSeamCoverageRequirement = {
        ...reqLegacy,
        coverage: { requireStateRevisit: true },
      };

      const verdict = yield* exhaustive({
        axes: {
          scenario: [
            "legacyManifestLegacyReceipt",
            "legacyManifestRevisitReceipt",
            "revisitManifestRevisitReceipt",
            "revisitManifestLegacyReceipt",
            "revisitManifestForwardReceipt",
            "tamperedCoverage",
            "inconsistentSum",
            "inconsistentFlags",
            "inconsistentTickOrder",
            "missingWitnessFields",
            "forgedNoRequirePolicy",
          ],
        } as const,
        prop: ({ scenario }) =>
          Effect.sync(() => {
            const sealWith = (
              cov: TraceCoverageEvidence
            ): TraceDiffReceiptWithCoverage => {
              const { receiptDigest: _d, ...body } = revisitReceipt;
              return C.sealTraceDiffReceipt({
                ...body,
                coverage: cov,
              } as C.TraceDiffReceiptBody);
            };
            switch (scenario) {
              case "legacyManifestLegacyReceipt": {
                const rep = auditTraceSeamCoverage(
                  [reqLegacy],
                  [legacyReceipt],
                  liveDigests
                );
                assert.isTrue(rep.ok);
                return;
              }
              case "legacyManifestRevisitReceipt": {
                const rep = auditTraceSeamCoverage(
                  [reqLegacy],
                  [revisitReceipt],
                  liveDigests
                );
                assert.isTrue(rep.ok);
                return;
              }
              case "revisitManifestRevisitReceipt": {
                const rep = auditTraceSeamCoverage(
                  [reqRevisit],
                  [revisitReceipt],
                  liveDigests
                );
                assert.isTrue(rep.ok);
                return;
              }
              case "revisitManifestLegacyReceipt": {
                const rep = auditTraceSeamCoverage(
                  [reqRevisit],
                  [legacyReceipt],
                  liveDigests
                );
                assert.isFalse(rep.ok);
                assert.strictEqual(
                  rep.refusals[0]?.reason,
                  "missing-state-revisit"
                );
                return;
              }
              case "revisitManifestForwardReceipt": {
                const rep = auditTraceSeamCoverage(
                  [reqRevisit],
                  [forwardRejectedReceipt],
                  liveDigests
                );
                assert.isFalse(rep.ok);
                assert.isTrue(
                  A.some(
                    rep.refusals,
                    (r) => r.reason === "missing-state-revisit"
                  )
                );
                return;
              }
              case "tamperedCoverage": {
                const tampered = {
                  ...revisitReceipt,
                  coverage: {
                    ...revisitReceipt.coverage,
                    revisitCount: 2,
                  },
                };
                const rep = auditTraceSeamCoverage(
                  [reqRevisit],
                  [tampered],
                  liveDigests
                );
                assert.isFalse(rep.ok);
                assert.isTrue(
                  A.some(rep.refusals, (r) => r.reason === "tampered-digest")
                );
                return;
              }
              case "inconsistentSum": {
                const bad = sealWith({
                  requireStateRevisit: true,
                  stateRevisited: true,
                  uniqueStates: 3,
                  revisitCount: 1,
                  firstSeenTick: 0,
                  firstRevisitTick: 2,
                  revisitedStateDigest: C.sha256Digest("x"),
                });
                const rep = auditTraceSeamCoverage(
                  [reqRevisit],
                  [bad],
                  liveDigests
                );
                assert.isFalse(rep.ok);
                assert.isTrue(
                  A.some(
                    rep.refusals,
                    (r) => r.reason === "inconsistent-receipt"
                  )
                );
                return;
              }
              case "inconsistentFlags": {
                const bad = sealWith({
                  requireStateRevisit: true,
                  stateRevisited: false,
                  uniqueStates: 3,
                  revisitCount: 0,
                });
                const rep = auditTraceSeamCoverage(
                  [reqRevisit],
                  [bad],
                  liveDigests
                );
                assert.isFalse(rep.ok);
                assert.isTrue(
                  A.some(
                    rep.refusals,
                    (r) => r.reason === "inconsistent-receipt"
                  )
                );
                return;
              }
              case "inconsistentTickOrder": {
                const bad = sealWith({
                  requireStateRevisit: true,
                  stateRevisited: true,
                  uniqueStates: 2,
                  revisitCount: 1,
                  firstSeenTick: 2,
                  firstRevisitTick: 2,
                  revisitedStateDigest: C.sha256Digest("x"),
                });
                const rep = auditTraceSeamCoverage(
                  [reqRevisit],
                  [bad],
                  liveDigests
                );
                assert.isFalse(rep.ok);
                assert.isTrue(
                  A.some(
                    rep.refusals,
                    (r) => r.reason === "inconsistent-receipt"
                  )
                );
                return;
              }
              case "missingWitnessFields": {
                const bad = sealWith({
                  requireStateRevisit: true,
                  stateRevisited: true,
                  uniqueStates: 2,
                  revisitCount: 1,
                });
                const rep = auditTraceSeamCoverage(
                  [reqRevisit],
                  [bad],
                  liveDigests
                );
                assert.isFalse(rep.ok);
                assert.isTrue(
                  A.some(
                    rep.refusals,
                    (r) => r.reason === "inconsistent-receipt"
                  )
                );
                return;
              }
              case "forgedNoRequirePolicy": {
                const bad = sealWith({
                  requireStateRevisit: false,
                  stateRevisited: true,
                  uniqueStates: 2,
                  revisitCount: 1,
                  firstSeenTick: 0,
                  firstRevisitTick: 2,
                  revisitedStateDigest: C.sha256Digest("x"),
                });
                const rep = auditTraceSeamCoverage(
                  [reqRevisit],
                  [bad],
                  liveDigests
                );
                assert.isFalse(rep.ok);
                assert.isTrue(
                  A.some(
                    rep.refusals,
                    (r) => r.reason === "missing-state-revisit"
                  )
                );
                return;
              }
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

      const r1 = auditTraceSeamCoverage(
        [reqRevisit],
        [legacyReceipt, forwardRejectedReceipt],
        liveDigests
      );
      const r2 = auditTraceSeamCoverage(
        [reqRevisit],
        [forwardRejectedReceipt, legacyReceipt],
        liveDigests
      );
      assert.deepStrictEqual(r1.refusals, r2.refusals);
      assert.deepStrictEqual(
        r1.refusals,
        A.sort(
          r1.refusals,
          Order.mapInput(
            Order.String,
            (x: TraceSeamAuditRefusal) =>
              `${x.seamId}\0${x.reason}\0${x.message}`
          )
        )
      );

      assert.isTrue(
        Result.isFailure(
          decodeTraceSeamCoverageManifest({
            schemaVersion: C.TRACE_SEAMS_SCHEMA_VERSION,
            coverage: { requireStateRevisit: true },
            seams: [
              {
                ...reqLegacy,
                coverage: { requireStateRevisit: false },
              },
            ],
          })
        )
      );
      const propagated = decodeTraceSeamCoverageManifest({
        schemaVersion: C.TRACE_SEAMS_SCHEMA_VERSION,
        coverage: { requireStateRevisit: true },
        seams: [reqLegacy],
      });
      assert.isTrue(Result.isSuccess(propagated));
      if (Result.isSuccess(propagated))
        assert.isTrue(
          propagated.success.seams[0]?.coverage?.requireStateRevisit
        );

      assert.isTrue(
        Result.isFailure(
          decodeTraceCoveragePolicy({
            requireStateRevisit: true,
            extra: 1,
          })
        )
      );
      assert.isTrue(
        Result.isFailure(decodeTraceCoveragePolicy(protoObj("__proto__")))
      );
      assert.isTrue(
        Result.isFailure(
          decodeTraceDiffReceiptWithCoverage(protoObj("constructor"))
        )
      );

      const protoStepReceipt = diffTrace(
        [{ tick: 0, state: protoObj("__proto__") }],
        [{ tick: 0, state: protoObj("__proto__") }],
        { ...baseOpts, coverage: { requireStateRevisit: true } }
      );
      assert.strictEqual(protoStepReceipt.verdict, "diverged");
      assert.strictEqual(protoStepReceipt.firstDivergence?.phase, "schema");

      const vacuousReceipt = diffTrace(revisitSteps, revisitSteps, {
        ...baseOpts,
        expectedMinTicks: 3,
        coverage: { requireStateRevisit: true },
        negativeControl: revisitSteps,
      });
      assert.strictEqual(vacuousReceipt.verdict, "VACUOUS_CHECK");
    })
);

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

it.live(
  "trace-revisit closes undefined-key collisions, duplicate JSONL keys, port-only non-revisit, schema inheritance, lazy state tracking, and order-invariant malformed/tampered refusals",
  () =>
    Effect.sync(() => {
      const undefJsonl =
        '{"tick":0,"state":{}}\n{"tick":1,"state":{"x":{"$undefined":true}}}\n';
      const undefOutcome = diffTraceJsonl(undefJsonl, undefJsonl, {
        ...baseOpts,
        expectedMinTicks: 2,
        coverage: { requireStateRevisit: true },
      });
      assert.isTrue(Result.isSuccess(undefOutcome));
      if (Result.isSuccess(undefOutcome)) {
        assert.strictEqual(undefOutcome.success.receipt.verdict, "diverged");
        assert.isFalse(undefOutcome.success.receipt.coverage?.stateRevisited);
        assert.strictEqual(
          undefOutcome.success.receipt.firstDivergence?.fieldPath,
          "$coverage.requireStateRevisit"
        );
      }

      const undefDirect = diffTrace(
        [
          { tick: 0, state: {} },
          { tick: 1, state: { x: undefined } },
        ],
        [
          { tick: 0, state: {} },
          { tick: 1, state: { x: undefined } },
        ],
        {
          ...baseOpts,
          expectedMinTicks: 2,
          coverage: { requireStateRevisit: true },
        }
      );
      assert.strictEqual(undefDirect.verdict, "diverged");
      assert.isFalse(undefDirect.coverage?.stateRevisited);

      for (const badJsonl of [
        '{"tick":0,"state":{"x":1}}\n{"tick":1,"state":{"x":2,"x":1}}\n',
        '{"tick":0,"state":{"x":1}}\n{"tick":1,"state":{"a":1,"\\u0061":2}}\n',
      ]) {
        const parsed = parseTraceJsonl(badJsonl);
        assert.isTrue(Result.isFailure(parsed), badJsonl);
      }

      const negZeroJsonl =
        '{"tick":0,"state":{"x":{"$f64":"-0"}}}\n{"tick":1,"state":{"x":0}}\n';
      const negZeroParsed = parseTraceJsonl(negZeroJsonl);
      assert.isTrue(Result.isSuccess(negZeroParsed));

      const reqRevisit: TraceSeamCoverageRequirement = {
        seamId: "clonkers-replay",
        referenceEntrypoint: "ref.ts",
        portEntrypoint: "port.ts",
        minTicks: 3,
        tolerance: { mode: "abs", epsilon: 0.1 },
        coverage: { requireStateRevisit: true },
      };
      const refLoop = [
        { tick: 0, state: { x: 1 } },
        { tick: 1, state: { x: 2 } },
        { tick: 2, state: { x: 1 } },
      ];
      const portForward = [
        { tick: 0, state: { x: 1 } },
        { tick: 1, state: { x: 2 } },
        { tick: 2, state: { x: 1.01 } },
      ];
      const portOnlyOut = diffTraceDetailed(refLoop, portForward, {
        ...baseOpts,
        tolerance: { mode: "abs", epsilon: 0.1 },
        expectedMinTicks: 3,
        coverage: { requireStateRevisit: true },
      });
      assert.strictEqual(portOnlyOut.receipt.verdict, "diverged");
      assert.strictEqual(
        portOnlyOut.receipt.firstDivergence?.fieldPath,
        "$coverage.requireStateRevisit"
      );
      assert.isFalse(portOnlyOut.receipt.coverage?.stateRevisited);
      const portOnlyAudit = auditTraceSeamCoverage(
        [reqRevisit],
        [portOnlyOut.receipt],
        liveDigests
      );
      assert.isFalse(portOnlyAudit.ok);
      assert.isTrue(
        A.some(
          portOnlyAudit.refusals,
          (r) => r.reason === "missing-state-revisit"
        )
      );

      const reqLegacy: TraceSeamCoverageRequirement = {
        seamId: "clonkers-replay",
        referenceEntrypoint: "ref.ts",
        portEntrypoint: "port.ts",
        minTicks: 3,
        tolerance: { mode: "exact" },
      };
      const directManifest = S.decodeResult(TraceSeamCoverageManifest)({
        schemaVersion: C.TRACE_SEAMS_SCHEMA_VERSION,
        coverage: { requireStateRevisit: true },
        seams: [reqLegacy],
      });
      assert.isTrue(Result.isSuccess(directManifest));
      if (Result.isSuccess(directManifest))
        assert.isTrue(
          directManifest.success.seams[0]?.coverage?.requireStateRevisit
        );
      assert.isTrue(
        Result.isFailure(
          S.decodeResult(TraceSeamCoverageManifest)({
            schemaVersion: C.TRACE_SEAMS_SCHEMA_VERSION,
            coverage: { requireStateRevisit: true },
            seams: [{ ...reqLegacy, coverage: { requireStateRevisit: false } }],
          })
        )
      );

      const makeCounted = () => {
        let reads = 0;
        const makeBox = (n: number) =>
          Object.defineProperty({}, "v", {
            enumerable: true,
            get: () => {
              reads += 1;
              return n;
            },
          });
        const steps = [
          { tick: 0, state: { box: makeBox(1) } },
          { tick: 1, state: { box: makeBox(2) } },
          { tick: 2, state: { box: makeBox(1) } },
        ];
        return { steps, getReads: () => reads };
      };
      const cOmitted = makeCounted();
      const cFalse = makeCounted();
      const cTrue = makeCounted();
      const rOmitted = diffTrace(cOmitted.steps, cOmitted.steps, {
        ...baseOpts,
        expectedMinTicks: 3,
      });
      const rFalse = diffTrace(cFalse.steps, cFalse.steps, {
        ...baseOpts,
        expectedMinTicks: 3,
        coverage: { requireStateRevisit: false },
      });
      const rTrue = diffTrace(cTrue.steps, cTrue.steps, {
        ...baseOpts,
        expectedMinTicks: 3,
        coverage: { requireStateRevisit: true },
      });
      assert.isUndefined(rOmitted.coverage);
      assert.isUndefined(rFalse.coverage);
      assert.isDefined(rTrue.coverage);
      assert.strictEqual(cOmitted.getReads(), cFalse.getReads());
      assert.isBelow(cOmitted.getReads(), cTrue.getReads());

      const validLegacy = diffTrace(refLoop, refLoop, {
        ...baseOpts,
        expectedMinTicks: 3,
      });
      const tampered = {
        ...validLegacy,
        ticksChecked: 99,
      };
      const ord1 = auditTraceSeamCoverage(
        [reqRevisit],
        [null, validLegacy],
        liveDigests
      );
      const ord2 = auditTraceSeamCoverage(
        [reqRevisit],
        [validLegacy, null],
        liveDigests
      );
      assert.deepStrictEqual(ord1, ord2);
      assert.isFalse(
        A.some(ord1.refusals, (r) => Str.includes("receipt 0")(r.message))
      );
      const t1 = auditTraceSeamCoverage(
        [reqRevisit],
        [tampered, null, validLegacy],
        liveDigests
      );
      const t2 = auditTraceSeamCoverage(
        [reqRevisit],
        [validLegacy, tampered, null],
        liveDigests
      );
      assert.deepStrictEqual(t1, t2);
      assert.deepStrictEqual(
        t1.refusals,
        A.sort(
          t1.refusals,
          Order.mapInput(
            Order.String,
            (x: TraceSeamAuditRefusal) =>
              `${x.seamId}\0${x.reason}\0${x.message}`
          )
        )
      );
    })
);

it.live(
  "binds only regular workspace entry points through their open descriptors",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          depth: [0, 1, 3],
          absolute: [true, false],
          swap: ["rename", "link"] as const,
        },
        prop: ({ depth, absolute, swap }) =>
          Effect.sync(() => {
            const base = fs.mkdtempSync(path.join(os.tmpdir(), "ps-entry-"));
            try {
              const cwd = path.join(base, "work");
              const dir = path.join(
                cwd,
                Str.repeat(depth)("nested/"),
                "sources"
              );
              fs.mkdirSync(dir, { recursive: true });
              const file = path.join(dir, "step.ts");
              const other = path.join(base, "work-other");
              const content = `step ${String(depth)}`;
              fs.writeFileSync(file, content);
              fs.writeFileSync(other, "different");
              const name = (p: string) =>
                absolute ? p : path.relative(cwd, p);
              const digest = (p: string) => hashEntrypointFile(cwd, name(p));
              const expected = O.some(C.sha256Digest(content));
              assert.deepStrictEqual(digest(file), expected);
              const alias = path.join(cwd, "alias");
              fs.symlinkSync(path.dirname(dir), alias);
              const leaf = path.join(dir, "link");
              fs.symlinkSync(file, leaf);
              for (const p of [
                dir,
                other,
                leaf,
                path.join(alias, "sources/step.ts"),
              ])
                assert.isTrue(O.isNone(digest(p)), p);
              assert.isTrue(O.isNone(hashEntrypointFile("/dev", "null")));
              const actual = readEntrypoint({
                cwd,
                entry: name(file),
                open: (target, flags) => {
                  const fd = fs.openSync(target, flags);
                  fs.renameSync(file, `${file}.old`);
                  if (swap === "link") fs.symlinkSync(other, file);
                  else fs.renameSync(other, file);
                  return fd;
                },
              });
              assert.deepStrictEqual(actual, expected);
              assert.isTrue(fs.existsSync(`${file}.old`));
            } finally {
              fs.rmSync(base, { recursive: true, force: true });
            }
          }),
      });
      assert.strictEqual(verdict.runs, 12);
    })
);

it.live(
  "checks regular entries through search-only parents without following links",
  () =>
    Effect.gen(function* () {
      const result = yield* exhaustive({
        axes: {
          mode: [0o111, 0o711, 0o000],
          absolute: [true, false],
          link: [true, false],
        },
        prop: ({ mode, absolute, link }) =>
          Effect.sync(() => {
            const cwd = fs.mkdtempSync(path.join(os.tmpdir(), "ps-search-"));
            const dir = path.join(cwd, "private");
            fs.mkdirSync(dir);
            try {
              const script = '#!/bin/sh\necho \'{"tick":0,"state":{"x":1}}\'\n';
              const target = path.join(dir, "run");
              fs.writeFileSync(target, script, { mode: 0o700 });
              const file = link ? path.join(dir, "alias") : target;
              if (link) fs.symlinkSync(target, file);
              fs.chmodSync(dir, mode);
              const entry = absolute ? file : path.relative(cwd, file);
              const allowed =
                !link &&
                (mode === 0o711 ||
                  (mode === 0o111 && process.platform === "linux"));
              assert.deepStrictEqual(
                hashEntrypointFile(cwd, entry),
                allowed ? O.some(C.sha256Digest(script)) : O.none()
              );
            } finally {
              fs.chmodSync(dir, 0o700);
              fs.rmSync(cwd, { recursive: true, force: true });
            }
          }),
      });
      assert.strictEqual(result.runs, 12);
    })
);
