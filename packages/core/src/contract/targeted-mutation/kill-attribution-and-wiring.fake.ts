import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { diffTrace } from "../../realize/trace-diff.ts";
import { withControl } from "../../realize/trace-negative-control.ts";
import { codesOf, TS_POOL } from "./fixtures.fake.ts";

export const registerKillAttributionAndWiring = (): void => {
  it.effect(
    "enforces distinct-kill attribution with exact matching, MASKED_KILL, WRONG_KILL, and generic-shared-crash",
    () =>
      Effect.sync(() => {
        const parsed = C.parseStructuredKillOutput(
          '{"invariantId":"INV_1","errorCode":"ERR_CAP"}\n[invariant:INV_2] errorCode=ERR_FLOOR\n'
        );
        assert.sameMembers([...parsed.invariantIds], ["INV_1", "INV_2"]);
        assert.sameMembers([...parsed.errorCodes], ["ERR_CAP", "ERR_FLOOR"]);
        assert.isFalse(parsed.genericCrash);

        const killed = C.evaluateKillAttribution({
          id: "m1",
          expectedInvariantId: "INV_1",
          expectedErrorCode: "ERR_CAP",
          observation: {
            id: "m1",
            exitCode: 1,
            output: '{"invariantId":"INV_1","errorCode":"ERR_CAP"}',
          },
        });
        assert.strictEqual(killed.status, "KILLED");
        assert.isTrue(killed.killed);

        const prefixTrap = C.evaluateKillAttribution({
          id: "m1",
          expectedInvariantId: "INV_1",
          observation: {
            id: "m1",
            exitCode: 1,
            output: "invariantId=INV_10",
          },
        });
        assert.strictEqual(prefixTrap.status, "MASKED_KILL");
        assert.isFalse(prefixTrap.killed);

        const survived = C.evaluateKillAttribution({
          id: "m1",
          expectedInvariantId: "INV_1",
          observation: {
            id: "m1",
            exitCode: 0,
            output: "invariantId=INV_1",
          },
        });
        assert.strictEqual(survived.status, "SURVIVED");
        assert.isFalse(survived.killed);

        const wrongCrash = C.evaluateKillAttribution({
          id: "m1",
          expectedInvariantId: "INV_1",
          observation: {
            id: "m1",
            exitCode: 1,
            output: "SyntaxError: Unexpected token }",
          },
        });
        assert.strictEqual(wrongCrash.status, "WRONG_KILL");
        assert.isFalse(wrongCrash.killed);

        const compileErr = C.evaluateKillAttribution({
          id: "m1",
          expectedInvariantId: "INV_1",
          observation: {
            id: "m1",
            exitCode: 1,
            compileError: true,
            output: "invariantId=INV_1",
          },
        });
        assert.strictEqual(compileErr.status, "COMPILE_OR_SETUP_ERROR");
        assert.isFalse(compileErr.killed);

        const timedOut = C.evaluateKillAttribution({
          id: "m1",
          expectedInvariantId: "INV_1",
          observation: {
            id: "m1",
            exitCode: 137,
            timedOut: true,
            output: "invariantId=INV_1",
          },
        });
        assert.strictEqual(timedOut.status, "TIMED_OUT");
        assert.isFalse(timedOut.killed);

        const legacyKill = C.evaluateKillAttribution({
          id: "m-legacy",
          observation: { id: "m-legacy", exitCode: 1, output: "failed" },
        });
        assert.strictEqual(legacyKill.status, "KILLED");
        assert.isTrue(legacyKill.killed);

        const sharedCrashVerdict = C.evaluateTargetedMutation({
          schemaVersion: C.TARGETED_MUTATION_SCHEMA_VERSION,
          sources: [
            {
              path: "src/a.ts",
              content:
                "export function f(x: number) { if (x < 10) return 1; return 0; }",
            },
          ],
          mutants: [
            {
              id: "m-a",
              file: "src/a.ts",
              kind: "flipGuard",
              symbol: "f",
              expectedInvariantId: "INV_A",
            },
            {
              id: "m-b",
              file: "src/a.ts",
              kind: "replaceNumericLiteral",
              symbol: "f",
              from: 10,
              to: 20,
              expectedInvariantId: "INV_B",
            },
          ],
          observations: [
            {
              id: "m-a",
              exitCode: 1,
              output: "ReferenceError: boom is not defined",
            },
            {
              id: "m-b",
              exitCode: 1,
              output: "ReferenceError: boom is not defined",
            },
          ],
        });
        assert.isFalse(sharedCrashVerdict.accepted);
        assert.include(codesOf(sharedCrashVerdict), "wrong-kill");
        assert.include(codesOf(sharedCrashVerdict), "generic-shared-crash");
        assert.strictEqual(sharedCrashVerdict.totals.killed, 0);
        assert.strictEqual(sharedCrashVerdict.totals.wrongKills, 2);
      })
  );

  it.effect(
    "preserves order invariance, rejects prototype pollution, excess keys, duplicate IDs, and malformed attribution",
    () =>
      Effect.gen(function* () {
        const baseMutants: ReadonlyArray<C.TargetedMutationEntry> = [
          {
            id: "m-alpha",
            file: "src/pool.ts",
            kind: "replaceNumericLiteral",
            symbol: "checkCap",
            from: 10,
            to: 11,
            expectedInvariantId: "INV_NUM",
          },
          {
            id: "m-beta",
            file: "src/pool.ts",
            kind: "flipGuard",
            symbol: "Vault.allow",
            expectedErrorCode: "ERR_ALLOW",
          },
        ];
        const baseObs: ReadonlyArray<C.MutationKillObservation> = [
          { id: "m-alpha", exitCode: 1, output: "invariantId=INV_NUM" },
          { id: "m-beta", exitCode: 1, output: "errorCode=ERR_ALLOW" },
        ];
        const baseInput: C.TargetedMutationInput = {
          schemaVersion: C.TARGETED_MUTATION_SCHEMA_VERSION,
          sources: [{ path: "src/pool.ts", content: TS_POOL }],
          mutants: baseMutants,
          observations: baseObs,
        };
        const baseVerdict = C.evaluateTargetedMutation(baseInput);
        assert.isTrue(
          baseVerdict.accepted,
          JSON.stringify(baseVerdict.violations)
        );
        assert.strictEqual(baseVerdict.totals.killed, 2);

        const tapeVerdict = yield* checkTape({
          seed: 0x0561_0001,
          runs: 30,
          gen: (t) => ({
            revMutants: t.int(0, 1) === 1,
            revObs: t.int(0, 1) === 1,
          }),
          prop: ({ revMutants, revObs }) =>
            Effect.sync(() => {
              const perm = C.evaluateTargetedMutation({
                ...baseInput,
                mutants: revMutants ? Arr.reverse(baseMutants) : baseMutants,
                observations: revObs ? Arr.reverse(baseObs) : baseObs,
              });
              assert.deepStrictEqual(perm, baseVerdict);
              assert.strictEqual(perm.verdictDigest, baseVerdict.verdictDigest);
            }),
        });
        assert.strictEqual(
          tapeVerdict._tag,
          "Passed",
          JSON.stringify(tapeVerdict)
        );

        const p1 = C.evaluateTargetedMutationJson(
          '{"prototype":{},"constructor":{},"__proto__":{},"schemaVersion":"targeted-mutation/1","mutants":[]}'
        );
        const p2 = C.evaluateTargetedMutationJson(
          '{"__proto__":{},"prototype":{},"constructor":{},"schemaVersion":"targeted-mutation/1","mutants":[]}'
        );
        assert.isFalse(p1.accepted);
        assert.sameMembers([...codesOf(p1)], ["prototype-pollution"]);
        assert.strictEqual(p1.verdictDigest, p2.verdictDigest);
        assert.include(p1.violations[0]?.message ?? "", "__proto__");

        const excess = C.evaluateTargetedMutationJson(
          JSON.stringify({ ...baseInput, extraField: true })
        );
        assert.isFalse(excess.accepted);
        assert.sameMembers([...codesOf(excess)], ["invalid-input"]);

        const blankInv = C.evaluateTargetedMutationJson(
          JSON.stringify({
            schemaVersion: C.TARGETED_MUTATION_SCHEMA_VERSION,
            sources: [{ path: "src/pool.ts", content: TS_POOL }],
            mutants: [
              {
                id: "m-bad-inv",
                file: "src/pool.ts",
                kind: "mutateFnBody",
                symbol: "feeBps",
                body: "0",
                expectedInvariantId: "   ",
              },
            ],
          })
        );
        assert.isFalse(blankInv.accepted);
        assert.sameMembers([...codesOf(blankInv)], ["invalid-input"]);

        const first = Arr.getUnsafe(baseMutants, 0);
        const dupIds = C.evaluateTargetedMutation({
          ...baseInput,
          mutants: [first, first],
        });
        assert.isFalse(dupIds.accepted);
        assert.include(codesOf(dupIds), "duplicate-id");

        const empty = C.evaluateTargetedMutation({
          schemaVersion: C.TARGETED_MUTATION_SCHEMA_VERSION,
          mutants: [],
        });
        assert.isFalse(empty.accepted);
        assert.include(codesOf(empty), "empty-mutants");
      }),
    30_000
  );

  it.effect(
    "wires optional expectedInvariantId and expectedErrorCode into PlantedFault and trace negative controls",
    () =>
      Effect.sync(() => {
        const baseSpec: C.FaultStrengthSpecsManifest = {
          mbt: {
            "test/a.mbt.test.ts": {
              covers: ["src/a.ts"],
              breaks: [
                {
                  file: "src/a.ts",
                  find: "amount <= cap",
                  replace: "amount < cap",
                  expectedInvariantId: "INV_CAP",
                },
              ],
            },
          },
        };
        const weakenedSpec: C.FaultStrengthSpecsManifest = {
          mbt: {
            "test/a.mbt.test.ts": {
              covers: ["src/a.ts"],
              breaks: [
                {
                  file: "src/a.ts",
                  find: "amount <= cap",
                  replace: "amount < cap",
                },
              ],
            },
          },
        };
        const diff = C.evaluateFaultStrengthDiff({
          schemaVersion: C.FAULT_STRENGTH_DIFF_SCHEMA_VERSION,
          baseSpecs: baseSpec,
          headSpecs: weakenedSpec,
        });
        assert.isFalse(diff.accepted);
        assert.include(
          Arr.map(diff.findings, (f) => f.code),
          "fault-weakened"
        );

        const badFault = S.decodeResult(C.PlantedFault)({
          file: "src/a.ts",
          find: "a < b",
          replace: "a >= b",
          expectedInvariantId: "bad id with spaces",
        });
        assert.isTrue(Result.isFailure(badFault));

        const mkReceipt = (
          verdict: "equivalent" | "diverged",
          message: string
        ): C.TraceDiffReceipt =>
          C.sealTraceDiffReceipt({
            schemaVersion: C.TRACE_DIFF_SCHEMA_VERSION,
            seamId: "pool",
            referenceEntrypoint: "ref",
            referenceDigest: C.sha256Digest("ref"),
            portEntrypoint: "port",
            portDigest: C.sha256Digest("port"),
            ticksChecked: 1,
            expectedMinTicks: 1,
            verdict,
            firstDivergence:
              verdict === "diverged"
                ? {
                    tick: 0,
                    phase: "state",
                    fieldPath: "balance",
                    minimalPrefixLength: 1,
                    message,
                  }
                : null,
            minimalPrefix: [],
            tolerance: { mode: "exact" },
          });

        const baseOpts = {
          seamId: "pool",
          reference: { entrypoint: "ref", digest: C.sha256Digest("ref") },
          port: { entrypoint: "port", digest: C.sha256Digest("port") },
        };
        const primary = {
          receipt: mkReceipt("equivalent", "ok"),
          vector: null,
        };
        let diffCalls = 0;
        const diffStub = (
          _r: ReadonlyArray<unknown>,
          p: ReadonlyArray<unknown>
        ) => {
          diffCalls += 1;
          return {
            receipt: mkReceipt(
              "diverged",
              typeof p[0] === "string" ? p[0] : ""
            ),
            vector: null,
          };
        };

        const legacyOk = withControl(
          primary,
          { ...baseOpts, negativeControl: { portSteps: ["anything"] } },
          [],
          diffStub
        );
        assert.strictEqual(legacyOk.receipt.verdict, "equivalent");

        const matched = withControl(
          primary,
          {
            ...baseOpts,
            negativeControl: {
              portSteps: ["invariantId=INV_POOL errorCode=ERR_SOLVENT"],
              expectedInvariantId: "INV_POOL",
              expectedErrorCode: "ERR_SOLVENT",
            },
          },
          [],
          diffStub
        );
        assert.strictEqual(matched.receipt.verdict, "equivalent");

        const masked = withControl(
          primary,
          {
            ...baseOpts,
            negativeControl: {
              portSteps: ["invariantId=INV_OTHER errorCode=ERR_SOLVENT"],
              expectedInvariantId: "INV_POOL",
              expectedErrorCode: "ERR_SOLVENT",
            },
          },
          [],
          diffStub
        );
        assert.strictEqual(masked.receipt.verdict, "VACUOUS_CHECK");

        diffCalls = 0;
        const badAttr = withControl(
          primary,
          {
            ...baseOpts,
            negativeControl: {
              portSteps: ["invariantId=INV_POOL"],
              expectedInvariantId: "   ",
            },
          },
          [],
          diffStub
        );
        assert.strictEqual(badAttr.receipt.verdict, "VACUOUS_CHECK");
        assert.strictEqual(diffCalls, 0);

        const strCheck = Str.trim("ok");
        assert.strictEqual(strCheck, "ok");

        const realRef = [{ tick: 0, state: { invariantId: "OK" } }];
        const realPort = [{ tick: 0, state: { invariantId: "INV_1" } }];
        const realPass = diffTrace(realRef, realRef, {
          ...baseOpts,
          negativeControl: {
            reference: realRef,
            port: realPort,
            expectedInvariantId: "INV_1",
          },
        });
        assert.strictEqual(realPass.verdict, "equivalent");

        const realPhaseTrap = diffTrace(realRef, realRef, {
          ...baseOpts,
          negativeControl: {
            reference: realRef,
            port: realPort,
            expectedErrorCode: "state",
          },
        });
        assert.strictEqual(realPhaseTrap.verdict, "VACUOUS_CHECK");

        const realUndefExp = diffTrace(realRef, realRef, {
          ...baseOpts,
          negativeControl: {
            reference: realRef,
            port: realPort,
            expectedInvariantId: undefined,
          },
        });
        assert.strictEqual(realUndefExp.verdict, "VACUOUS_CHECK");

        const realUndefErr = diffTrace(realRef, realRef, {
          ...baseOpts,
          negativeControl: {
            reference: realRef,
            port: realPort,
            expectedErrorCode: undefined,
          },
        });
        assert.strictEqual(realUndefErr.verdict, "VACUOUS_CHECK");

        const realNonStr = diffTrace(realRef, realRef, {
          ...baseOpts,
          negativeControl: {
            reference: realRef,
            port: realPort,
            expectedInvariantId: 123,
          },
        });
        assert.strictEqual(realNonStr.verdict, "VACUOUS_CHECK");
      })
  );
};
