import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import {
  BASE_FILE_A,
  BASE_FILE_B,
  BASE_INPUT,
  type HygieneFaultCase,
  violationCodes,
} from "./fixtures.fake.ts";
import { HYGIENE_FAULT_SOURCE_1 } from "./hygiene-fault-cases-1.fake.ts";
import { HYGIENE_FAULT_SOURCE_2 } from "./hygiene-fault-cases-2.fake.ts";
import { HYGIENE_FAULT_SOURCE_3 } from "./hygiene-fault-cases-3.fake.ts";

const HYGIENE_FAULTS = [
  "globalAssignNoReset",
  "globalObjAssignNoReset",
  "globalDefineNoReset",
  "globalWrongTargetRestore",
  "globalDeleteWrongTarget",
  "globalConstantWriteInTeardown",
  "globalStandaloneWriteInTeardown",
  "globalPoisonedOriginalRestore",
  "globalShadowedOriginalRestore",
  "globalWrongOriginalRestore",
  "globalCapturedInsideTeardownRestore",
  "globalDefineInTeardown",
  "globalUpdateInTeardown",
  "directGlobalWithUnstubAllOnly",
  "directEnvWithUnstubAllOnly",
  "mixedStubAndDirectGlobalMissingDirect",
  "mixedStubAndDirectGlobalMissingStub",
  "mixedStubAndDirectEnvMissingDirect",
  "mixedStubAndDirectEnvMissingStub",
  "envAssignNoReset",
  "stubGlobalNoReset",
  "stubGlobalOnlyResetModules",
  "stubEnvOnlyResetModules",
  "spyGlobalOnlyResetModules",
  "mockOnlyResetModules",
  "mockWrongDoUnmockTarget",
  "mockSpyRestoreOnly",
  "mockDynamicSpecifier",
  "mockDynamicUnmockSpecifier",
  "multiMockPartialUnmock",
  "doMockNoReset",
  "hoistedMockNoReset",
  "commentedOutReset",
  "deadIfFalseReset",
  "deadIfZeroReset",
  "deadIfNotTrueReset",
  "deadAndShortCircuitReset",
  "deadOrShortCircuitReset",
  "deadAfterReturnReset",
  "deadAfterIfTrueReturnReset",
  "deadAfterIfElseReturnReset",
  "deadAfterConditionalReturnReset",
  "deadAfterThrowReset",
  "deadAfterTryCatchReturnReset",
  "hookInsideIfFalse",
  "hookInsideConditionalIf",
  "hookInsideUncalledHelper",
  "hookInsideDescribeSkip",
  "hookInsideDeadDescribe",
  "deadTernaryReset",
  "conditionalDynamicIfReset",
  "resetInsideTryBlock",
  "resetInsideDeferredFn",
  "resetOutsideTeardown",
  "paramDefaultMutationFunction",
  "paramDefaultMutationArrow",
  "paramDefaultMutationDestructure",
  "paramDefaultMutationTeardown",
  "declaredMutationWithoutHook",
  "declaredMutationMissingReset",
  "declaredResetCannotMaskBadSource",
  "declaredGlobalRestoreNoTarget",
  "declaredEnvRestoreNoTarget",
  "globalCaptureAfterMutation",
  "globalReassignCaptureAfterMutation",
  "envCaptureAfterMutation",
  "globalCaptureAfterObjAssign",
  "globalCaptureAfterNestedMutation",
  "globalRemutatedAfterDeleteInTeardown",
  "globalRemutatedConditionallyAfterDeleteInTeardown",
  "globalRemutatedInSecondHook",
  "mockRemockedAfterDoUnmock",
  "stubGlobalRestubbedInTeardown",
  "stubEnvRestubbedInTeardown",
  "spyRespiedInTeardown",
  "nestedGlobalWrongSiblingDelete",
  "nestedEnvWrongSiblingDelete",
  "computedNestedGlobalKey",
  "nestedGlobalDeleteParentOnly",
  "dottedKeyNoCollision",
  "deadAfterLabeledBreakReset",
  "deadAfterNestedLabeledBreakReset",
  "deadAfterConditionalLabeledBreakReset",
  "shadowedAfterEachConst",
  "shadowedAfterEachFunction",
  "shadowedAfterEachParam",
  "shadowedAfterEachImport",
  "shadowedAfterAllInDescribe",
  "unrelatedDescribeHookForTopLevel",
  "unrelatedDescribeHookForSiblingDescribe",
  "childDescribeHookForParentDescribe",
  "destructureObjectAssignGlobal",
  "destructureArrayAssignGlobal",
  "destructureNestedAssignEnv",
  "forOfRightMutation",
  "forInRightMutation",
  "forOfLeftMutation",
  "forInLeftDestructureMutation",
  "doWhileTestMutation",
  "wholeProcessEnvReplace",
  "wholeProcessEnvDeleteInTeardown",
  "wholeProcessEnvReflectDelete",
  "nonFunctionHookArgIife",
  "mockHoistedUnmockInTeardown",
  "doMockHoistedUnmockInTeardown",
] as const;

type HygieneFault = (typeof HYGIENE_FAULTS)[number];

const HYGIENE_FAULT_SOURCE: Readonly<Record<HygieneFault, HygieneFaultCase>> = {
  ...HYGIENE_FAULT_SOURCE_1,
  ...HYGIENE_FAULT_SOURCE_2,
  ...HYGIENE_FAULT_SOURCE_3,
};

it.effect(
  "rejects shared-worker global/env/mock leaks, comment spoofs, and dead-branch resets",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { fault: HYGIENE_FAULTS },
        prop: ({ fault }) =>
          Effect.sync(() => {
            const spec = HYGIENE_FAULT_SOURCE[fault];
            const input: C.TestReceiptIntegrityInput = {
              schemaVersion: C.TEST_RECEIPT_INTEGRITY_SCHEMA_VERSION,
              receiptId: `hygiene-${fault}`,
              requiredFiles: ["src/a.test.ts"],
              files: [BASE_FILE_A],
              hygiene: [spec.rec],
            };
            const res = C.evaluateTestReceiptIntegritySeam(input);
            assert.isFalse(res.accepted, fault);
            assert.sameMembers(
              violationCodes(res),
              [...spec.codes],
              `${fault}: ${JSON.stringify(res.violations)}`
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

      const scan = C.scanTestSourceHygiene({
        source: 'const h = vi.hoisted(() => 1);\nvi.mock("./x");\n',
        filePath: "src/x.test.ts",
      });
      assert.isTrue(
        Arr.some(scan.mutations, (m) => m.kind === "vi-hoisted-mock")
      );
      assert.strictEqual(scan.parseErrors.length, 0);

      const badScan = C.scanTestSourceHygiene({
        source: "const = ;",
        filePath: "src/bad.test.ts",
      });
      assert.isAbove(badScan.parseErrors.length, 0);

      const unparseableRes = C.evaluateTestReceiptIntegritySeam({
        schemaVersion: C.TEST_RECEIPT_INTEGRITY_SCHEMA_VERSION,
        receiptId: "bad-syntax",
        files: [BASE_FILE_A],
        hygiene: [{ filePath: "src/a.test.ts", inlineSource: "const = ;" }],
      });
      assert.isFalse(unparseableRes.accepted);
      assert.sameMembers(violationCodes(unparseableRes), [
        "unparseable-test-source",
      ]);
    })
);

it.effect(
  "produces order-invariant digests across permutations and handles malformed UTF-16 sources",
  () =>
    Effect.gen(function* () {
      const baseVerdict = C.evaluateTestReceiptIntegritySeam(BASE_INPUT);
      assert.isTrue(baseVerdict.accepted);
      const verdict = yield* checkTape({
        seed: 0x5570_0001,
        runs: 40,
        gen: (t) => ({
          flipFiles: t.int(0, 1) === 1,
          flipReq: t.int(0, 1) === 1,
          flipHygiene: t.int(0, 1) === 1,
          flipSources: t.int(0, 1) === 1,
        }),
        prop: ({ flipFiles, flipReq, flipHygiene, flipSources }) =>
          Effect.sync(() => {
            const permuted: C.TestReceiptIntegrityInput = {
              ...BASE_INPUT,
              files: flipFiles
                ? [BASE_FILE_B, BASE_FILE_A]
                : [BASE_FILE_A, BASE_FILE_B],
              requiredFiles: flipReq
                ? ["src/b.test.ts", "src/a.test.ts"]
                : ["src/a.test.ts", "src/b.test.ts"],
              hygiene: flipHygiene
                ? [...(BASE_INPUT.hygiene ?? [])].reverse()
                : [...(BASE_INPUT.hygiene ?? [])],
            };
            const v = C.evaluateTestReceiptIntegritySeam(permuted);
            assert.strictEqual(v.inputDigest, baseVerdict.inputDigest);
            assert.strictEqual(v.verdictDigest, baseVerdict.verdictDigest);

            const srcA: C.TestReceiptIntegritySource = {
              path: "src/a.test.ts",
              content: BASE_INPUT.hygiene?.[0]?.inlineSource ?? "",
            };
            const srcB: C.TestReceiptIntegritySource = {
              path: "src/b.test.ts",
              content: BASE_INPUT.hygiene?.[1]?.inlineSource ?? "",
            };
            const sources = flipSources ? [srcB, srcA] : [srcA, srcB];
            const vs = C.evaluateTestReceiptIntegritySeamWithSources({
              input: permuted,
              sources,
            });
            assert.isTrue(vs.accepted);
            assert.strictEqual(
              vs.sourcesDigest,
              C.computeTestReceiptIntegritySourcesDigest([srcA, srcB])
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

      const loneHigh = String.fromCharCode(0xd800);
      const loneLow = String.fromCharCode(0xdc00);
      assert.notStrictEqual(
        C.computeTestReceiptIntegritySourcesDigest([
          { path: "src/a.test.ts", content: loneHigh },
        ]),
        C.computeTestReceiptIntegritySourcesDigest([
          { path: "src/a.test.ts", content: loneLow },
        ])
      );
    })
);
