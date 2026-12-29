import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

const BASE_FILE_A: C.TestReceiptFileEntry = {
  filePath: "src/a.test.ts",
  status: "passed",
  totalTests: 3,
  passedTests: 3,
  failedTests: 0,
  skippedTests: 0,
  todoTests: 0,
  pendingTests: 0,
  executedAssertions: 5,
  assertionCount: 5,
  required: true,
};

const BASE_FILE_B: C.TestReceiptFileEntry = {
  filePath: "src/b.test.ts",
  status: "passed",
  totalTests: 2,
  passedTests: 2,
  failedTests: 0,
  skippedTests: 0,
  todoTests: 0,
  pendingTests: 0,
  executedAssertions: 4,
};

const BASE_INPUT: C.TestReceiptIntegrityInput = {
  schemaVersion: C.TEST_RECEIPT_INTEGRITY_SCHEMA_VERSION,
  receiptId: "ci-receipt-1",
  parserPolicy: {
    minExecutedPassedTests: 1,
    minExecutedAssertions: 1,
    requireExecutedCountsOnPassed: true,
  },
  workerPool: {
    isolate: false,
    sharedWorker: true,
  },
  requiredFiles: ["src/a.test.ts", "src/b.test.ts"],
  files: [BASE_FILE_A, BASE_FILE_B],
  hygiene: [
    {
      filePath: "src/a.test.ts",
      inlineSource:
        'import { afterEach, expect, it, vi } from "vitest";\nit("x", () => { vi.stubGlobal("fetch", () => null); expect(1).toBe(1); });\nafterEach(() => { vi.unstubAllGlobals(); vi.resetModules(); });\n',
    },
    {
      filePath: "src/b.test.ts",
      inlineSource:
        'import { afterAll, expect, it, vi } from "vitest";\nvi.mock("./dep");\nit("y", () => { expect(2).toBe(2); });\nafterAll(() => { vi.doUnmock("./dep"); vi.resetModules(); });\n',
    },
  ],
};

const violationCodes = (v: C.TestReceiptIntegrityVerdict) =>
  Arr.dedupe(Arr.map(v.violations, (f) => f.code));

const CLEAN_SOURCE_CASES = {
  plainClean:
    'import { expect, it } from "vitest";\nit("ok", () => { expect(1).toBe(1); });\n',
  commentAndStringSpoofMutation:
    '// globalThis.foo = 1;\n/* vi.mock("./x"); */\nconst s = "process.env.BAR = 1; vi.stubGlobal(\'z\', 1)";\nconst t = `globalThis.baz = 2`;\n',
  stubGlobalWithReset:
    'vi.stubGlobal("fetch", fn);\nafterEach(() => { vi.unstubAllGlobals(); vi.resetModules(); });\n',
  stubEnvWithReset:
    'vi.stubEnv("NODE_ENV", "test");\nafterEach(() => { vi.unstubAllEnvs(); vi.resetModules(); });\n',
  spyGlobalWithReset:
    'vi.spyOn(globalThis, "fetch");\nafterEach(() => { vi.restoreAllMocks(); vi.resetModules(); });\n',
  globalAssignExplicitRestore:
    "globalThis.foo = 1;\nafterEach(() => { delete globalThis.foo; vi.resetModules(); });\n",
  globalAssignSavedOriginalRestore:
    "const origFoo = globalThis.foo;\nglobalThis.foo = 1;\nafterEach(() => { globalThis.foo = origFoo; vi.resetModules(); });\n",
  globalReflectDeleteRestore:
    'globalThis.foo = 1;\nafterEach(() => { Reflect.deleteProperty(globalThis, "foo"); vi.resetModules(); });\n',
  globalDefineExplicitRestore:
    'Object.defineProperty(globalThis, "bar", { value: 1 });\nafterAll(() => { delete globalThis.bar; vi.resetModules(); });\n',
  envAssignExplicitRestore:
    'process.env.TOKEN = "abc";\nafterEach(() => { delete process.env.TOKEN; vi.resetModules(); });\n',
  envSavedOriginalRestore:
    'let prevToken;\nbeforeEach(() => { prevToken = process.env.TOKEN; });\nprocess.env.TOKEN = "abc";\nafterEach(() => { process.env.TOKEN = prevToken; vi.resetModules(); });\n',
  mockWithUnmock:
    'vi.mock("./dep");\nafterEach(() => { vi.doUnmock("./dep"); vi.resetModules(); });\n',
  doMockWithRestore:
    'vi.doMock("./dep");\nafterEach(() => { vi.doUnmock("./dep"); vi.resetModules(); });\n',
  hoistedWithMockAndReset:
    'const h = vi.hoisted(() => ({ x: 1 }));\nvi.mock("./dep", () => h);\nafterEach(() => { vi.doUnmock("./dep"); vi.resetModules(); });\n',
  nestedGlobalExplicitRestore:
    "globalThis.cfg.a = 1;\nafterEach(() => { delete globalThis.cfg.a; vi.resetModules(); });\n",
  nestedGlobalSavedOriginalBeforeMutation:
    "const origA = globalThis.cfg.a;\nglobalThis.cfg.a = 1;\nafterEach(() => { globalThis.cfg.a = origA; vi.resetModules(); });\n",
  globalRestoreAfterRemutation:
    "globalThis.x = 1;\nafterEach(() => { delete globalThis.x; globalThis.x = 2; delete globalThis.x; vi.resetModules(); });\n",
  nestedDescribeCoveredByOuterHook:
    'describe("outer", () => { afterEach(() => { delete globalThis.x; vi.resetModules(); }); describe("inner", () => { globalThis.x = 1; }); });\n',
  labeledBreakCaughtBeforeReset:
    "globalThis.x = 1;\nafterEach(() => { out: { break out; } delete globalThis.x; vi.resetModules(); });\n",
  mixedStubAndDirectGlobalWithBothResets:
    'vi.stubGlobal("a", 1);\nglobalThis.b = 2;\nafterEach(() => { vi.unstubAllGlobals(); delete globalThis.b; vi.resetModules(); });\n',
  mixedStubAndDirectEnvWithBothResets:
    'vi.stubEnv("A", "1");\nprocess.env.B = "2";\nafterEach(() => { vi.unstubAllEnvs(); delete process.env.B; vi.resetModules(); });\n',
  describeScopedHook:
    'describe("suite", () => { vi.stubGlobal("fetch", fn); afterEach(() => { vi.unstubAllGlobals(); vi.resetModules(); }); });\n',
  tryFinallyReset:
    'vi.stubGlobal("fetch", fn);\nafterEach(() => { try { noop(); } finally { vi.unstubAllGlobals(); vi.resetModules(); } });\n',
  aliasedVitestImport:
    'import { vi as v, afterEach as teardown } from "vitest";\nv.stubGlobal("fetch", fn);\nteardown(() => { v.unstubAllGlobals(); v.resetModules(); });\n',
  namespaceVitestImport:
    'import * as vitest from "vitest";\nvitest.vi.stubGlobal("fetch", fn);\nvitest.afterEach(() => { vitest.vi.unstubAllGlobals(); vitest.vi.resetModules(); });\n',
} as const;

const CLEAN_SOURCE_NAMES = [
  "plainClean",
  "commentAndStringSpoofMutation",
  "stubGlobalWithReset",
  "stubEnvWithReset",
  "spyGlobalWithReset",
  "globalAssignExplicitRestore",
  "globalAssignSavedOriginalRestore",
  "globalReflectDeleteRestore",
  "globalDefineExplicitRestore",
  "envAssignExplicitRestore",
  "envSavedOriginalRestore",
  "mockWithUnmock",
  "doMockWithRestore",
  "hoistedWithMockAndReset",
  "nestedGlobalExplicitRestore",
  "nestedGlobalSavedOriginalBeforeMutation",
  "globalRestoreAfterRemutation",
  "nestedDescribeCoveredByOuterHook",
  "labeledBreakCaughtBeforeReset",
  "mixedStubAndDirectGlobalWithBothResets",
  "mixedStubAndDirectEnvWithBothResets",
  "describeScopedHook",
  "tryFinallyReset",
  "aliasedVitestImport",
  "namespaceVitestImport",
] as const satisfies ReadonlyArray<keyof typeof CLEAN_SOURCE_CASES>;

it.effect(
  "accepts valid receipts and clean shared-worker teardown across mutation classes",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { name: CLEAN_SOURCE_NAMES },
        prop: ({ name }) =>
          Effect.sync(() => {
            const input: C.TestReceiptIntegrityInput = {
              ...BASE_INPUT,
              files: [BASE_FILE_A],
              requiredFiles: ["src/a.test.ts"],
              hygiene: [
                {
                  filePath: "src/a.test.ts",
                  inlineSource: CLEAN_SOURCE_CASES[name],
                },
              ],
            };
            const res = C.evaluateTestReceiptIntegritySeamJson(
              JSON.stringify(input)
            );
            assert.isTrue(res.accepted, `${name}: ${JSON.stringify(res)}`);
            assert.strictEqual(res.violations.length, 0, name);
            assert.isNotNull(res.inputDigest, name);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

      const isolated: C.TestReceiptIntegrityInput = {
        ...BASE_INPUT,
        workerPool: { isolate: true, sharedWorker: false },
        files: [BASE_FILE_A],
        requiredFiles: ["src/a.test.ts"],
        hygiene: [
          {
            filePath: "src/a.test.ts",
            inlineSource: 'globalThis.leak = 1; vi.mock("./x");\n',
          },
        ],
      };
      const isoRes = C.evaluateTestReceiptIntegritySeam(isolated);
      assert.isTrue(isoRes.accepted, JSON.stringify(isoRes));
      assert.strictEqual(isoRes.totals.sharedWorkerFiles, 0);
      assert.strictEqual(isoRes.totals.mutatingFiles, 1);

      const perFileIsolated: C.TestReceiptIntegrityInput = {
        ...BASE_INPUT,
        files: [BASE_FILE_A],
        requiredFiles: ["src/a.test.ts"],
        hygiene: [
          {
            filePath: "src/a.test.ts",
            isolate: true,
            sharedWorker: false,
            inlineSource: 'vi.stubGlobal("x", 1);\n',
          },
        ],
      };
      const perIsoRes = C.evaluateTestReceiptIntegritySeam(perFileIsolated);
      assert.isTrue(perIsoRes.accepted, JSON.stringify(perIsoRes));

      const withOptionalSkipped: C.TestReceiptIntegrityInput = {
        ...BASE_INPUT,
        requiredFiles: ["src/a.test.ts"],
        files: [
          BASE_FILE_A,
          {
            filePath: "src/opt.test.ts",
            status: "skipped",
            totalTests: 2,
            passedTests: 0,
            failedTests: 0,
            skippedTests: 2,
            todoTests: 0,
            pendingTests: 0,
            executedAssertions: 0,
          },
        ],
      };
      const optRes = C.evaluateTestReceiptIntegritySeam(withOptionalSkipped);
      assert.isTrue(optRes.accepted, JSON.stringify(optRes));

      const declaredClean: C.TestReceiptIntegrityInput = {
        ...BASE_INPUT,
        files: [BASE_FILE_A],
        requiredFiles: ["src/a.test.ts"],
        hygiene: [
          {
            filePath: "src/a.test.ts",
            teardownHook: "afterEach",
            declaredMutations: ["global-assign", "process-env-assign"],
            declaredResets: ["reset-modules", "explicit-global-restore"],
          },
        ],
      };
      const decRes = C.evaluateTestReceiptIntegritySeam(declaredClean);
      assert.isTrue(decRes.accepted, JSON.stringify(decRes));
    })
);

const RECEIPT_FAULTS = [
  "emptyReceipt",
  "vacuousAllSkipped",
  "skippedOnlyPassed",
  "todoOnlyPassed",
  "emptySuitePassed",
  "mixedZeroPassed",
  "belowPolicyMinPassed",
  "zeroAssertionsOnPassed",
  "zeroAssertionsOnNonPassedWithPassedTests",
  "failedMarkedPassed",
  "fileStatusFailed",
  "countSumMismatch",
  "assertionCountMismatch",
  "weakPolicyMinPassed",
  "weakPolicyMinAssertions",
  "weakPolicyNoRequireCounts",
  "missingRequiredFile",
  "requiredFileSkipped",
  "duplicateFileReceipt",
  "duplicateRequiredFile",
  "duplicateHygieneRecord",
  "safeIntOverflow",
] as const;

type ReceiptFault = (typeof RECEIPT_FAULTS)[number];

const EXPECTED_RECEIPT_CODES: Readonly<
  Record<ReceiptFault, ReadonlyArray<C.TestReceiptIntegrityViolationCode>>
> = {
  emptyReceipt: ["empty-receipt", "missing-required-file"],
  vacuousAllSkipped: ["vacuous-receipt"],
  skippedOnlyPassed: [
    "skipped-only-passed-file",
    "insufficient-executed-assertions",
    "vacuous-receipt",
  ],
  todoOnlyPassed: [
    "todo-only-passed-file",
    "insufficient-executed-assertions",
    "vacuous-receipt",
  ],
  emptySuitePassed: [
    "zero-executed-passed-tests",
    "insufficient-executed-assertions",
    "vacuous-receipt",
  ],
  mixedZeroPassed: [
    "zero-executed-passed-tests",
    "insufficient-executed-assertions",
    "vacuous-receipt",
  ],
  belowPolicyMinPassed: ["zero-executed-passed-tests", "vacuous-receipt"],
  zeroAssertionsOnPassed: [
    "insufficient-executed-assertions",
    "vacuous-receipt",
  ],
  zeroAssertionsOnNonPassedWithPassedTests: [
    "inconsistent-test-counts",
    "insufficient-executed-assertions",
    "vacuous-receipt",
  ],
  failedMarkedPassed: [
    "failed-tests-marked-passed",
    "zero-executed-passed-tests",
    "insufficient-executed-assertions",
    "vacuous-receipt",
  ],
  fileStatusFailed: ["file-status-failed", "vacuous-receipt"],
  countSumMismatch: ["inconsistent-test-counts", "vacuous-receipt"],
  assertionCountMismatch: ["inconsistent-test-counts", "vacuous-receipt"],
  weakPolicyMinPassed: ["weak-parser-policy"],
  weakPolicyMinAssertions: ["weak-parser-policy"],
  weakPolicyNoRequireCounts: ["weak-parser-policy"],
  missingRequiredFile: ["missing-required-file"],
  requiredFileSkipped: ["required-file-not-executed", "vacuous-receipt"],
  duplicateFileReceipt: ["duplicate-file-receipt"],
  duplicateRequiredFile: ["duplicate-required-file"],
  duplicateHygieneRecord: ["duplicate-hygiene-record"],
  safeIntOverflow: ["invalid-input"],
};

const buildReceiptFault = (
  fault: ReceiptFault
): C.TestReceiptIntegrityInput => {
  const single: C.TestReceiptIntegrityInput = {
    schemaVersion: C.TEST_RECEIPT_INTEGRITY_SCHEMA_VERSION,
    receiptId: `fault-${fault}`,
    requiredFiles: ["src/a.test.ts"],
    files: [BASE_FILE_A],
  };
  switch (fault) {
    case "emptyReceipt":
      return { ...single, files: [] };
    case "vacuousAllSkipped":
      return {
        ...single,
        requiredFiles: [],
        files: [
          {
            ...BASE_FILE_A,
            required: false,
            status: "skipped",
            totalTests: 2,
            passedTests: 0,
            skippedTests: 2,
            executedAssertions: 0,
            assertionCount: 0,
          },
        ],
      };
    case "skippedOnlyPassed":
      return {
        ...single,
        files: [
          {
            ...BASE_FILE_A,
            status: "passed",
            totalTests: 4,
            passedTests: 0,
            skippedTests: 4,
            executedAssertions: 0,
            assertionCount: 0,
          },
        ],
      };
    case "todoOnlyPassed":
      return {
        ...single,
        files: [
          {
            ...BASE_FILE_A,
            status: "passed",
            totalTests: 3,
            passedTests: 0,
            todoTests: 3,
            executedAssertions: 0,
            assertionCount: 0,
          },
        ],
      };
    case "emptySuitePassed":
      return {
        ...single,
        files: [
          {
            ...BASE_FILE_A,
            status: "passed",
            totalTests: 0,
            passedTests: 0,
            executedAssertions: 0,
            assertionCount: 0,
          },
        ],
      };
    case "mixedZeroPassed":
      return {
        ...single,
        files: [
          {
            ...BASE_FILE_A,
            status: "passed",
            totalTests: 3,
            passedTests: 0,
            skippedTests: 1,
            todoTests: 1,
            pendingTests: 1,
            executedAssertions: 0,
            assertionCount: 0,
          },
        ],
      };
    case "belowPolicyMinPassed":
      return {
        ...single,
        parserPolicy: {
          minExecutedPassedTests: 4,
          minExecutedAssertions: 1,
          requireExecutedCountsOnPassed: true,
        },
      };
    case "zeroAssertionsOnPassed":
      return {
        ...single,
        files: [
          {
            ...BASE_FILE_A,
            executedAssertions: 0,
            assertionCount: 0,
          },
        ],
      };
    case "zeroAssertionsOnNonPassedWithPassedTests":
      return {
        ...single,
        requiredFiles: [],
        files: [
          {
            ...BASE_FILE_A,
            required: false,
            status: "pending",
            executedAssertions: 0,
            assertionCount: 0,
          },
        ],
      };
    case "failedMarkedPassed":
      return {
        ...single,
        files: [
          {
            ...BASE_FILE_A,
            status: "passed",
            totalTests: 2,
            passedTests: 0,
            failedTests: 2,
            executedAssertions: 0,
            assertionCount: 0,
          },
        ],
      };
    case "fileStatusFailed":
      return {
        ...single,
        files: [
          {
            ...BASE_FILE_A,
            status: "failed",
            totalTests: 2,
            passedTests: 0,
            failedTests: 2,
            executedAssertions: 0,
            assertionCount: 0,
          },
        ],
      };
    case "countSumMismatch":
      return {
        ...single,
        files: [{ ...BASE_FILE_A, totalTests: 99 }],
      };
    case "assertionCountMismatch":
      return {
        ...single,
        files: [{ ...BASE_FILE_A, executedAssertions: 5, assertionCount: 4 }],
      };
    case "weakPolicyMinPassed":
      return {
        ...single,
        parserPolicy: {
          minExecutedPassedTests: 0,
          minExecutedAssertions: 1,
          requireExecutedCountsOnPassed: true,
        },
      };
    case "weakPolicyMinAssertions":
      return {
        ...single,
        parserPolicy: {
          minExecutedPassedTests: 1,
          minExecutedAssertions: 0,
          requireExecutedCountsOnPassed: true,
        },
      };
    case "weakPolicyNoRequireCounts":
      return {
        ...single,
        parserPolicy: {
          minExecutedPassedTests: 1,
          minExecutedAssertions: 1,
          requireExecutedCountsOnPassed: false,
        },
      };
    case "missingRequiredFile":
      return {
        ...single,
        requiredFiles: ["src/a.test.ts", "src/missing.test.ts"],
      };
    case "requiredFileSkipped":
      return {
        ...single,
        files: [
          {
            ...BASE_FILE_A,
            status: "skipped",
            totalTests: 1,
            passedTests: 0,
            skippedTests: 1,
            executedAssertions: 0,
            assertionCount: 0,
          },
        ],
      };
    case "duplicateFileReceipt":
      return {
        ...single,
        files: [BASE_FILE_A, BASE_FILE_A],
      };
    case "duplicateRequiredFile":
      return {
        ...single,
        requiredFiles: ["src/a.test.ts", "src/a.test.ts"],
      };
    case "duplicateHygieneRecord":
      return {
        ...single,
        hygiene: [
          { filePath: "src/a.test.ts", inlineSource: "const a = 1;\n" },
          { filePath: "src/a.test.ts", inlineSource: "const a = 1;\n" },
        ],
      };
    case "safeIntOverflow":
      return {
        ...single,
        requiredFiles: ["src/a.test.ts", "src/b.test.ts"],
        files: [
          {
            ...BASE_FILE_A,
            totalTests: Number.MAX_SAFE_INTEGER,
            passedTests: Number.MAX_SAFE_INTEGER,
          },
          {
            ...BASE_FILE_B,
            totalTests: 10,
            passedTests: 10,
          },
        ],
      };
  }
};

it.effect(
  "rejects skipped-only, todo-only, zero-assertion, failed, inconsistent, and weak-policy receipts",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { fault: RECEIPT_FAULTS },
        prop: ({ fault }) =>
          Effect.sync(() => {
            const res = C.evaluateTestReceiptIntegritySeam(
              buildReceiptFault(fault)
            );
            assert.isFalse(res.accepted, fault);
            assert.sameMembers(
              violationCodes(res),
              [...EXPECTED_RECEIPT_CODES[fault]],
              `${fault}: ${JSON.stringify(res.violations)}`
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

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

const HYGIENE_FAULT_SOURCE: Readonly<
  Record<
    HygieneFault,
    {
      readonly rec: C.TestFileHygieneRecord;
      readonly codes: ReadonlyArray<C.TestReceiptIntegrityViolationCode>;
    }
  >
> = {
  globalAssignNoReset: {
    rec: { filePath: "src/a.test.ts", inlineSource: "globalThis.foo = 1;\n" },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  globalObjAssignNoReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: "Object.assign(globalThis, { foo: 1 });\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  globalDefineNoReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: 'Reflect.defineProperty(global, "foo", { value: 1 });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  globalWrongTargetRestore: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.foo = 1;\nafterEach(() => { globalThis.bar = 2; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  globalDeleteWrongTarget: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.foo = 1;\nglobalThis.bar = 2;\nafterEach(() => { delete globalThis.bar; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  globalConstantWriteInTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.foo = 1;\nafterEach(() => { globalThis.foo = 2; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  globalStandaloneWriteInTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: "afterEach(() => { globalThis.x = 1; });\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  globalPoisonedOriginalRestore: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "let orig = globalThis.foo;\norig = 2;\nglobalThis.foo = 1;\nafterEach(() => { globalThis.foo = orig; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  globalShadowedOriginalRestore: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "const orig = globalThis.foo;\nglobalThis.foo = 1;\nafterEach(() => { const orig = 2; globalThis.foo = orig; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  globalWrongOriginalRestore: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "const origBar = globalThis.bar;\nglobalThis.foo = 1;\nafterEach(() => { globalThis.foo = origBar; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  globalCapturedInsideTeardownRestore: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.foo = 1;\nafterEach(() => { const orig = globalThis.foo; globalThis.foo = orig; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  globalDefineInTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'globalThis.foo = 1;\nafterEach(() => { Object.defineProperty(globalThis, "foo", { value: 2 }); vi.resetModules(); });\n',
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  globalUpdateInTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "afterEach(() => { globalThis.x++; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  directGlobalWithUnstubAllOnly: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.x = 1;\nafterEach(() => { vi.unstubAllGlobals(); vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  directEnvWithUnstubAllOnly: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'process.env.X = "1";\nafterEach(() => { vi.unstubAllEnvs(); vi.resetModules(); });\n',
    },
    codes: ["missing-env-restore-in-teardown"],
  },
  mixedStubAndDirectGlobalMissingDirect: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("a", 1);\nglobalThis.b = 2;\nafterEach(() => { vi.unstubAllGlobals(); vi.resetModules(); });\n',
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  mixedStubAndDirectGlobalMissingStub: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("a", 1);\nglobalThis.b = 2;\nafterEach(() => { delete globalThis.b; vi.resetModules(); });\n',
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  mixedStubAndDirectEnvMissingDirect: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubEnv("A", "1");\nprocess.env.B = "2";\nafterEach(() => { vi.unstubAllEnvs(); vi.resetModules(); });\n',
    },
    codes: ["missing-env-restore-in-teardown"],
  },
  mixedStubAndDirectEnvMissingStub: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubEnv("A", "1");\nprocess.env.B = "2";\nafterEach(() => { delete process.env.B; vi.resetModules(); });\n',
    },
    codes: ["missing-env-restore-in-teardown"],
  },
  envAssignNoReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: 'process.env.KEY = "1";\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-env-restore-in-teardown",
    ],
  },
  stubGlobalNoReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: 'vi.stubGlobal("fetch", fn);\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  stubGlobalOnlyResetModules: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { vi.resetModules(); });\n',
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  stubEnvOnlyResetModules: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubEnv("NODE_ENV", "test");\nafterEach(() => { vi.resetModules(); });\n',
    },
    codes: ["missing-env-restore-in-teardown"],
  },
  spyGlobalOnlyResetModules: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.spyOn(globalThis, "fetch");\nafterEach(() => { vi.resetModules(); });\n',
    },
    codes: ["missing-mock-restore-in-teardown"],
  },
  mockOnlyResetModules: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.mock("./dep");\nafterEach(() => { vi.resetModules(); });\n',
    },
    codes: ["missing-mock-restore-in-teardown"],
  },
  mockWrongDoUnmockTarget: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.mock("./a");\nafterEach(() => { vi.doUnmock("./b"); vi.resetModules(); });\n',
    },
    codes: ["missing-mock-restore-in-teardown"],
  },
  mockSpyRestoreOnly: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.mock("./a");\nafterEach(() => { vi.restoreAllMocks(); vi.resetModules(); });\n',
    },
    codes: ["missing-mock-restore-in-teardown"],
  },
  mockDynamicSpecifier: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'const p = "./a";\nvi.mock(p);\nafterEach(() => { vi.unmock("./a"); vi.resetModules(); });\n',
    },
    codes: ["missing-mock-restore-in-teardown"],
  },
  mockDynamicUnmockSpecifier: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'const p = "./a";\nvi.mock("./a");\nafterEach(() => { vi.unmock(p); vi.resetModules(); });\n',
    },
    codes: ["missing-mock-restore-in-teardown"],
  },
  multiMockPartialUnmock: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.mock("./a");\nvi.doMock("./b");\nafterEach(() => { vi.unmock("./a"); vi.resetModules(); });\n',
    },
    codes: ["missing-mock-restore-in-teardown"],
  },
  doMockNoReset: {
    rec: { filePath: "src/a.test.ts", inlineSource: 'vi.doMock("./dep");\n' },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-mock-restore-in-teardown",
    ],
  },
  hoistedMockNoReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'const h = vi.hoisted(() => ({}));\nvi.mock("./dep", () => h);\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-mock-restore-in-teardown",
    ],
  },
  commentedOutReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => {\n  // vi.resetModules();\n  // vi.unstubAllGlobals();\n});\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  deadIfFalseReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { if (false) { vi.resetModules(); vi.unstubAllGlobals(); } });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  deadIfZeroReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { if (0) { vi.resetModules(); vi.unstubAllGlobals(); } });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  deadIfNotTrueReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { if (!true) { vi.resetModules(); vi.unstubAllGlobals(); } });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  deadAndShortCircuitReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { false && vi.resetModules(); false && vi.unstubAllGlobals(); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  deadOrShortCircuitReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { true || vi.resetModules(); true || vi.unstubAllGlobals(); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  deadAfterReturnReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { return; vi.resetModules(); vi.unstubAllGlobals(); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  deadAfterIfTrueReturnReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { if (true) return; vi.resetModules(); vi.unstubAllGlobals(); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  deadAfterIfElseReturnReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { if (flag) return; else return; vi.resetModules(); vi.unstubAllGlobals(); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  deadAfterConditionalReturnReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { if (flag) return; vi.resetModules(); vi.unstubAllGlobals(); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  deadAfterThrowReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { throw new Error("boom"); vi.resetModules(); vi.unstubAllGlobals(); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  deadAfterTryCatchReturnReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { try { return; } catch { return; } vi.resetModules(); vi.unstubAllGlobals(); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  hookInsideIfFalse: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nif (false) { afterEach(() => { vi.resetModules(); vi.unstubAllGlobals(); }); }\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  hookInsideConditionalIf: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nif (flag) { afterEach(() => { vi.resetModules(); vi.unstubAllGlobals(); }); }\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  hookInsideUncalledHelper: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nfunction register() { afterEach(() => { vi.resetModules(); vi.unstubAllGlobals(); }); }\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  hookInsideDescribeSkip: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\ndescribe.skip("s", () => { afterEach(() => { vi.resetModules(); vi.unstubAllGlobals(); }); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  hookInsideDeadDescribe: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nif (false) { describe("s", () => { afterEach(() => { vi.resetModules(); vi.unstubAllGlobals(); }); }); }\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  deadTernaryReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { false ? vi.resetModules() : 0; false ? vi.unstubAllGlobals() : 0; });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  conditionalDynamicIfReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { if (flag) { vi.resetModules(); vi.unstubAllGlobals(); } });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  resetInsideTryBlock: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { try { vi.resetModules(); vi.unstubAllGlobals(); } catch {} });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  resetInsideDeferredFn: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { const f = () => { vi.resetModules(); vi.unstubAllGlobals(); }; void f; });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  resetOutsideTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nvi.resetModules();\nvi.unstubAllGlobals();\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  declaredMutationWithoutHook: {
    rec: {
      filePath: "src/a.test.ts",
      declaredMutations: ["vi-mock"],
      declaredResets: ["reset-modules", "unmock"],
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-mock-restore-in-teardown",
    ],
  },
  paramDefaultMutationFunction: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: "function init(x = (globalThis.x = 1)) { return x; }\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  paramDefaultMutationArrow: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: 'const f = (x = (process.env.A = "1")) => x;\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-env-restore-in-teardown",
    ],
  },
  paramDefaultMutationDestructure: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: "const g = ({ a = (globalThis.y = 1) } = {}) => a;\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  paramDefaultMutationTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "afterEach((x = (globalThis.z = 1)) => { vi.resetModules(); void x; });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  declaredMutationMissingReset: {
    rec: {
      filePath: "src/a.test.ts",
      teardownHook: "afterEach",
      declaredMutations: ["vi-stub-global"],
      declaredResets: ["reset-modules"],
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  declaredResetCannotMaskBadSource: {
    rec: {
      filePath: "src/a.test.ts",
      teardownHook: "afterEach",
      declaredResets: ["reset-modules", "unstub-all-globals"],
      inlineSource: 'vi.stubGlobal("fetch", fn);\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  declaredGlobalRestoreNoTarget: {
    rec: {
      filePath: "src/a.test.ts",
      teardownHook: "afterEach",
      declaredMutations: ["global-assign"],
      declaredResets: ["reset-modules"],
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  declaredEnvRestoreNoTarget: {
    rec: {
      filePath: "src/a.test.ts",
      teardownHook: "afterEach",
      declaredMutations: ["process-env-assign"],
      declaredResets: ["reset-modules"],
    },
    codes: ["missing-env-restore-in-teardown"],
  },
  globalCaptureAfterMutation: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.x = 1;\nconst old = globalThis.x;\nafterEach(() => { globalThis.x = old; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  globalReassignCaptureAfterMutation: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "let old;\nglobalThis.x = 1;\nold = globalThis.x;\nafterEach(() => { globalThis.x = old; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  envCaptureAfterMutation: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'process.env.A = "1";\nconst old = process.env.A;\nafterEach(() => { process.env.A = old; vi.resetModules(); });\n',
    },
    codes: ["missing-env-restore-in-teardown"],
  },
  globalCaptureAfterObjAssign: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "Object.assign(globalThis, { x: 1 });\nconst old = globalThis.x;\nafterEach(() => { globalThis.x = old; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  globalCaptureAfterNestedMutation: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.cfg = {};\nconst old = globalThis.cfg.a;\nglobalThis.cfg.a = 1;\nafterEach(() => { globalThis.cfg.a = old; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  globalRemutatedAfterDeleteInTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.x = 1;\nafterEach(() => { delete globalThis.x; globalThis.x = 2; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  globalRemutatedConditionallyAfterDeleteInTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.x = 1;\nafterEach(() => { delete globalThis.x; if (flag) { globalThis.x = 2; } vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  globalRemutatedInSecondHook: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.x = 1;\nafterEach(() => { delete globalThis.x; vi.resetModules(); });\nafterEach(() => { globalThis.x = 2; });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  mockRemockedAfterDoUnmock: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.mock("./a");\nafterEach(() => { vi.doUnmock("./a"); vi.doMock("./a"); vi.resetModules(); });\n',
    },
    codes: ["missing-mock-restore-in-teardown"],
  },
  stubGlobalRestubbedInTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("a", 1);\nafterEach(() => { vi.unstubAllGlobals(); vi.stubGlobal("a", 2); vi.resetModules(); });\n',
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  stubEnvRestubbedInTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubEnv("A", "1");\nafterEach(() => { vi.unstubAllEnvs(); vi.stubEnv("A", "2"); vi.resetModules(); });\n',
    },
    codes: ["missing-env-restore-in-teardown"],
  },
  spyRespiedInTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.spyOn(globalThis, "fetch");\nafterEach(() => { vi.restoreAllMocks(); vi.spyOn(globalThis, "fetch"); vi.resetModules(); });\n',
    },
    codes: ["missing-mock-restore-in-teardown"],
  },
  nestedGlobalWrongSiblingDelete: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.cfg.a = 1;\nafterEach(() => { delete globalThis.cfg.b; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  nestedEnvWrongSiblingDelete: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'process.env.cfg.a = "1";\nafterEach(() => { delete process.env.cfg.b; vi.resetModules(); });\n',
    },
    codes: ["missing-env-restore-in-teardown"],
  },
  computedNestedGlobalKey: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'const k = "a";\nglobalThis.cfg[k] = 1;\nafterEach(() => { delete globalThis.cfg.a; vi.resetModules(); });\n',
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  nestedGlobalDeleteParentOnly: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.cfg.a = 1;\nafterEach(() => { delete globalThis.cfg; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  dottedKeyNoCollision: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'globalThis["a.b"] = 1;\nafterEach(() => { delete globalThis.a.b; vi.resetModules(); });\n',
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  deadAfterLabeledBreakReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.x = 1;\nafterEach(() => { out: { break out; delete globalThis.x; vi.resetModules(); } });\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  deadAfterNestedLabeledBreakReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.x = 1;\nafterEach(() => { out: { inner: { break out; } delete globalThis.x; vi.resetModules(); } });\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  deadAfterConditionalLabeledBreakReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.x = 1;\nafterEach(() => { out: { if (flag) break out; delete globalThis.x; vi.resetModules(); } });\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  shadowedAfterEachConst: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.x = 1;\nconst afterEach = (fn) => {};\nafterEach(() => { delete globalThis.x; vi.resetModules(); });\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  shadowedAfterEachFunction: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.x = 1;\nfunction afterEach(fn) {}\nafterEach(() => { delete globalThis.x; vi.resetModules(); });\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  shadowedAfterEachParam: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.x = 1;\nconst run = (afterEach) => { afterEach(() => { delete globalThis.x; vi.resetModules(); }); };\nrun(() => {});\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  shadowedAfterEachImport: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'import { afterEach } from "./fake";\nglobalThis.x = 1;\nafterEach(() => { delete globalThis.x; vi.resetModules(); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  shadowedAfterAllInDescribe: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'describe("s", () => { const afterAll = () => {}; globalThis.x = 1; afterAll(() => { delete globalThis.x; vi.resetModules(); }); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  unrelatedDescribeHookForTopLevel: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'globalThis.x = 1;\ndescribe("unrelated", () => { afterEach(() => { delete globalThis.x; vi.resetModules(); }); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  unrelatedDescribeHookForSiblingDescribe: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'describe("a", () => { globalThis.x = 1; });\ndescribe("unrelated", () => { afterEach(() => { delete globalThis.x; vi.resetModules(); }); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  childDescribeHookForParentDescribe: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'describe("outer", () => { globalThis.x = 1; describe("inner", () => { afterEach(() => { delete globalThis.x; vi.resetModules(); }); }); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  destructureObjectAssignGlobal: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: "({ x: globalThis.x } = { x: 1 });\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  destructureArrayAssignGlobal: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: "[globalThis.x] = [1];\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  destructureNestedAssignEnv: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: '({ a: [process.env.TOKEN] } = { a: ["x"] });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-env-restore-in-teardown",
    ],
  },
  forOfRightMutation: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: "for (const x of (globalThis.x = [1])) { void x; }\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  forInRightMutation: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: "for (const k in (globalThis.x = { a: 1 })) { void k; }\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  forOfLeftMutation: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: "for (globalThis.x of [1, 2]) {}\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  forInLeftDestructureMutation: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: "for ([globalThis.x] in { a: 1 }) {}\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  doWhileTestMutation: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: "do {} while ((globalThis.x = 1) && false);\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  wholeProcessEnvReplace: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: 'process.env = { NODE_ENV: "test" };\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-env-restore-in-teardown",
    ],
  },
  wholeProcessEnvDeleteInTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'process.env.A = "1";\nafterEach(() => { delete process.env; vi.resetModules(); });\n',
    },
    codes: ["missing-env-restore-in-teardown"],
  },
  wholeProcessEnvReflectDelete: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: 'Reflect.deleteProperty(process, "env");\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-env-restore-in-teardown",
    ],
  },
  nonFunctionHookArgIife: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "afterEach((() => { globalThis.x = 1; return () => {}; })());\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  mockHoistedUnmockInTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.mock("./a");\nafterEach(() => { vi.unmock("./a"); vi.resetModules(); });\n',
    },
    codes: ["missing-mock-restore-in-teardown"],
  },
  doMockHoistedUnmockInTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.doMock("./a");\nafterAll(() => { vi.unmock("./a"); vi.resetModules(); });\n',
    },
    codes: ["missing-mock-restore-in-teardown"],
  },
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

it.effect(
  "fails closed on strict JSON tampering, prototype keys, bounds, and source mismatches",
  () =>
    Effect.gen(function* () {
      const validRaw = JSON.stringify(BASE_INPUT);
      const badJsonCases = [
        "{",
        `{"receiptId":"dup",${Str.slice(1)(validRaw)}`,
        `{"extra":1,${Str.slice(1)(validRaw)}`,
        `{"__proto__":{},${Str.slice(1)(validRaw)}`,
        `{"constructor":{},${Str.slice(1)(validRaw)}`,
        `{"prototype":{},${Str.slice(1)(validRaw)}`,
        JSON.stringify({
          ...BASE_INPUT,
          files: [{ ...BASE_FILE_A, passedTests: -1 }],
        }),
        JSON.stringify({
          ...BASE_INPUT,
          files: [{ ...BASE_FILE_A, passedTests: 1.5 }],
        }),
        Str.replace('"passedTests":3', '"passedTests":-0')(validRaw),
      ];
      const verdict = yield* exhaustive({
        axes: { raw: badJsonCases },
        prop: ({ raw }) =>
          Effect.sync(() => {
            const dec = C.decodeTestReceiptIntegrityInputJson(raw);
            assert.isTrue(Result.isFailure(dec), raw);
            const res = C.evaluateTestReceiptIntegritySeamJson(raw);
            assert.isFalse(res.accepted, raw);
            assert.sameMembers(violationCodes(res), ["invalid-input"], raw);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

      const mismatch = C.evaluateTestReceiptIntegritySeamWithSources({
        input: {
          ...BASE_INPUT,
          files: [BASE_FILE_A],
          requiredFiles: ["src/a.test.ts"],
          hygiene: [
            {
              filePath: "src/a.test.ts",
              inlineSource: "const clean = 1;\n",
            },
          ],
        },
        sources: [{ path: "src/a.test.ts", content: "globalThis.leak = 1;\n" }],
      });
      assert.isFalse(mismatch.accepted);
      assert.sameMembers(violationCodes(mismatch), ["source-content-mismatch"]);

      const unresolved = C.evaluateTestReceiptIntegritySeamWithSources({
        input: {
          ...BASE_INPUT,
          files: [BASE_FILE_A],
          requiredFiles: ["src/a.test.ts"],
          hygiene: [{ filePath: "src/a.test.ts" }],
        },
        sources: [{ path: "src/a.test.ts", content: null }],
      });
      assert.isFalse(unresolved.accepted);
      assert.sameMembers(violationCodes(unresolved), ["unresolved-source"]);

      const protoCases = [
        `{"__proto__":{},${Str.slice(1)(validRaw)}`,
        `{"constructor":{},${Str.slice(1)(validRaw)}`,
        `{"prototype":{},${Str.slice(1)(validRaw)}`,
      ];
      for (const raw of protoCases) {
        const res = C.evaluateTestReceiptIntegritySeamJson(raw);
        assert.isFalse(res.accepted, raw);
        assert.sameMembers(violationCodes(res), ["invalid-input"], raw);
        assert.include(res.violations[0]?.message ?? "", "forbidden key", raw);
      }

      const tooManyFiles = Array.from(
        { length: C.MAX_TEST_RECEIPT_FILES + 1 },
        (_, i) => ({
          ...BASE_FILE_A,
          filePath: `src/f${String(i)}.test.ts`,
        })
      );
      const tooManyRes = C.evaluateTestReceiptIntegritySeam({
        ...BASE_INPUT,
        files: tooManyFiles,
      });
      assert.isFalse(tooManyRes.accepted);
      assert.sameMembers(violationCodes(tooManyRes), ["invalid-input"]);
      assert.include(
        tooManyRes.violations[0]?.message ?? "",
        "files exceeds limit"
      );

      const tooLargeSource = Str.repeat(C.MAX_TEST_RECEIPT_SOURCE_CHARS + 1)(
        "a"
      );
      const tooLargeSourceRes = C.evaluateTestReceiptIntegritySeamWithSources({
        input: BASE_INPUT,
        sources: [{ path: "src/a.test.ts", content: tooLargeSource }],
      });
      assert.isFalse(tooLargeSourceRes.accepted);
      assert.sameMembers(violationCodes(tooLargeSourceRes), ["invalid-input"]);
      assert.include(
        tooLargeSourceRes.violations[0]?.message ?? "",
        "exceeds limit"
      );

      const tooLargeInline = C.evaluateTestReceiptIntegritySeam({
        ...BASE_INPUT,
        hygiene: [{ filePath: "src/a.test.ts", inlineSource: tooLargeSource }],
      });
      assert.isFalse(tooLargeInline.accepted);
      assert.sameMembers(violationCodes(tooLargeInline), ["invalid-input"]);

      const protoObj: Record<string, unknown> = {};
      Object.setPrototypeOf(protoObj, null);
      protoObj["constructor"] = {};
      assert.isTrue(
        Result.isFailure(C.decodeTestReceiptIntegrityInput(protoObj))
      );

      const blankRefusal = C.refuseTestReceiptIntegrity("");
      assert.isFalse(blankRefusal.accepted);
      assert.strictEqual(
        blankRefusal.violations[0]?.message,
        "Test receipt integrity input was refused"
      );

      assert.deepStrictEqual(
        C.testReceiptIntegritySourcePaths({
          ...BASE_INPUT,
          scanReceiptFiles: true,
          files: [BASE_FILE_A, BASE_FILE_B],
          hygiene: [{ filePath: "src/a.test.ts", sourcePath: "src/alt.ts" }],
        }),
        ["src/a.test.ts", "src/alt.ts", "src/b.test.ts"]
      );

      const dupSourcesRes = C.evaluateTestReceiptIntegritySeamWithSources({
        input: {
          ...BASE_INPUT,
          files: [BASE_FILE_A],
          requiredFiles: ["src/a.test.ts"],
          hygiene: [{ filePath: "src/a.test.ts" }],
        },
        sources: [
          { path: "src/a.test.ts", content: "const a = 1;\n" },
          { path: "src/a.test.ts", content: "globalThis.leak = 1;\n" },
        ],
      });
      assert.isFalse(dupSourcesRes.accepted);
      assert.sameMembers(violationCodes(dupSourcesRes), ["invalid-input"]);
      assert.include(
        dupSourcesRes.violations[0]?.message ?? "",
        "duplicate source path"
      );

      const multiDupA = C.evaluateTestReceiptIntegritySeamWithSources({
        input: {
          ...BASE_INPUT,
          files: [BASE_FILE_A],
          requiredFiles: ["src/a.test.ts"],
          hygiene: [{ filePath: "src/a.test.ts" }],
        },
        sources: [
          { path: "a", content: "const a = 1;\n" },
          { path: "a", content: "const a = 2;\n" },
          { path: "b", content: "const b = 1;\n" },
          { path: "b", content: "const b = 2;\n" },
        ],
      });
      const multiDupB = C.evaluateTestReceiptIntegritySeamWithSources({
        input: {
          ...BASE_INPUT,
          files: [BASE_FILE_A],
          requiredFiles: ["src/a.test.ts"],
          hygiene: [{ filePath: "src/a.test.ts" }],
        },
        sources: [
          { path: "b", content: "const b = 1;\n" },
          { path: "b", content: "const b = 2;\n" },
          { path: "a", content: "const a = 1;\n" },
          { path: "a", content: "const a = 2;\n" },
        ],
      });
      assert.isFalse(multiDupA.accepted);
      assert.strictEqual(multiDupA.verdictDigest, multiDupB.verdictDigest);
      assert.include(
        multiDupA.violations[0]?.message ?? "",
        "duplicate source paths: a, b"
      );

      const { hygiene: _unusedHygiene, ...baseWithoutHygiene } = BASE_INPUT;
      const scanNoSources = C.evaluateTestReceiptIntegritySeam({
        ...baseWithoutHygiene,
        scanReceiptFiles: true,
        files: [BASE_FILE_A],
        requiredFiles: ["src/a.test.ts"],
      });
      assert.isFalse(scanNoSources.accepted);
      assert.sameMembers(violationCodes(scanNoSources), ["unresolved-source"]);

      const scanAltSourceNoDisk = C.evaluateTestReceiptIntegritySeam({
        ...BASE_INPUT,
        scanReceiptFiles: true,
        files: [BASE_FILE_A],
        requiredFiles: ["src/a.test.ts"],
        hygiene: [
          {
            filePath: "src/a.test.ts",
            sourcePath: "src/b.ts",
            inlineSource: "const clean = 1;\n",
          },
        ],
      });
      assert.isFalse(scanAltSourceNoDisk.accepted);
      assert.sameMembers(violationCodes(scanAltSourceNoDisk), [
        "unresolved-source",
      ]);

      const scanAltSourceWithLeakingActual =
        C.evaluateTestReceiptIntegritySeamWithSources({
          input: {
            ...BASE_INPUT,
            scanReceiptFiles: true,
            files: [BASE_FILE_A],
            requiredFiles: ["src/a.test.ts"],
            hygiene: [
              {
                filePath: "src/a.test.ts",
                sourcePath: "src/b.ts",
              },
            ],
          },
          sources: [
            { path: "src/b.ts", content: "const clean = 1;\n" },
            { path: "src/a.test.ts", content: "globalThis.leak = 1;\n" },
          ],
        });
      assert.isFalse(scanAltSourceWithLeakingActual.accepted);
      assert.sameMembers(violationCodes(scanAltSourceWithLeakingActual), [
        "missing-module-reset-in-teardown",
        "missing-global-restore-in-teardown",
      ]);

      const incoherentStatuses: ReadonlyArray<C.TestReceiptFileEntry> = [
        {
          ...BASE_FILE_A,
          filePath: "src/s1.test.ts",
          status: "skipped",
          totalTests: 2,
          passedTests: 1,
          skippedTests: 1,
          executedAssertions: 2,
          assertionCount: 2,
        },
        {
          ...BASE_FILE_A,
          filePath: "src/s2.test.ts",
          status: "skipped",
          totalTests: 0,
          passedTests: 0,
          skippedTests: 0,
          executedAssertions: 0,
          assertionCount: 0,
        },
        {
          ...BASE_FILE_A,
          filePath: "src/t1.test.ts",
          status: "todo",
          totalTests: 1,
          passedTests: 1,
          todoTests: 0,
          executedAssertions: 1,
          assertionCount: 1,
        },
        {
          ...BASE_FILE_A,
          filePath: "src/p1.test.ts",
          status: "pending",
          totalTests: 1,
          passedTests: 1,
          pendingTests: 0,
          executedAssertions: 1,
          assertionCount: 1,
        },
        {
          ...BASE_FILE_A,
          filePath: "src/f1.test.ts",
          status: "failed",
          totalTests: 1,
          passedTests: 1,
          failedTests: 0,
          executedAssertions: 1,
          assertionCount: 1,
        },
      ];
      for (const entry of incoherentStatuses) {
        const res = C.evaluateTestReceiptIntegritySeam({
          schemaVersion: C.TEST_RECEIPT_INTEGRITY_SCHEMA_VERSION,
          receiptId: `incoherent-${entry.filePath}`,
          files: [entry],
          requiredFiles: [],
        });
        assert.isFalse(res.accepted, entry.filePath);
        assert.include(
          violationCodes(res),
          "inconsistent-test-counts",
          entry.filePath
        );
        assert.strictEqual(res.totals.passedTests, 0, entry.filePath);
        assert.strictEqual(res.totals.executedAssertions, 0, entry.filePath);
        assert.include(violationCodes(res), "vacuous-receipt", entry.filePath);
      }

      const mixedTotals = C.evaluateTestReceiptIntegritySeam({
        schemaVersion: C.TEST_RECEIPT_INTEGRITY_SCHEMA_VERSION,
        receiptId: "mixed-totals",
        parserPolicy: {
          minExecutedPassedTests: 2,
          minExecutedAssertions: 3,
          requireExecutedCountsOnPassed: true,
        },
        requiredFiles: [],
        files: [
          {
            filePath: "src/good.test.ts",
            status: "passed",
            totalTests: 2,
            passedTests: 2,
            failedTests: 0,
            skippedTests: 0,
            todoTests: 0,
            pendingTests: 0,
            executedAssertions: 3,
          },
          {
            filePath: "src/bad-sum.test.ts",
            status: "passed",
            totalTests: 99,
            passedTests: 5,
            failedTests: 0,
            skippedTests: 0,
            todoTests: 0,
            pendingTests: 0,
            executedAssertions: 10,
          },
          {
            filePath: "src/short.test.ts",
            status: "passed",
            totalTests: 1,
            passedTests: 1,
            failedTests: 0,
            skippedTests: 0,
            todoTests: 0,
            pendingTests: 0,
            executedAssertions: 5,
          },
        ],
      });
      assert.isFalse(mixedTotals.accepted);
      assert.strictEqual(mixedTotals.totals.passedTests, 2);
      assert.strictEqual(mixedTotals.totals.executedAssertions, 3);

      const dupFile1: C.TestReceiptFileEntry = {
        ...BASE_FILE_A,
        passedTests: 3,
        totalTests: 3,
        executedAssertions: 5,
        assertionCount: 5,
      };
      const dupFile2: C.TestReceiptFileEntry = {
        ...BASE_FILE_A,
        passedTests: 1,
        totalTests: 1,
        executedAssertions: 1,
        assertionCount: 1,
      };
      const dupFilesA = C.evaluateTestReceiptIntegritySeam({
        schemaVersion: C.TEST_RECEIPT_INTEGRITY_SCHEMA_VERSION,
        receiptId: "dup-files",
        files: [dupFile1, dupFile2],
        requiredFiles: ["src/a.test.ts"],
      });
      const dupFilesB = C.evaluateTestReceiptIntegritySeam({
        schemaVersion: C.TEST_RECEIPT_INTEGRITY_SCHEMA_VERSION,
        receiptId: "dup-files",
        files: [dupFile2, dupFile1],
        requiredFiles: ["src/a.test.ts"],
      });
      assert.isFalse(dupFilesA.accepted);
      assert.strictEqual(dupFilesA.verdictDigest, dupFilesB.verdictDigest);
      assert.deepStrictEqual(dupFilesA.totals, dupFilesB.totals);

      const dupHyg1: C.TestFileHygieneRecord = {
        filePath: "src/a.test.ts",
        inlineSource: "const clean = 1;\n",
      };
      const dupHyg2: C.TestFileHygieneRecord = {
        filePath: "src/a.test.ts",
        inlineSource: "globalThis.leak = 1;\n",
      };
      const dupHygA = C.evaluateTestReceiptIntegritySeam({
        schemaVersion: C.TEST_RECEIPT_INTEGRITY_SCHEMA_VERSION,
        receiptId: "dup-hyg",
        files: [BASE_FILE_A],
        requiredFiles: ["src/a.test.ts"],
        hygiene: [dupHyg1, dupHyg2],
      });
      const dupHygB = C.evaluateTestReceiptIntegritySeam({
        schemaVersion: C.TEST_RECEIPT_INTEGRITY_SCHEMA_VERSION,
        receiptId: "dup-hyg",
        files: [BASE_FILE_A],
        requiredFiles: ["src/a.test.ts"],
        hygiene: [dupHyg2, dupHyg1],
      });
      assert.isFalse(dupHygA.accepted);
      assert.strictEqual(dupHygA.verdictDigest, dupHygB.verdictDigest);
      assert.deepStrictEqual(dupHygA.totals, dupHygB.totals);
    })
);
