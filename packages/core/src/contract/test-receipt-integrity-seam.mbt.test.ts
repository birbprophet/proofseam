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
        'import { afterAll, expect, it, vi } from "vitest";\nvi.mock("./dep");\nit("y", () => { expect(2).toBe(2); });\nafterAll(() => { vi.restoreAllMocks(); vi.resetModules(); });\n',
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
  globalDefineExplicitRestore:
    'Object.defineProperty(globalThis, "bar", { value: 1 });\nafterAll(() => { delete globalThis.bar; vi.resetModules(); });\n',
  envAssignExplicitRestore:
    'process.env.TOKEN = "abc";\nafterEach(() => { delete process.env.TOKEN; vi.resetModules(); });\n',
  mockWithUnmock:
    'vi.mock("./dep");\nafterEach(() => { vi.unmock("./dep"); vi.resetModules(); });\n',
  doMockWithRestore:
    'vi.doMock("./dep");\nafterEach(() => { vi.restoreAllMocks(); vi.resetModules(); });\n',
  hoistedWithMockAndReset:
    'const h = vi.hoisted(() => ({ x: 1 }));\nvi.mock("./dep", () => h);\nafterEach(() => { vi.restoreAllMocks(); vi.resetModules(); });\n',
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
  "globalDefineExplicitRestore",
  "envAssignExplicitRestore",
  "mockWithUnmock",
  "doMockWithRestore",
  "hoistedWithMockAndReset",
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
            declaredResets: [
              "reset-modules",
              "unstub-all-globals",
              "unstub-all-envs",
            ],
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
  belowPolicyMinPassed: ["zero-executed-passed-tests"],
  zeroAssertionsOnPassed: [
    "insufficient-executed-assertions",
    "vacuous-receipt",
  ],
  zeroAssertionsOnNonPassedWithPassedTests: [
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
  countSumMismatch: ["inconsistent-test-counts"],
  assertionCountMismatch: ["inconsistent-test-counts"],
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
  "envAssignNoReset",
  "stubGlobalNoReset",
  "stubGlobalOnlyResetModules",
  "stubEnvOnlyResetModules",
  "spyGlobalOnlyResetModules",
  "mockOnlyResetModules",
  "doMockNoReset",
  "hoistedMockNoReset",
  "commentedOutReset",
  "deadIfFalseReset",
  "deadIfZeroReset",
  "deadIfNotTrueReset",
  "deadAndShortCircuitReset",
  "deadOrShortCircuitReset",
  "deadAfterReturnReset",
  "deadTernaryReset",
  "conditionalDynamicIfReset",
  "resetInsideTryBlock",
  "resetInsideDeferredFn",
  "resetOutsideTeardown",
  "declaredMutationWithoutHook",
  "declaredMutationMissingReset",
  "declaredResetCannotMaskBadSource",
  "declaredGlobalRestoreNoTarget",
  "declaredEnvRestoreNoTarget",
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
      declaredResets: ["reset-modules", "restore-all-mocks"],
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-mock-restore-in-teardown",
    ],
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
    })
);
