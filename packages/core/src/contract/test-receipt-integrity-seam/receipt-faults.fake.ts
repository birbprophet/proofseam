import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";

import {
  BASE_FILE_A,
  BASE_FILE_B,
  BASE_INPUT,
  CLEAN_SOURCE_CASES,
  CLEAN_SOURCE_NAMES,
  violationCodes,
} from "./fixtures.fake.ts";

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
