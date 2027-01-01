import * as Result from "effect/Result";

import type { ScopedMutationHit } from "./ast-helpers.ts";
import type {
  TestFileHygieneRecord,
  TestReceiptFileEntry,
  TestReceiptIntegrityFinding,
  TestReceiptIntegrityInput,
  TestReceiptIntegritySource,
  TestReceiptIntegrityTotals,
  TestReceiptIntegrityVerdict,
} from "./schema.ts";

export const pushWeakPolicy = (
  violations: Array<TestReceiptIntegrityFinding>
): void => {
  violations.push({
    code: "weak-parser-policy",
    filePath: "<parser-policy>",
    message:
      "CI receipt parser policy must require minExecutedPassedTests >= 1, minExecutedAssertions >= 1, and requireExecutedCountsOnPassed === true",
  });
};

export const pushDupReq = (
  violations: Array<TestReceiptIntegrityFinding>,
  req: string
): void => {
  violations.push({
    code: "duplicate-required-file",
    filePath: req,
    message: `Duplicate required file entry: ${req}`,
  });
};

export const pushEmptyReceipt = (
  violations: Array<TestReceiptIntegrityFinding>
): void => {
  violations.push({
    code: "empty-receipt",
    filePath: "<receipt>",
    message: "Test receipt contains zero files",
  });
};

export const pushDupFile = (
  violations: Array<TestReceiptIntegrityFinding>,
  filePath: string
): void => {
  violations.push({
    code: "duplicate-file-receipt",
    filePath,
    message: `Duplicate file receipt: ${filePath}`,
  });
};

export const pushDupHygiene = (
  violations: Array<TestReceiptIntegrityFinding>,
  filePath: string
): void => {
  violations.push({
    code: "duplicate-hygiene-record",
    filePath,
    message: `Duplicate hygiene record for ${filePath}`,
  });
};

export const pushCountMismatch = (
  violations: Array<TestReceiptIntegrityFinding>,
  file: TestReceiptFileEntry,
  sumCounts: number
): void => {
  violations.push({
    code: "inconsistent-test-counts",
    filePath: file.filePath,
    message: `Count mismatch for ${file.filePath}: sum(${String(sumCounts)}) !== totalTests(${String(file.totalTests)})`,
  });
};

export const pushAssertionMismatch = (
  violations: Array<TestReceiptIntegrityFinding>,
  file: TestReceiptFileEntry
): void => {
  violations.push({
    code: "inconsistent-test-counts",
    filePath: file.filePath,
    message: `Assertion count mismatch for ${file.filePath}: assertionCount(${String(file.assertionCount)}) !== executedAssertions(${String(file.executedAssertions)})`,
  });
};

export const pushFailedMarkedPassed = (
  violations: Array<TestReceiptIntegrityFinding>,
  file: TestReceiptFileEntry
): void => {
  violations.push({
    code: "failed-tests-marked-passed",
    filePath: file.filePath,
    message: `File ${file.filePath} claims status "passed" with ${String(file.failedTests)} failed tests`,
  });
};

export const pushFileFailed = (
  violations: Array<TestReceiptIntegrityFinding>,
  file: TestReceiptFileEntry
): void => {
  violations.push({
    code: "file-status-failed",
    filePath: file.filePath,
    message: `File ${file.filePath} failed (${String(file.failedTests)} failed tests)`,
  });
};

export const pushSkippedInconsistent = (
  violations: Array<TestReceiptIntegrityFinding>,
  file: TestReceiptFileEntry
): void => {
  violations.push({
    code: "inconsistent-test-counts",
    filePath: file.filePath,
    message: `File ${file.filePath} reports status "skipped" with ${String(file.skippedTests)} skipped and ${String(file.passedTests)} passed tests`,
  });
};

export const pushPassedUnderMin = (
  violations: Array<TestReceiptIntegrityFinding>,
  kind: "skipped" | "todo" | "zero",
  file: TestReceiptFileEntry,
  minPassed: number
): void => {
  if (kind === "skipped") {
    violations.push({
      code: "skipped-only-passed-file",
      filePath: file.filePath,
      message: `File ${file.filePath} reports status "passed" with only skipped tests (${String(file.skippedTests)} skipped, 0 executed)`,
    });
    return;
  }
  if (kind === "todo") {
    violations.push({
      code: "todo-only-passed-file",
      filePath: file.filePath,
      message: `File ${file.filePath} reports status "passed" with only todo tests (${String(file.todoTests)} todo, 0 executed)`,
    });
    return;
  }
  violations.push({
    code: "zero-executed-passed-tests",
    filePath: file.filePath,
    message: `File ${file.filePath} reports status "passed" with ${String(file.passedTests)} executed passed tests (required >= ${String(minPassed)})`,
  });
};

export const pushLowAssertions = (
  violations: Array<TestReceiptIntegrityFinding>,
  file: TestReceiptFileEntry,
  minAssertions: number
): void => {
  violations.push({
    code: "insufficient-executed-assertions",
    filePath: file.filePath,
    message: `File ${file.filePath} reports status "passed" with ${String(file.executedAssertions)} executed assertions (required >= ${String(minAssertions)})`,
  });
};

export const pushMissingRequired = (
  violations: Array<TestReceiptIntegrityFinding>,
  req: string
): void => {
  violations.push({
    code: "missing-required-file",
    filePath: req,
    message: `Required test file is missing from receipt: ${req}`,
  });
};

export const pushVacuousReceipt = (
  violations: Array<TestReceiptIntegrityFinding>,
  validPassedTests: number,
  validExecutedAssertions: number
): void => {
  violations.push({
    code: "vacuous-receipt",
    filePath: "<receipt>",
    message: `Receipt executed ${String(validPassedTests)} coherent passed tests and ${String(validExecutedAssertions)} assertions across valid passed files (require >= 1 each)`,
  });
};

export const primHygiene = (
  rec: TestFileHygieneRecord,
  lookupPath: string,
  shared: boolean,
  input: {
    readonly sourceMap: ReadonlyMap<string, string | null> | undefined;
    readonly scanReceiptFiles: boolean;
    readonly violations: Array<TestReceiptIntegrityFinding>;
  }
) => ({
  filePath: rec.filePath,
  lookupPath,
  inlineSource: rec.inlineSource,
  shared,
  declaredMutations: rec.declaredMutations ?? [],
  declaredResets: rec.declaredResets ?? [],
  teardownHook: rec.teardownHook,
  sourceMap: input.sourceMap,
  scanReceiptFiles: input.scanReceiptFiles,
  violations: input.violations,
});

export const actHygiene = (
  filePath: string,
  shared: boolean,
  input: {
    readonly sourceMap: ReadonlyMap<string, string | null> | undefined;
    readonly violations: Array<TestReceiptIntegrityFinding>;
  }
) => ({
  filePath,
  lookupPath: filePath,
  inlineSource: undefined,
  shared,
  declaredMutations: [],
  declaredResets: [],
  teardownHook: undefined,
  sourceMap: input.sourceMap,
  scanReceiptFiles: true,
  violations: input.violations,
});

export const makeTotals = (
  files: number,
  requiredFiles: number,
  passedTests: number,
  sums: SumsAcc,
  executedAssertions: number,
  hygieneStats: {
    readonly checkedHygieneFiles: ReadonlyArray<string>;
    readonly sharedWorkerFiles: number;
    readonly mutatingFiles: number;
  }
): TestReceiptIntegrityTotals => ({
  files,
  requiredFiles,
  passedTests,
  failedTests: sums.failed,
  skippedTests: sums.skipped,
  todoTests: sums.todo,
  pendingTests: sums.pending,
  executedAssertions,
  hygieneFiles: hygieneStats.checkedHygieneFiles.length,
  sharedWorkerFiles: hygieneStats.sharedWorkerFiles,
  mutatingFiles: hygieneStats.mutatingFiles,
});

export interface SumsAcc {
  passed: number;
  failed: number;
  skipped: number;
  todo: number;
  pending: number;
  assertions: number;
}

export const newSums = (): SumsAcc => ({
  passed: 0,
  failed: 0,
  skipped: 0,
  todo: 0,
  pending: 0,
  assertions: 0,
});

export const setSums = (
  s: SumsAcc,
  passed: number,
  failed: number,
  skipped: number,
  todo: number,
  pending: number,
  assertions: number
): void => {
  s.passed = passed;
  s.failed = failed;
  s.skipped = skipped;
  s.todo = todo;
  s.pending = pending;
  s.assertions = assertions;
};

export const createEntries = (
  decode: (
    u: unknown
  ) => Result.Result<TestReceiptIntegrityInput, { readonly message: string }>,
  decodeJson: (s: string) => Result.Result<TestReceiptIntegrityInput, string>,
  checkSrcBounds: (
    sources: ReadonlyArray<TestReceiptIntegritySource>
  ) => string | undefined,
  refuse: (msg: string) => TestReceiptIntegrityVerdict,
  evalVal: (
    input: TestReceiptIntegrityInput,
    sources: ReadonlyArray<TestReceiptIntegritySource> | undefined
  ) => TestReceiptIntegrityVerdict
) => ({
  evaluate: (raw: unknown): TestReceiptIntegrityVerdict =>
    evaluateSeamEntry(raw, decode, refuse, evalVal),
  evaluateJson: (raw: string): TestReceiptIntegrityVerdict =>
    evaluateSeamJsonEntry(raw, decodeJson, refuse, evalVal),
  evaluateWithSources: (args: {
    readonly input: TestReceiptIntegrityInput;
    readonly sources: ReadonlyArray<TestReceiptIntegritySource>;
  }): TestReceiptIntegrityVerdict =>
    evaluateSeamWithSourcesEntry(args, decode, checkSrcBounds, refuse, evalVal),
});

export const pushHoisted = (
  hoistedLines: ReadonlyArray<number>,
  mutations: Array<ScopedMutationHit>
): void => {
  for (const line of hoistedLines) {
    mutations.push({
      kind: "vi-hoisted-mock",
      target: null,
      line,
      suitePath: "",
    });
  }
};

export const trackOversized = (
  oversized: Map<string, number>,
  path: string,
  len: number
): void => {
  const prev = oversized.get(path) ?? 0;
  if (len > prev) oversized.set(path, len);
};

export const sumFileCounts = (f: TestReceiptFileEntry): number =>
  f.passedTests +
  f.failedTests +
  f.skippedTests +
  f.todoTests +
  f.pendingTests;

export const isSafeFileSum = (f: TestReceiptFileEntry, sumCounts: number) =>
  Number.isSafeInteger(f.passedTests + f.failedTests) &&
  Number.isSafeInteger(f.skippedTests + f.todoTests) &&
  Number.isSafeInteger(sumCounts);

export const evaluateSeamEntry = (
  raw: unknown,
  decode: (
    u: unknown
  ) => Result.Result<TestReceiptIntegrityInput, { readonly message: string }>,
  refuse: (msg: string) => TestReceiptIntegrityVerdict,
  evalVal: (
    input: TestReceiptIntegrityInput,
    sources: ReadonlyArray<TestReceiptIntegritySource> | undefined
  ) => TestReceiptIntegrityVerdict
): TestReceiptIntegrityVerdict => {
  const decoded = decode(raw);
  if (Result.isFailure(decoded)) return refuse(decoded.failure.message);
  return evalVal(decoded.success, undefined);
};

export const evaluateSeamJsonEntry = (
  raw: string,
  decodeJson: (s: string) => Result.Result<TestReceiptIntegrityInput, string>,
  refuse: (msg: string) => TestReceiptIntegrityVerdict,
  evalVal: (
    input: TestReceiptIntegrityInput,
    sources: ReadonlyArray<TestReceiptIntegritySource> | undefined
  ) => TestReceiptIntegrityVerdict
): TestReceiptIntegrityVerdict => {
  const decoded = decodeJson(raw);
  if (Result.isFailure(decoded)) return refuse(decoded.failure);
  return evalVal(decoded.success, undefined);
};

export const evaluateSeamWithSourcesEntry = (
  args: {
    readonly input: TestReceiptIntegrityInput;
    readonly sources: ReadonlyArray<TestReceiptIntegritySource>;
  },
  decode: (
    u: unknown
  ) => Result.Result<TestReceiptIntegrityInput, { readonly message: string }>,
  checkSrcBounds: (
    sources: ReadonlyArray<TestReceiptIntegritySource>
  ) => string | undefined,
  refuse: (msg: string) => TestReceiptIntegrityVerdict,
  evalVal: (
    input: TestReceiptIntegrityInput,
    sources: ReadonlyArray<TestReceiptIntegritySource> | undefined
  ) => TestReceiptIntegrityVerdict
): TestReceiptIntegrityVerdict => {
  const decoded = decode(args.input);
  if (Result.isFailure(decoded)) return refuse(decoded.failure.message);
  const sourceBoundsErr = checkSrcBounds(args.sources);
  if (sourceBoundsErr !== undefined)
    return refuse(`Invalid test-receipt-integrity sources: ${sourceBoundsErr}`);
  return evalVal(decoded.success, args.sources);
};
