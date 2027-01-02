import * as Arr from "effect/Array";

import { canonicalJson } from "../receipt.ts";
import { kit } from "../text.ts";
import { evalOps as Ev } from "./eval-helpers.ts";
import { evaluateHygiene } from "./hygiene.ts";
import {
  buildVerdict,
  checkSourcesBounds,
  computeTestReceiptIntegrityInputDigest,
  computeTestReceiptIntegritySourcesDigest,
  decodeTestReceiptIntegrityInput,
  decodeTestReceiptIntegrityInputJson,
  refuseTestReceiptIntegrity,
} from "./input.ts";
import { msgOps as M } from "./receipt-messages.ts";
import * as Sch from "./schema.ts";

const { canonicalFileEntry, sortStrings } = Sch;
type Fnd = Sch.TestReceiptIntegrityFinding;
type Inp = Sch.TestReceiptIntegrityInput;
type Src = Sch.TestReceiptIntegritySource;
type Vrd = Sch.TestReceiptIntegrityVerdict;

const evaluateValidated = (
  input: Inp,
  sources: ReadonlyArray<Src> | undefined
): Vrd => {
  const inputDigest = computeTestReceiptIntegrityInputDigest(input);
  const sourcesDigest =
    sources === undefined
      ? null
      : computeTestReceiptIntegritySourcesDigest(sources);
  const sourceMap =
    sources === undefined
      ? undefined
      : new Map(Arr.map(sources, (s) => [s.path, s.content] as const));
  const violations: Array<Fnd> = [];

  let minPassed = 1;
  let minAssertions = 1;
  if (input.parserPolicy !== undefined) {
    const p = input.parserPolicy;
    if (
      p.minExecutedPassedTests < 1 ||
      p.minExecutedAssertions < 1 ||
      p.requireExecutedCountsOnPassed !== true
    ) {
      M.pushWeakPolicy(violations);
    }
    minPassed = Math.max(1, p.minExecutedPassedTests);
    minAssertions = Math.max(1, p.minExecutedAssertions);
  }

  const requiredSet = new Set<string>();
  for (const req of sortStrings(input.requiredFiles ?? [])) {
    if (requiredSet.has(req)) {
      M.pushDupReq(violations, req);
    } else requiredSet.add(req);
  }
  if (input.files.length === 0) {
    M.pushEmptyReceipt(violations);
  }

  const sortedFiles = kit.sortBy(input.files, (f) =>
    canonicalJson([f.filePath, canonicalJson(canonicalFileEntry(f))])
  );
  const seenFiles = new Set<string>();
  const checkedFiles: Array<string> = [];
  const sums = M.newSums();
  let validPassedTests = 0;
  let validExecutedAssertions = 0;

  for (const file of sortedFiles) {
    if (seenFiles.has(file.filePath)) {
      M.pushDupFile(violations, file.filePath);
      continue;
    }
    seenFiles.add(file.filePath);
    checkedFiles.push(file.filePath);

    const nextPassed = sums.passed + file.passedTests;
    const nextFailed = sums.failed + file.failedTests;
    const nextSkipped = sums.skipped + file.skippedTests;
    const nextTodo = sums.todo + file.todoTests;
    const nextPending = sums.pending + file.pendingTests;
    const nextAssertions = sums.assertions + file.executedAssertions;
    if (
      !Number.isSafeInteger(nextPassed) ||
      !Number.isSafeInteger(nextFailed) ||
      !Number.isSafeInteger(nextSkipped) ||
      !Number.isSafeInteger(nextTodo) ||
      !Number.isSafeInteger(nextPending) ||
      !Number.isSafeInteger(nextAssertions)
    ) {
      return refuseTestReceiptIntegrity(
        `Aggregate test counts overflow safe integer bounds at ${file.filePath}`
      );
    }
    M.setSums(
      sums,
      nextPassed,
      nextFailed,
      nextSkipped,
      nextTodo,
      nextPending,
      nextAssertions
    );

    const sumCounts = M.sumFileCounts(file);
    const sumMatchesTotal =
      M.isSafeFileSum(file, sumCounts) && sumCounts === file.totalTests;
    if (!sumMatchesTotal) M.pushCountMismatch(violations, file, sumCounts);
    const assertionMatches =
      file.assertionCount === undefined ||
      file.assertionCount === file.executedAssertions;
    if (!assertionMatches) M.pushAssertionMismatch(violations, file);

    const isRequired = file.required === true || requiredSet.has(file.filePath);
    if (file.status === "passed" && file.failedTests > 0) {
      M.pushFailedMarkedPassed(violations, file);
    } else if (file.status === "failed" || file.failedTests > 0) {
      M.pushFileFailed(violations, file);
    }

    if (
      file.status === "skipped" &&
      (file.skippedTests === 0 || file.passedTests > 0)
    ) {
      M.pushSkippedInconsistent(violations, file);
    } else Ev.checkNonSkippedStatusConsistency(file, violations);

    if (file.status === "passed") {
      if (file.passedTests < minPassed) {
        if (
          file.passedTests === 0 &&
          file.skippedTests > 0 &&
          file.failedTests === 0 &&
          file.todoTests === 0 &&
          file.pendingTests === 0
        ) {
          M.pushPassedUnderMin(violations, "skipped", file, minPassed);
        } else if (
          file.passedTests === 0 &&
          file.todoTests > 0 &&
          file.failedTests === 0 &&
          file.skippedTests === 0 &&
          file.pendingTests === 0
        ) {
          M.pushPassedUnderMin(violations, "todo", file, minPassed);
        } else {
          M.pushPassedUnderMin(violations, "zero", file, minPassed);
        }
      }
      if (file.executedAssertions < minAssertions) {
        M.pushLowAssertions(violations, file, minAssertions);
      }
      if (
        sumMatchesTotal &&
        assertionMatches &&
        file.failedTests === 0 &&
        file.passedTests >= minPassed &&
        file.executedAssertions >= minAssertions
      ) {
        validPassedTests += file.passedTests;
        validExecutedAssertions += file.executedAssertions;
      }
    } else Ev.checkNonPassedFile(file, isRequired, minAssertions, violations);
  }

  for (const req of requiredSet) {
    if (!seenFiles.has(req)) {
      M.pushMissingRequired(violations, req);
    }
  }
  if (
    input.files.length > 0 &&
    (validPassedTests < 1 || validExecutedAssertions < 1)
  ) {
    M.pushVacuousReceipt(violations, validPassedTests, validExecutedAssertions);
  }

  const hygieneStats = evaluateHygiene({
    records: Ev.buildAllHygieneRecords(input, seenFiles),
    pool: input.workerPool,
    sourceMap,
    scanReceiptFiles: input.scanReceiptFiles === true,
    receiptFileSet: seenFiles,
    violations,
  });

  return buildVerdict({
    receiptId: input.receiptId,
    inputDigest,
    sourcesDigest,
    checkedFiles,
    checkedHygieneFiles: hygieneStats.checkedHygieneFiles,
    totals: M.makeTotals(
      seenFiles.size,
      requiredSet.size,
      validPassedTests,
      sums,
      validExecutedAssertions,
      hygieneStats
    ),
    violations,
  });
};

const entries = M.createEntries(
  decodeTestReceiptIntegrityInput,
  decodeTestReceiptIntegrityInputJson,
  checkSourcesBounds,
  refuseTestReceiptIntegrity,
  evaluateValidated
);
export const evaluateTestReceiptIntegritySeam = entries.evaluate;
export const evaluateTestReceiptIntegritySeamJson = entries.evaluateJson;
export const evaluateTestReceiptIntegritySeamWithSources =
  entries.evaluateWithSources;
