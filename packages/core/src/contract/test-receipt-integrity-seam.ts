import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import { isPlainRecord } from "./seam-value.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  astOps,
  type ExecCtx,
  type ScopedResetHit,
} from "./test-receipt-integrity-seam/ast-helpers.ts";
import {
  evalOps as Ev,
  type HygieneSourceInput,
  type MutationHitInfo,
} from "./test-receipt-integrity-seam/eval-helpers.ts";
import { msgOps as M } from "./test-receipt-integrity-seam/receipt-messages.ts";
import { savedOps } from "./test-receipt-integrity-seam/saved-originals.ts";
import { scanCoreOps } from "./test-receipt-integrity-seam/scanner-core.ts";
import * as Sch from "./test-receipt-integrity-seam/schema.ts";
import { digestOf, type Sha256Digest as H, kit, sha256Digest } from "./text.ts";

const { downgrade, suiteCovers } = astOps;
const { isSavedOriginalRestore } = savedOps;

export {
  GlobalOrMockMutationKind,
  MAX_TEST_RECEIPT_FILES,
  MAX_TEST_RECEIPT_PATH_LENGTH,
  MAX_TEST_RECEIPT_REQUIRED_FILES,
  MAX_TEST_RECEIPT_SOURCE_CHARS,
  MAX_TEST_RECEIPT_SOURCES,
  MAX_TEST_RECEIPT_TOTAL_DIAGNOSTICS,
  TEST_RECEIPT_INTEGRITY_SCHEMA_VERSION,
  TeardownHookKind,
  TeardownResetKind,
  TestFileHygieneRecord,
  TestReceiptFileEntry,
  TestReceiptFileStatus,
  TestReceiptIntegrityFinding,
  TestReceiptIntegrityInput,
  type TestReceiptIntegritySource,
  TestReceiptIntegrityTotals,
  TestReceiptIntegrityVerdict,
  TestReceiptIntegrityViolationCode,
  TestReceiptParserPolicy,
  TestReceiptRepoPath,
  TestReceiptWorkerPool,
  type TestSourceHygieneScan,
  type TestSourceMutationHit,
  type TestSourceResetHit,
  testReceiptIntegritySourcePaths,
} from "./test-receipt-integrity-seam/schema.ts";

const {
  FORBIDDEN_KEYS,
  MAX_TEST_RECEIPT_FILES,
  MAX_TEST_RECEIPT_SOURCE_CHARS,
  MAX_TEST_RECEIPT_SOURCES,
  MAX_TEST_RECEIPT_TOTAL_DIAGNOSTICS,
  canonicalFileEntry,
  sortStrings,
} = Sch;

type Fnd = Sch.TestReceiptIntegrityFinding;
type Inp = Sch.TestReceiptIntegrityInput;
type Src = Sch.TestReceiptIntegritySource;
type Vrd = Sch.TestReceiptIntegrityVerdict;

const findForbiddenKey = (
  value: unknown,
  seen: WeakSet<object>
): string | undefined => {
  if (typeof value !== "object" || value === null || seen.has(value))
    return undefined;
  seen.add(value);
  if (Arr.isArray(value)) {
    for (let i = 0; i < value.length; i += 1) {
      const hit = findForbiddenKey(value[i], seen);
      if (hit !== undefined) return hit;
    }
    return undefined;
  }
  for (const name of Object.getOwnPropertyNames(value)) {
    if (FORBIDDEN_KEYS.has(name)) return name;
    const hit = findForbiddenKey(
      Object.getOwnPropertyDescriptor(value, name)?.value,
      seen
    );
    if (hit !== undefined) return hit;
  }
  return undefined;
};

const checkRawBounds = (raw: unknown): string | undefined => {
  if (!isPlainRecord(raw)) return "input must be a plain JSON object";
  const forbidden = findForbiddenKey(raw, new WeakSet());
  if (forbidden !== undefined) return `forbidden key in input: ${forbidden}`;
  const files = raw["files"];
  if (Arr.isArray(files) && files.length > MAX_TEST_RECEIPT_FILES) {
    return `files exceeds limit (${String(files.length)} > ${String(MAX_TEST_RECEIPT_FILES)})`;
  }
  return Ev.checkRawRestBounds(
    raw,
    (inline) => inline.length > MAX_TEST_RECEIPT_SOURCE_CHARS
  );
};

const checkSourcesBounds = (sources: ReadonlyArray<Src>) => {
  if (sources.length > MAX_TEST_RECEIPT_SOURCES) {
    return `sources exceeds limit (${String(sources.length)} > ${String(MAX_TEST_RECEIPT_SOURCES)})`;
  }
  const seen = new Set<string>();
  const duplicates = new Set<string>();
  const oversized = new Map<string, number>();
  for (const s of sources) {
    if (seen.has(s.path)) {
      duplicates.add(s.path);
    } else seen.add(s.path);
    if (s.content !== null && s.content.length > MAX_TEST_RECEIPT_SOURCE_CHARS)
      M.trackOversized(oversized, s.path, s.content.length);
  }
  return Ev.formatSourceBoundsErr(duplicates, oversized);
};

export const decodeTestReceiptIntegrityInput = (raw: unknown) => {
  const boundsErr = checkRawBounds(raw);
  if (boundsErr !== undefined) {
    return Result.fail({
      message: `Invalid test-receipt-integrity input: ${boundsErr}`,
    });
  }
  return Result.mapError(Ev.decodeRawInput(raw), (e) => ({
    message: `Invalid test-receipt-integrity input: ${e.message}`,
  }));
};

export const decodeTestReceiptIntegrityInputJson = (
  raw: string
): Result.Result<Inp, string> => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  return Result.mapError(
    decodeTestReceiptIntegrityInput(parsed.success),
    (e) => e.message
  );
};

const digestSourceContent = (content: string): H => {
  if (content.isWellFormed()) return sha256Digest(content);
  const units: Array<number> = [];
  for (let idx = 0; idx < content.length; idx += 1) {
    units.push(Option.getOrElse(Str.charCodeAt(idx)(content), () => -1));
  }
  return digestOf("test-receipt-integrity-malformed-utf16/1", units);
};

const canonicalHygieneRecord = (h: Sch.TestFileHygieneRecord) =>
  Sch.schOps.canonicalHygieneRecord(h, digestSourceContent);

export const computeTestReceiptIntegrityInputDigest = (input: Inp): H => {
  const box = {
    data: {
      files: kit.sortBy(Arr.map(input.files, canonicalFileEntry), (f) =>
        canonicalJson([f.filePath, canonicalJson(f)])
      ),
    },
  };
  return Ev.digestInputWithFiles(input, box.data.files, digestSourceContent);
};

export const computeTestReceiptIntegritySourcesDigest = (
  sources: ReadonlyArray<Src>
): H => Ev.computeSourcesDigestHelper(sources, digestSourceContent);

const buildVerdict = (body: Sch.VerdictBody): Vrd => {
  const sorted = kit.sortBy(body.violations, Sch.findingSortKey);
  const capped =
    sorted.length > MAX_TEST_RECEIPT_TOTAL_DIAGNOSTICS
      ? sorted.slice(0, MAX_TEST_RECEIPT_TOTAL_DIAGNOSTICS)
      : sorted;
  const accepted = capped.length === 0;
  return Sch.schOps.sealReceiptVerdict(body, accepted, capped);
};

export const refuseTestReceiptIntegrity = (message: string): Vrd =>
  buildVerdict(Ev.makeRefuseBody(message));

const pushResetHit = (
  ctx: ExecCtx,
  hit: ScopedResetHit,
  targetList: Array<ScopedResetHit>,
  deadBranchResets: Array<ScopedResetHit>
): void => {
  for (let step = 0; step < 1; step += 1) {
    if (ctx === "active") targetList.push(hit);
    else deadBranchResets.push(hit);
  }
};

const scanInternal = (args: {
  readonly source: string;
  readonly filePath?: string | undefined;
}) =>
  scanCoreOps.scanTestSourceHygieneWithHooks(args, {
    pushResetHit,
    advanceSeqCtx: (cur, _ctx, term) => {
      let curCtx = cur;
      if (term === "always") curCtx = "dead";
      else if (term === "may") curCtx = downgrade(curCtx, "conditional");
      return curCtx;
    },
    checkSavedRestore: (bindings, node, hit, suitePath) => {
      for (let a = 0; a < 1; a += 1) {
        for (let b = 0; b < 1; b += 1) {
          if (
            isSavedOriginalRestore(
              bindings,
              node["right"],
              hit.target,
              suitePath
            )
          ) {
            return true;
          }
        }
      }
      return false;
    },
    resolveHookCtx: (insideDeferredFn, ctx) => {
      const hookCtx: ExecCtx = insideDeferredFn ? "dead" : ctx;
      return hookCtx;
    },
    scanFnParts: (scanNode, node, hook, ctx, suitePath, nextShadows) => {
      scanNode(
        node["params"],
        hook,
        "dead",
        true,
        suitePath,
        nextShadows,
        null
      );
      scanNode(
        node["body"],
        hook,
        hook === null ? ctx : "dead",
        true,
        suitePath,
        nextShadows,
        null
      );
    },
    pushHoistedMocks: (hoistedLines, scanState, mutations) => {
      if (hoistedLines.length > 0 && scanState.hasAnyMock) {
        M.pushHoisted(hoistedLines, mutations);
      }
    },
  });

export const scanTestSourceHygiene = (args: {
  readonly source: string;
  readonly filePath?: string | undefined;
}): Sch.TestSourceHygieneScan => Ev.toPublicHygieneScan(scanInternal(args));

const isSharedWorker = (
  record: Sch.TestFileHygieneRecord,
  pool: Sch.TestReceiptWorkerPool | undefined
): boolean => {
  if (record.sharedWorker === true || record.isolate === false) return true;
  if (record.sharedWorker === false || record.isolate === true) return false;
  if (pool !== undefined)
    return pool.sharedWorker === true || pool.isolate === false;
  return true;
};

const explicitRestoreCovers = (
  activeResets: ReadonlyArray<ScopedResetHit>,
  target: string | null,
  suitePath: string
): boolean => {
  if (target === null) return false;
  const covering = Arr.filter(activeResets, (r) =>
    suiteCovers(r.suitePath, suitePath)
  );
  return Arr.some(
    covering,
    (r) => r.kind === "explicit-global-restore" && r.target === target
  );
};

const unmockCovers = (
  activeResets: ReadonlyArray<ScopedResetHit>,
  target: string | null,
  suitePath: string
): boolean => {
  if (target === null) return false;
  const covering = Arr.filter(activeResets, (r) =>
    suiteCovers(r.suitePath, suitePath)
  );
  return Arr.some(covering, (r) => r.kind === "unmock" && r.target === target);
};

const checkHygieneSource = (input: HygieneSourceInput) => {
  const hm = (k: Parameters<typeof Ev.pushHygieneMsg>[1], d?: string): void =>
    Ev.pushHygieneMsg(input.violations, k, input.filePath, d);
  let sourceText: string | undefined;
  let sourceMissing = false;
  if (input.sourceMap !== undefined) {
    const disk = input.sourceMap.has(input.lookupPath)
      ? input.sourceMap.get(input.lookupPath)
      : undefined;
    if (disk === null || disk === undefined) sourceMissing = true;
    else {
      if (input.inlineSource !== undefined && input.inlineSource !== disk) {
        hm("mismatch", input.lookupPath);
        return { mutating: false };
      }
      sourceText = disk;
    }
    if (sourceMissing) {
      hm("missing", input.lookupPath);
      return { mutating: false };
    }
  } else if (input.inlineSource !== undefined) {
    sourceText = input.inlineSource;
  } else if (input.scanReceiptFiles) {
    hm("missing-scan", input.lookupPath);
    return { mutating: false };
  }

  const scanned =
    sourceText === undefined
      ? undefined
      : scanInternal({ source: sourceText, filePath: input.lookupPath });
  if (scanned !== undefined && scanned.parseErrors.length > 0) {
    hm("parse", scanned.parseErrors[0]);
    return { mutating: false };
  }

  const sum = Ev.summarizeHygiene(input, scanned);
  if (sum.mutationHits.length === 0) return { mutating: false };
  if (!input.shared) return { mutating: true };

  const {
    hasResetModules,
    needsGlobalRestore,
    needsEnvRestore,
    hasSpyGlobal,
    hasRestoreAllMocks,
    hasStubGlobal,
    hasStubEnv,
    hasUnstubAllGlobals,
    hasUnstubAllEnvs,
  } = sum;
  const dirUnc = (m: MutationHitInfo) =>
    Ev.checkDirectRestoreUncovered(
      m,
      scanned,
      sum.activeSourceResets,
      sum.activeResetKinds,
      explicitRestoreCovers
    );

  if (!hasResetModules) {
    hm("reset-mod");
    if (sum.hasDeadReset) hm("dead-no-mod");
  }
  const stubGlobalUncovered = hasStubGlobal && !hasUnstubAllGlobals;
  const directGlobalUncovered = Arr.some(needsGlobalRestore, (m) => {
    const uncovered = dirUnc(m);
    return uncovered;
  });
  if (stubGlobalUncovered || directGlobalUncovered) {
    hm("global");
  }
  const stubEnvUncovered = hasStubEnv && !hasUnstubAllEnvs;
  const directEnvUncovered = Arr.some(needsEnvRestore, (m) => {
    const uncovered = dirUnc(m);
    return uncovered;
  });
  if (stubEnvUncovered || directEnvUncovered) {
    hm("env");
  }
  if (hasSpyGlobal && !hasRestoreAllMocks) {
    hm("spy");
  }
  const mockUncovered = Ev.checkMockUncovered(
    sum.mockMutations,
    scanned,
    sum.activeSourceResets,
    sum.hasUnmock,
    unmockCovers
  );
  if (mockUncovered) {
    hm("mock");
  }
  if (sum.hasDeadReset && hasResetModules) hm("dead-with-mod");
  return { mutating: true };
};

const evaluateHygiene = (input: {
  readonly records: ReadonlyArray<Sch.TestFileHygieneRecord>;
  readonly pool: Sch.TestReceiptWorkerPool | undefined;
  readonly sourceMap: ReadonlyMap<string, string | null> | undefined;
  readonly scanReceiptFiles: boolean;
  readonly receiptFileSet: ReadonlySet<string>;
  readonly violations: Array<Fnd>;
}) => {
  const checkedHygieneFiles: Array<string> = [];
  const seenPaths = new Set<string>();
  let sharedWorkerFiles = 0;
  let mutatingFiles = 0;
  const sortedRecords = kit.sortBy(input.records, (h) =>
    canonicalJson([h.filePath, canonicalJson(canonicalHygieneRecord(h))])
  );

  for (const rec of sortedRecords) {
    if (seenPaths.has(rec.filePath)) {
      M.pushDupHygiene(input.violations, rec.filePath);
      continue;
    }
    seenPaths.add(rec.filePath);
    checkedHygieneFiles.push(rec.filePath);
    const shared = isSharedWorker(rec, input.pool);
    if (shared) sharedWorkerFiles += 1;
    const lookupPath = rec.sourcePath ?? rec.filePath;
    const primary = checkHygieneSource(
      M.primHygiene(rec, lookupPath, shared, input)
    );
    let isMutating = primary.mutating;
    if (
      input.scanReceiptFiles &&
      lookupPath !== rec.filePath &&
      input.receiptFileSet.has(rec.filePath)
    ) {
      if (
        checkHygieneSource(M.actHygiene(rec.filePath, shared, input)).mutating
      )
        isMutating = true;
    }
    if (isMutating) mutatingFiles += 1;
  }
  return { checkedHygieneFiles, sharedWorkerFiles, mutatingFiles };
};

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
