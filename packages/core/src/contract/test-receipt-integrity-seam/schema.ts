import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "../receipt.ts";
import {
  isNonBlankWellFormed,
  NonBlankWellFormedString as NB,
} from "../seam-value.ts";
import { isConfinedPath } from "../source-glob.ts";
import { digestOf, Sha256Digest as H, kit, Nat } from "../text.ts";

export const TEST_RECEIPT_INTEGRITY_SCHEMA_VERSION =
  "test-receipt-integrity-seam/1" as const;

export const MAX_TEST_RECEIPT_FILES = 1024;
export const MAX_TEST_RECEIPT_REQUIRED_FILES = 1024;
export const MAX_TEST_RECEIPT_SOURCES = 256;
export const MAX_TEST_RECEIPT_SOURCE_CHARS = 1_048_576;
export const MAX_TEST_RECEIPT_PATH_LENGTH = 1024;
export const MAX_TEST_RECEIPT_TOTAL_DIAGNOSTICS = 128;

const PATH_PART = /^(?!\.{1,2}$)[A-Za-z0-9_@.+-]+$/u;
export const FORBIDDEN_KEYS: ReadonlySet<string> = new Set([
  "__proto__",
  "constructor",
  "prototype",
]);

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;

const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "count cannot be -0")
);

export const TestReceiptRepoPath = NB.check(
  S.makeFilter(
    (p: string) =>
      (p.length <= MAX_TEST_RECEIPT_PATH_LENGTH &&
        isConfinedPath(p) &&
        Arr.every(Str.split("/")(p), (part) => PATH_PART.test(part))) ||
      "path must be a normalized repo-relative file"
  )
);
export type TestReceiptRepoPath = typeof TestReceiptRepoPath.Type;

export const TestReceiptFileStatus = Lit([
  "passed",
  "failed",
  "skipped",
  "todo",
  "pending",
]);
export type TestReceiptFileStatus = typeof TestReceiptFileStatus.Type;

export const TestReceiptParserPolicy = St({
  minExecutedPassedTests: StrictNat,
  minExecutedAssertions: StrictNat,
  requireExecutedCountsOnPassed: S.Boolean,
});
export type TestReceiptParserPolicy = typeof TestReceiptParserPolicy.Type;

export const TestReceiptWorkerPool = St({
  isolate: S.Boolean,
  sharedWorker: S.Boolean,
});
export type TestReceiptWorkerPool = typeof TestReceiptWorkerPool.Type;

export const TestReceiptFileEntry = St({
  filePath: TestReceiptRepoPath,
  status: TestReceiptFileStatus,
  totalTests: StrictNat,
  passedTests: StrictNat,
  failedTests: StrictNat,
  skippedTests: StrictNat,
  todoTests: StrictNat,
  pendingTests: StrictNat,
  executedAssertions: StrictNat,
  assertionCount: Opt(StrictNat),
  required: Opt(S.Boolean),
});
export type TestReceiptFileEntry = typeof TestReceiptFileEntry.Type;

export const TeardownHookKind = Lit(["afterEach", "afterAll"]);
export type TeardownHookKind = typeof TeardownHookKind.Type;

export const GlobalOrMockMutationKind = Lit([
  "global-assign",
  "global-define",
  "process-env-assign",
  "vi-stub-global",
  "vi-stub-env",
  "vi-spy-global",
  "vi-mock",
  "vi-do-mock",
  "vi-hoisted-mock",
]);
export type GlobalOrMockMutationKind = typeof GlobalOrMockMutationKind.Type;

export const TeardownResetKind = Lit([
  "reset-modules",
  "unstub-all-globals",
  "unstub-all-envs",
  "restore-all-mocks",
  "unmock",
  "explicit-global-restore",
]);
export type TeardownResetKind = typeof TeardownResetKind.Type;

export const TestFileHygieneRecord = St({
  filePath: TestReceiptRepoPath,
  sourcePath: Opt(TestReceiptRepoPath),
  isolate: Opt(S.Boolean),
  sharedWorker: Opt(S.Boolean),
  declaredMutations: Opt(A(GlobalOrMockMutationKind)),
  declaredResets: Opt(A(TeardownResetKind)),
  teardownHook: Opt(TeardownHookKind),
  inlineSource: Opt(S.String),
});
export type TestFileHygieneRecord = typeof TestFileHygieneRecord.Type;

export const TestReceiptIntegrityInput = St({
  schemaVersion: L(TEST_RECEIPT_INTEGRITY_SCHEMA_VERSION),
  receiptId: NB,
  parserPolicy: Opt(TestReceiptParserPolicy),
  workerPool: Opt(TestReceiptWorkerPool),
  requiredFiles: Opt(A(TestReceiptRepoPath)),
  scanReceiptFiles: Opt(S.Boolean),
  files: A(TestReceiptFileEntry),
  hygiene: Opt(A(TestFileHygieneRecord)),
});
export type TestReceiptIntegrityInput = typeof TestReceiptIntegrityInput.Type;

export interface TestReceiptIntegritySource {
  readonly path: string;
  readonly content: string | null;
}

export const TestReceiptIntegrityViolationCode = Lit([
  "invalid-input",
  "empty-receipt",
  "vacuous-receipt",
  "duplicate-file-receipt",
  "duplicate-required-file",
  "duplicate-hygiene-record",
  "missing-required-file",
  "required-file-not-executed",
  "skipped-only-passed-file",
  "todo-only-passed-file",
  "zero-executed-passed-tests",
  "insufficient-executed-assertions",
  "failed-tests-marked-passed",
  "file-status-failed",
  "inconsistent-test-counts",
  "weak-parser-policy",
  "unparseable-test-source",
  "unresolved-source",
  "source-content-mismatch",
  "missing-module-reset-in-teardown",
  "missing-global-restore-in-teardown",
  "missing-env-restore-in-teardown",
  "missing-mock-restore-in-teardown",
  "dead-branch-teardown-reset",
]);
export type TestReceiptIntegrityViolationCode =
  typeof TestReceiptIntegrityViolationCode.Type;

export const TestReceiptIntegrityFinding = St({
  code: TestReceiptIntegrityViolationCode,
  filePath: NB,
  detail: Opt(NB),
  message: NB,
});
export type TestReceiptIntegrityFinding =
  typeof TestReceiptIntegrityFinding.Type;

export const TestReceiptIntegrityTotals = St({
  files: StrictNat,
  requiredFiles: StrictNat,
  passedTests: StrictNat,
  failedTests: StrictNat,
  skippedTests: StrictNat,
  todoTests: StrictNat,
  pendingTests: StrictNat,
  executedAssertions: StrictNat,
  hygieneFiles: StrictNat,
  sharedWorkerFiles: StrictNat,
  mutatingFiles: StrictNat,
});
export type TestReceiptIntegrityTotals = typeof TestReceiptIntegrityTotals.Type;

export const TestReceiptIntegrityVerdict = St({
  schemaVersion: L(TEST_RECEIPT_INTEGRITY_SCHEMA_VERSION),
  receiptId: NB,
  accepted: S.Boolean,
  inputDigest: S.NullOr(H),
  sourcesDigest: S.NullOr(H),
  checkedFiles: A(NB),
  checkedHygieneFiles: A(NB),
  totals: TestReceiptIntegrityTotals,
  violations: A(TestReceiptIntegrityFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0)
      ? undefined
      : "accepted iff zero violations"
  )
);
export type TestReceiptIntegrityVerdict =
  typeof TestReceiptIntegrityVerdict.Type;

export interface TestSourceMutationHit {
  readonly kind: GlobalOrMockMutationKind;
  readonly target: string | null;
  readonly line: number;
}

export interface TestSourceResetHit {
  readonly kind: TeardownResetKind;
  readonly target: string | null;
  readonly hook: TeardownHookKind | null;
  readonly line: number;
}

export interface TestSourceHygieneScan {
  readonly parseErrors: ReadonlyArray<string>;
  readonly mutations: ReadonlyArray<TestSourceMutationHit>;
  readonly activeResets: ReadonlyArray<TestSourceResetHit>;
  readonly deadBranchResets: ReadonlyArray<TestSourceResetHit>;
  readonly outsideTeardownResets: ReadonlyArray<TestSourceResetHit>;
}

export const sortStrings = (xs: ReadonlyArray<string>): ReadonlyArray<string> =>
  Arr.sort(xs, Order.String);

export const canonicalFileEntry = (f: TestReceiptFileEntry) => ({
  filePath: f.filePath,
  status: f.status,
  totalTests: f.totalTests,
  passedTests: f.passedTests,
  failedTests: f.failedTests,
  skippedTests: f.skippedTests,
  todoTests: f.todoTests,
  pendingTests: f.pendingTests,
  executedAssertions: f.executedAssertions,
  ...(f.assertionCount === undefined
    ? {}
    : { assertionCount: f.assertionCount }),
  ...(f.required === undefined ? {} : { required: f.required }),
});

const canonicalHygieneRecord = (
  h: TestFileHygieneRecord,
  digestSourceContent: (content: string) => H
) => ({
  filePath: h.filePath,
  ...(h.sourcePath === undefined ? {} : { sourcePath: h.sourcePath }),
  ...(h.isolate === undefined ? {} : { isolate: h.isolate }),
  ...(h.sharedWorker === undefined ? {} : { sharedWorker: h.sharedWorker }),
  ...(h.declaredMutations === undefined
    ? {}
    : { declaredMutations: sortStrings(h.declaredMutations) }),
  ...(h.declaredResets === undefined
    ? {}
    : { declaredResets: sortStrings(h.declaredResets) }),
  ...(h.teardownHook === undefined ? {} : { teardownHook: h.teardownHook }),
  ...(h.inlineSource === undefined
    ? {}
    : { inlineSourceDigest: digestSourceContent(h.inlineSource) }),
});

const computeSourcesDigestHelper = (
  sources: ReadonlyArray<TestReceiptIntegritySource>,
  digestSourceContent: (content: string) => H
): H =>
  digestOf(
    "test-receipt-integrity-sources/1",
    Arr.map(
      kit.sortBy(sources, (s) =>
        canonicalJson([
          s.path,
          s.content === null ? null : digestSourceContent(s.content),
        ])
      ),
      (s) => [
        s.path,
        s.content === null ? null : digestSourceContent(s.content),
      ]
    )
  );

export const testReceiptIntegritySourcePaths = (
  input: TestReceiptIntegrityInput
): ReadonlyArray<string> => {
  const fromHygiene = Arr.map(
    input.hygiene ?? [],
    (h) => h.sourcePath ?? h.filePath
  );
  const fromFiles =
    input.scanReceiptFiles === true
      ? Arr.map(input.files, (f) => f.filePath)
      : [];
  return sortStrings(Arr.dedupe([...fromHygiene, ...fromFiles]));
};

export const EMPTY_TOTALS: TestReceiptIntegrityTotals = {
  files: 0,
  requiredFiles: 0,
  passedTests: 0,
  failedTests: 0,
  skippedTests: 0,
  todoTests: 0,
  pendingTests: 0,
  executedAssertions: 0,
  hygieneFiles: 0,
  sharedWorkerFiles: 0,
  mutatingFiles: 0,
};

export const findingSortKey = (f: TestReceiptIntegrityFinding): string =>
  canonicalJson([f.code, f.filePath, f.detail ?? "", f.message]);

export interface VerdictBody {
  readonly receiptId: string;
  readonly inputDigest: H | null;
  readonly sourcesDigest: H | null;
  readonly checkedFiles: ReadonlyArray<string>;
  readonly checkedHygieneFiles: ReadonlyArray<string>;
  readonly totals: TestReceiptIntegrityTotals;
  readonly violations: ReadonlyArray<TestReceiptIntegrityFinding>;
}

const sealReceiptVerdict = (
  body: VerdictBody,
  accepted: boolean,
  capped: ReadonlyArray<TestReceiptIntegrityFinding>
): TestReceiptIntegrityVerdict => {
  const receiptId = isNonBlankWellFormed(body.receiptId)
    ? body.receiptId
    : "<input>";
  const checkedFiles = sortStrings(Arr.dedupe(body.checkedFiles));
  const checkedHygieneFiles = sortStrings(Arr.dedupe(body.checkedHygieneFiles));
  const sealed = {
    schemaVersion: TEST_RECEIPT_INTEGRITY_SCHEMA_VERSION,
    receiptId,
    accepted,
    inputDigest: body.inputDigest,
    sourcesDigest: body.sourcesDigest,
    checkedFiles,
    checkedHygieneFiles,
    totals: body.totals,
    violations: capped,
  };
  return {
    ...sealed,
    verdictDigest: digestOf("test-receipt-integrity-verdict/1", [
      canonicalJson({
        ...sealed,
        totals: { ...sealed.totals },
        violations: Arr.map(capped, (v) => ({ ...v })),
      }),
    ]),
  };
};

export const schOps = {
  canonicalHygieneRecord,
  computeSourcesDigestHelper,
  sealReceiptVerdict,
};
