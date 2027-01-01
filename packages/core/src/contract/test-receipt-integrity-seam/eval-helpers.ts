import * as Arr from "effect/Array";

import { canonicalJson } from "../receipt.ts";
import { isNonBlankWellFormed, isPlainRecord } from "../seam-value.ts";
import {
  decodeStrict,
  digestOf,
  type Sha256Digest as H,
  kit,
} from "../text.ts";
import {
  astOps,
  type InternalHygieneScan,
  type ScopedResetHit,
} from "./ast-helpers.ts";
import {
  EMPTY_TOTALS,
  type GlobalOrMockMutationKind,
  MAX_TEST_RECEIPT_REQUIRED_FILES,
  MAX_TEST_RECEIPT_SOURCE_CHARS,
  MAX_TEST_RECEIPT_SOURCES,
  schOps,
  sortStrings,
  type TeardownHookKind,
  type TeardownResetKind,
  type TestFileHygieneRecord,
  type TestReceiptFileEntry,
  type TestReceiptIntegrityFinding,
  TestReceiptIntegrityInput,
  type TestReceiptWorkerPool,
  type TestSourceHygieneScan,
  type VerdictBody,
} from "./schema.ts";

const { suiteCovers } = astOps;
const { canonicalHygieneRecord, computeSourcesDigestHelper } = schOps;

export interface MutationHitInfo {
  readonly kind: GlobalOrMockMutationKind;
  readonly target: string | null;
  readonly suitePath: string;
  readonly fromSource: boolean;
}

export interface HygieneSourceInput {
  readonly filePath: string;
  readonly lookupPath: string;
  readonly inlineSource: string | undefined;
  readonly shared: boolean;
  readonly declaredMutations: ReadonlyArray<GlobalOrMockMutationKind>;
  readonly declaredResets: ReadonlyArray<TeardownResetKind>;
  readonly teardownHook: TeardownHookKind | undefined;
  readonly sourceMap: ReadonlyMap<string, string | null> | undefined;
  readonly scanReceiptFiles: boolean;
  readonly violations: Array<TestReceiptIntegrityFinding>;
}

export interface HygieneSummary {
  readonly mutationHits: ReadonlyArray<MutationHitInfo>;
  readonly activeSourceResets: ReadonlyArray<ScopedResetHit>;
  readonly activeResetKinds: ReadonlySet<TeardownResetKind>;
  readonly hasDeadReset: boolean;
  readonly hasResetModules: boolean;
  readonly needsGlobalRestore: ReadonlyArray<MutationHitInfo>;
  readonly needsEnvRestore: ReadonlyArray<MutationHitInfo>;
  readonly mockMutations: ReadonlyArray<MutationHitInfo>;
  readonly hasSpyGlobal: boolean;
  readonly hasRestoreAllMocks: boolean;
  readonly hasUnmock: boolean;
  readonly hasStubGlobal: boolean;
  readonly hasStubEnv: boolean;
  readonly hasUnstubAllGlobals: boolean;
  readonly hasUnstubAllEnvs: boolean;
}

const isGlobalMutation = (k: GlobalOrMockMutationKind): boolean =>
  k === "global-assign" || k === "global-define";

const isEnvMutation = (k: GlobalOrMockMutationKind): boolean =>
  k === "process-env-assign";

const isMockMutation = (k: GlobalOrMockMutationKind): boolean =>
  k === "vi-mock" || k === "vi-do-mock" || k === "vi-hoisted-mock";

const resetKindCoversSuite = (
  activeResets: ReadonlyArray<ScopedResetHit>,
  kind: TeardownResetKind,
  suitePath: string
): boolean =>
  Arr.some(
    activeResets,
    (r) => r.kind === kind && suiteCovers(r.suitePath, suitePath)
  );

const decodeRawInput = decodeStrict(TestReceiptIntegrityInput);

const checkRawRestBounds = (
  raw: unknown,
  checkInline: (inline: string) => boolean
): string | undefined => {
  if (!isPlainRecord(raw)) return "input must be a plain JSON object";
  const required = raw["requiredFiles"];
  if (
    Arr.isArray(required) &&
    required.length > MAX_TEST_RECEIPT_REQUIRED_FILES
  ) {
    return `requiredFiles exceeds limit (${String(required.length)} > ${String(MAX_TEST_RECEIPT_REQUIRED_FILES)})`;
  }
  const hygiene = raw["hygiene"];
  if (Arr.isArray(hygiene)) {
    if (hygiene.length > MAX_TEST_RECEIPT_SOURCES) {
      return `hygiene exceeds limit (${String(hygiene.length)} > ${String(MAX_TEST_RECEIPT_SOURCES)})`;
    }
    for (const rec of hygiene) {
      if (!isPlainRecord(rec)) continue;
      const inline = rec["inlineSource"];
      if (typeof inline === "string" && checkInline(inline)) {
        return `inlineSource exceeds limit (${String(inline.length)} > ${String(MAX_TEST_RECEIPT_SOURCE_CHARS)})`;
      }
    }
  }
  return undefined;
};

const formatSourceBoundsErr = (
  duplicates: ReadonlySet<string>,
  oversized: ReadonlyMap<string, number>
): string | undefined => {
  if (duplicates.size > 0) {
    const sorted = sortStrings([...duplicates]);
    return sorted.length === 1
      ? `duplicate source path: ${sorted[0]}`
      : `duplicate source paths: ${Arr.join(", ")(sorted)}`;
  }
  if (oversized.size > 0) {
    const first = sortStrings([...oversized.keys()])[0] ?? "";
    const len = oversized.get(first) ?? 0;
    return `source ${first} exceeds limit (${String(len)} > ${String(MAX_TEST_RECEIPT_SOURCE_CHARS)})`;
  }
  return undefined;
};

const digestInputWithFiles = (
  input: TestReceiptIntegrityInput,
  sortedFiles: ReadonlyArray<ReturnType<typeof canonicalJson> | unknown>,
  digestSourceContent: (c: string) => H
): H =>
  digestOf("test-receipt-integrity-input/1", [
    canonicalJson({
      schemaVersion: input.schemaVersion,
      receiptId: input.receiptId,
      ...(input.parserPolicy === undefined
        ? {}
        : { parserPolicy: { ...input.parserPolicy } }),
      ...(input.workerPool === undefined
        ? {}
        : { workerPool: { ...input.workerPool } }),
      ...(input.requiredFiles === undefined
        ? {}
        : { requiredFiles: sortStrings(input.requiredFiles) }),
      ...(input.scanReceiptFiles === undefined
        ? {}
        : { scanReceiptFiles: input.scanReceiptFiles }),
      files: sortedFiles,
      ...(input.hygiene === undefined
        ? {}
        : {
            hygiene: kit.sortBy(
              Arr.map(input.hygiene, (h) =>
                canonicalHygieneRecord(h, digestSourceContent)
              ),
              (h) => canonicalJson([h.filePath, canonicalJson(h)])
            ),
          }),
    }),
  ]);

const toPublicHygieneScan = (
  internal: InternalHygieneScan
): TestSourceHygieneScan => ({
  parseErrors: internal.parseErrors,
  mutations: Arr.map(internal.mutations, (m) => ({
    kind: m.kind,
    target: m.target,
    line: m.line,
  })),
  activeResets: Arr.map(internal.activeResets, (r) => ({
    kind: r.kind,
    target: r.target,
    hook: r.hook,
    line: r.line,
  })),
  deadBranchResets: Arr.map(internal.deadBranchResets, (r) => ({
    kind: r.kind,
    target: r.target,
    hook: r.hook,
    line: r.line,
  })),
  outsideTeardownResets: Arr.map(internal.outsideTeardownResets, (r) => ({
    kind: r.kind,
    target: r.target,
    hook: r.hook,
    line: r.line,
  })),
});

const summarizeHygiene = (
  input: HygieneSourceInput,
  scanned: InternalHygieneScan | undefined
): HygieneSummary => {
  const mutationHits: Array<MutationHitInfo> = [];
  if (scanned !== undefined) {
    for (const m of scanned.mutations) {
      mutationHits.push({
        kind: m.kind,
        target: m.target,
        suitePath: m.suitePath,
        fromSource: true,
      });
    }
  }
  for (const k of input.declaredMutations) {
    mutationHits.push({
      kind: k,
      target: null,
      suitePath: "",
      fromSource: false,
    });
  }

  const activeSourceResets = scanned?.activeResets ?? [];
  let resolvedResetKinds: ReadonlyArray<TeardownResetKind> = [];
  if (scanned !== undefined) {
    resolvedResetKinds = Arr.map(activeSourceResets, (r) => r.kind);
  } else if (input.teardownHook !== undefined) {
    resolvedResetKinds = input.declaredResets;
  }
  const activeResetKinds = new Set<TeardownResetKind>(resolvedResetKinds);
  const hasDeadReset =
    scanned !== undefined && scanned.deadBranchResets.length > 0;
  const hasResetModules =
    scanned !== undefined
      ? Arr.every(mutationHits, (m) =>
          resetKindCoversSuite(activeSourceResets, "reset-modules", m.suitePath)
        )
      : activeResetKinds.has("reset-modules");

  const needsGlobalRestore = Arr.filter(mutationHits, (m) =>
    isGlobalMutation(m.kind)
  );
  const stubGlobalMutations = Arr.filter(
    mutationHits,
    (m) => m.kind === "vi-stub-global"
  );
  const needsEnvRestore = Arr.filter(mutationHits, (m) =>
    isEnvMutation(m.kind)
  );
  const stubEnvMutations = Arr.filter(
    mutationHits,
    (m) => m.kind === "vi-stub-env"
  );
  const spyGlobalMutations = Arr.filter(
    mutationHits,
    (m) => m.kind === "vi-spy-global"
  );
  const mockMutations = Arr.filter(mutationHits, (m) => isMockMutation(m.kind));

  const hasUnstubAllGlobals =
    scanned !== undefined
      ? Arr.every(stubGlobalMutations, (m) =>
          resetKindCoversSuite(
            activeSourceResets,
            "unstub-all-globals",
            m.suitePath
          )
        )
      : activeResetKinds.has("unstub-all-globals");
  const hasUnstubAllEnvs =
    scanned !== undefined
      ? Arr.every(stubEnvMutations, (m) =>
          resetKindCoversSuite(
            activeSourceResets,
            "unstub-all-envs",
            m.suitePath
          )
        )
      : activeResetKinds.has("unstub-all-envs");
  const hasRestoreAllMocks =
    scanned !== undefined
      ? Arr.every(spyGlobalMutations, (m) =>
          resetKindCoversSuite(
            activeSourceResets,
            "restore-all-mocks",
            m.suitePath
          )
        )
      : activeResetKinds.has("restore-all-mocks");

  return {
    mutationHits,
    activeSourceResets,
    activeResetKinds,
    hasDeadReset,
    hasResetModules,
    needsGlobalRestore,
    needsEnvRestore,
    mockMutations,
    hasSpyGlobal: spyGlobalMutations.length > 0,
    hasRestoreAllMocks,
    hasUnmock: activeResetKinds.has("unmock"),
    hasStubGlobal: stubGlobalMutations.length > 0,
    hasStubEnv: stubEnvMutations.length > 0,
    hasUnstubAllGlobals,
    hasUnstubAllEnvs,
  };
};

const checkDirectRestoreUncovered = (
  m: MutationHitInfo,
  scanned: InternalHygieneScan | undefined,
  activeSourceResets: ReadonlyArray<ScopedResetHit>,
  activeResetKinds: ReadonlySet<TeardownResetKind>,
  explicitRestoreCovers: (
    activeResets: ReadonlyArray<ScopedResetHit>,
    target: string | null,
    suitePath: string
  ) => boolean
): boolean => {
  if (!m.fromSource) {
    return scanned !== undefined
      ? !resetKindCoversSuite(activeSourceResets, "explicit-global-restore", "")
      : !activeResetKinds.has("explicit-global-restore");
  }
  return !explicitRestoreCovers(activeSourceResets, m.target, m.suitePath);
};

const checkMockUncovered = (
  mockMutations: ReadonlyArray<MutationHitInfo>,
  scanned: InternalHygieneScan | undefined,
  activeSourceResets: ReadonlyArray<ScopedResetHit>,
  hasUnmock: boolean,
  unmockCovers: (
    activeResets: ReadonlyArray<ScopedResetHit>,
    target: string | null,
    suitePath: string
  ) => boolean
): boolean =>
  Arr.some(mockMutations, (m) => {
    if (!m.fromSource) {
      return scanned !== undefined
        ? !resetKindCoversSuite(activeSourceResets, "unmock", "")
        : !hasUnmock;
    }
    if (m.kind === "vi-hoisted-mock") {
      return !resetKindCoversSuite(activeSourceResets, "unmock", m.suitePath);
    }
    return !unmockCovers(activeSourceResets, m.target, m.suitePath);
  });

const pushHygieneMsg = (
  violations: Array<TestReceiptIntegrityFinding>,
  kind:
    | "mismatch"
    | "missing"
    | "missing-scan"
    | "parse"
    | "reset-mod"
    | "dead-no-mod"
    | "dead-with-mod"
    | "global"
    | "env"
    | "spy"
    | "mock",
  filePath: string,
  detail?: string
): void => {
  if (kind === "mismatch") {
    violations.push({
      code: "source-content-mismatch",
      filePath,
      ...(detail === undefined ? {} : { detail }),
      message: `Inline source for ${filePath} differs from disk source ${detail ?? ""}`,
    });
    return;
  }
  if (kind === "missing") {
    violations.push({
      code: "unresolved-source",
      filePath,
      ...(detail === undefined ? {} : { detail }),
      message: `Test source file missing, unreadable, symlinked, or invalid UTF-8: ${detail ?? ""}`,
    });
    return;
  }
  if (kind === "missing-scan") {
    violations.push({
      code: "unresolved-source",
      filePath,
      ...(detail === undefined ? {} : { detail }),
      message: `Test source file missing for requested receipt scan: ${detail ?? ""}`,
    });
    return;
  }
  if (kind === "parse") {
    violations.push({
      code: "unparseable-test-source",
      filePath,
      detail: detail ?? "syntax error",
      message: `Unable to parse test source ${filePath}: ${detail ?? "syntax error"}`,
    });
    return;
  }
  if (kind === "reset-mod") {
    violations.push({
      code: "missing-module-reset-in-teardown",
      filePath,
      message: `Shared-worker test ${filePath} mutates globals/mocks without active vi.resetModules() in afterEach/afterAll`,
    });
    return;
  }
  if (kind === "dead-no-mod") {
    violations.push({
      code: "dead-branch-teardown-reset",
      filePath,
      message: `Test ${filePath} contains dead-branch or conditional teardown reset that is not guaranteed to run`,
    });
    return;
  }
  if (kind === "dead-with-mod") {
    violations.push({
      code: "dead-branch-teardown-reset",
      filePath,
      message: `Test ${filePath} contains dead-branch or conditional teardown reset`,
    });
    return;
  }
  if (kind === "global") {
    violations.push({
      code: "missing-global-restore-in-teardown",
      filePath,
      message: `Shared-worker test ${filePath} mutates globals without vi.unstubAllGlobals() or matching restoration in afterEach/afterAll`,
    });
    return;
  }
  if (kind === "env") {
    violations.push({
      code: "missing-env-restore-in-teardown",
      filePath,
      message: `Shared-worker test ${filePath} mutates process.env without vi.unstubAllEnvs() or matching restoration in afterEach/afterAll`,
    });
    return;
  }
  if (kind === "spy") {
    violations.push({
      code: "missing-mock-restore-in-teardown",
      filePath,
      message: `Shared-worker test ${filePath} spies on globals without vi.restoreAllMocks() in afterEach/afterAll`,
    });
    return;
  }
  violations.push({
    code: "missing-mock-restore-in-teardown",
    filePath,
    message: `Shared-worker test ${filePath} mocks modules without matching vi.doUnmock() in afterEach/afterAll`,
  });
};

const checkNonSkippedStatusConsistency = (
  file: TestReceiptFileEntry,
  violations: Array<TestReceiptIntegrityFinding>
): void => {
  if (file.status === "failed" && file.failedTests === 0) {
    violations.push({
      code: "inconsistent-test-counts",
      filePath: file.filePath,
      message: `File ${file.filePath} reports status "failed" with 0 failed tests`,
    });
  } else if (
    file.status === "todo" &&
    (file.todoTests === 0 || file.passedTests > 0)
  ) {
    violations.push({
      code: "inconsistent-test-counts",
      filePath: file.filePath,
      message: `File ${file.filePath} reports status "todo" with ${String(file.todoTests)} todo and ${String(file.passedTests)} passed tests`,
    });
  } else if (
    file.status === "pending" &&
    (file.pendingTests === 0 || file.passedTests > 0)
  ) {
    violations.push({
      code: "inconsistent-test-counts",
      filePath: file.filePath,
      message: `File ${file.filePath} reports status "pending" with ${String(file.pendingTests)} pending and ${String(file.passedTests)} passed tests`,
    });
  }
};

const checkNonPassedFile = (
  file: TestReceiptFileEntry,
  isRequired: boolean,
  minAssertions: number,
  violations: Array<TestReceiptIntegrityFinding>
): void => {
  if (isRequired && file.status !== "failed") {
    violations.push({
      code: "required-file-not-executed",
      filePath: file.filePath,
      message: `Required file ${file.filePath} has non-passed status "${file.status}"`,
    });
  } else if (file.passedTests > 0 && file.executedAssertions < minAssertions) {
    violations.push({
      code: "insufficient-executed-assertions",
      filePath: file.filePath,
      message: `File ${file.filePath} has ${String(file.passedTests)} passed tests but only ${String(file.executedAssertions)} executed assertions (required >= ${String(minAssertions)})`,
    });
  }
};

const buildAllHygieneRecords = (
  input: TestReceiptIntegrityInput,
  seenFiles: ReadonlySet<string>
): ReadonlyArray<TestFileHygieneRecord> => {
  const scanReceiptFiles = input.scanReceiptFiles === true;
  const baseHygiene = input.hygiene ?? [];
  const hygieneByFile = new Set(Arr.map(baseHygiene, (h) => h.filePath));
  const extraHygiene: Array<TestFileHygieneRecord> = scanReceiptFiles
    ? Arr.flatMap([...seenFiles], (filePath) =>
        hygieneByFile.has(filePath) ? [] : [{ filePath }]
      )
    : [];
  return [...baseHygiene, ...extraHygiene];
};

const makeRefuseBody = (message: string): VerdictBody => ({
  receiptId: "<input>",
  inputDigest: null,
  sourcesDigest: null,
  checkedFiles: [],
  checkedHygieneFiles: [],
  totals: EMPTY_TOTALS,
  violations: [
    {
      code: "invalid-input",
      filePath: "<input>",
      message: isNonBlankWellFormed(message)
        ? message
        : "Test receipt integrity input was refused",
    },
  ],
});

export type { TestReceiptWorkerPool };

export const evalOps = {
  buildAllHygieneRecords,
  checkDirectRestoreUncovered,
  checkMockUncovered,
  checkNonPassedFile,
  checkNonSkippedStatusConsistency,
  checkRawRestBounds,
  computeSourcesDigestHelper,
  decodeRawInput,
  digestInputWithFiles,
  formatSourceBoundsErr,
  isEnvMutation,
  isGlobalMutation,
  isMockMutation,
  makeRefuseBody,
  pushHygieneMsg,
  resetKindCoversSuite,
  summarizeHygiene,
  toPublicHygieneScan,
};
