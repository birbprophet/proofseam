import { parse, type ParserOptions, type ParserPlugin } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import {
  isNonBlankWellFormed,
  isPlainRecord,
  NonBlankWellFormedString as NB,
} from "./seam-value.ts";
import { isConfinedPath } from "./source-glob.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  decodeStrict,
  digestOf,
  Sha256Digest as H,
  kit,
  Nat,
  sha256Digest,
} from "./text.ts";

export const TEST_RECEIPT_INTEGRITY_SCHEMA_VERSION =
  "test-receipt-integrity-seam/1" as const;

export const MAX_TEST_RECEIPT_FILES = 1024;
export const MAX_TEST_RECEIPT_REQUIRED_FILES = 1024;
export const MAX_TEST_RECEIPT_SOURCES = 256;
export const MAX_TEST_RECEIPT_SOURCE_CHARS = 1_048_576;
export const MAX_TEST_RECEIPT_PATH_LENGTH = 1024;
export const MAX_TEST_RECEIPT_TOTAL_DIAGNOSTICS = 128;

const PATH_PART = /^(?!\.{1,2}$)[A-Za-z0-9_@.+-]+$/u;
const FORBIDDEN_KEYS: ReadonlySet<string> = new Set([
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

const findForbiddenKey = (
  value: unknown,
  seen: WeakSet<object>
): string | undefined => {
  if (typeof value !== "object" || value === null) return undefined;
  if (seen.has(value)) return undefined;
  seen.add(value);
  if (Arr.isArray(value)) {
    for (let i = 0; i < value.length; i += 1) {
      const hit = findForbiddenKey(value[i], seen);
      if (hit !== undefined) return hit;
    }
    return undefined;
  }
  const names = Object.getOwnPropertyNames(value);
  for (const name of names) {
    if (FORBIDDEN_KEYS.has(name)) return name;
    const desc = Object.getOwnPropertyDescriptor(value, name);
    const hit = findForbiddenKey(desc?.value, seen);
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
      if (
        typeof inline === "string" &&
        inline.length > MAX_TEST_RECEIPT_SOURCE_CHARS
      ) {
        return `inlineSource exceeds limit (${String(inline.length)} > ${String(MAX_TEST_RECEIPT_SOURCE_CHARS)})`;
      }
    }
  }
  return undefined;
};

const checkSourcesBounds = (
  sources: ReadonlyArray<TestReceiptIntegritySource>
): string | undefined => {
  if (sources.length > MAX_TEST_RECEIPT_SOURCES) {
    return `sources exceeds limit (${String(sources.length)} > ${String(MAX_TEST_RECEIPT_SOURCES)})`;
  }
  const seen = new Set<string>();
  for (const s of sources) {
    if (seen.has(s.path)) {
      return `duplicate source path: ${s.path}`;
    }
    seen.add(s.path);
    if (
      s.content !== null &&
      s.content.length > MAX_TEST_RECEIPT_SOURCE_CHARS
    ) {
      return `source ${s.path} exceeds limit (${String(s.content.length)} > ${String(MAX_TEST_RECEIPT_SOURCE_CHARS)})`;
    }
  }
  return undefined;
};

const decodeRaw = decodeStrict(TestReceiptIntegrityInput);

export const decodeTestReceiptIntegrityInput = (raw: unknown) => {
  const boundsErr = checkRawBounds(raw);
  if (boundsErr !== undefined) {
    return Result.fail({
      message: `Invalid test-receipt-integrity input: ${boundsErr}`,
    });
  }
  return Result.mapError(decodeRaw(raw), (e) => ({
    message: `Invalid test-receipt-integrity input: ${e.message}`,
  }));
};

export const decodeTestReceiptIntegrityInputJson = (
  raw: string
): Result.Result<TestReceiptIntegrityInput, string> => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  return Result.mapError(
    decodeTestReceiptIntegrityInput(parsed.success),
    (e) => e.message
  );
};

const sortStrings = (xs: ReadonlyArray<string>): ReadonlyArray<string> =>
  Arr.sort(xs, Order.String);

const digestSourceContent = (content: string): H => {
  if (content.isWellFormed()) return sha256Digest(content);
  const units: Array<number> = [];
  for (let idx = 0; idx < content.length; idx += 1) {
    units.push(Option.getOrElse(Str.charCodeAt(idx)(content), () => -1));
  }
  return digestOf("test-receipt-integrity-malformed-utf16/1", units);
};

const canonicalFileEntry = (f: TestReceiptFileEntry) => ({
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

const canonicalHygieneRecord = (h: TestFileHygieneRecord) => ({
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

export const computeTestReceiptIntegrityInputDigest = (
  input: TestReceiptIntegrityInput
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
      files: kit.sortBy(Arr.map(input.files, canonicalFileEntry), (f) =>
        canonicalJson([f.filePath, canonicalJson(f)])
      ),
      ...(input.hygiene === undefined
        ? {}
        : {
            hygiene: kit.sortBy(
              Arr.map(input.hygiene, canonicalHygieneRecord),
              (h) => canonicalJson([h.filePath, canonicalJson(h)])
            ),
          }),
    }),
  ]);

export const computeTestReceiptIntegritySourcesDigest = (
  sources: ReadonlyArray<TestReceiptIntegritySource>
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

const EMPTY_TOTALS: TestReceiptIntegrityTotals = {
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

const findingSortKey = (f: TestReceiptIntegrityFinding): string =>
  canonicalJson([f.code, f.filePath, f.detail ?? "", f.message]);

const buildVerdict = (body: {
  readonly receiptId: string;
  readonly inputDigest: H | null;
  readonly sourcesDigest: H | null;
  readonly checkedFiles: ReadonlyArray<string>;
  readonly checkedHygieneFiles: ReadonlyArray<string>;
  readonly totals: TestReceiptIntegrityTotals;
  readonly violations: ReadonlyArray<TestReceiptIntegrityFinding>;
}): TestReceiptIntegrityVerdict => {
  const receiptId = isNonBlankWellFormed(body.receiptId)
    ? body.receiptId
    : "<input>";
  const checkedFiles = sortStrings(Arr.dedupe(body.checkedFiles));
  const checkedHygieneFiles = sortStrings(Arr.dedupe(body.checkedHygieneFiles));
  const sorted = kit.sortBy(body.violations, findingSortKey);
  const capped =
    sorted.length > MAX_TEST_RECEIPT_TOTAL_DIAGNOSTICS
      ? sorted.slice(0, MAX_TEST_RECEIPT_TOTAL_DIAGNOSTICS)
      : sorted;
  const accepted = capped.length === 0;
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

export const refuseTestReceiptIntegrity = (
  message: string
): TestReceiptIntegrityVerdict =>
  buildVerdict({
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

const isRec = (v: unknown): v is Record<string, unknown> =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const strProp = (v: unknown, k: string): string | null => {
  if (!isRec(v)) return null;
  const x = v[k];
  return typeof x === "string" ? x : null;
};

const lineOf = (node: unknown): number => {
  if (!isRec(node)) return 1;
  const loc = node["loc"];
  if (!isRec(loc)) return 1;
  const start = loc["start"];
  return isRec(start) && typeof start["line"] === "number" ? start["line"] : 1;
};

const unwrapExpr = (node: unknown): unknown => {
  let cur = node;
  while (isRec(cur)) {
    const t = cur["type"];
    if (
      t === "ParenthesizedExpression" ||
      t === "TSAsExpression" ||
      t === "TSSatisfiesExpression" ||
      t === "TSNonNullExpression" ||
      t === "TSTypeAssertion" ||
      t === "ChainExpression"
    ) {
      cur = cur["expression"];
      continue;
    }
    break;
  }
  return cur;
};

const propKeyName = (node: unknown, computed: boolean): string | null => {
  const inner = unwrapExpr(node);
  if (!isRec(inner)) return null;
  if (!computed && inner["type"] === "Identifier")
    return strProp(inner, "name");
  if (inner["type"] === "Literal" && typeof inner["value"] === "string")
    return inner["value"];
  if (inner["type"] === "StringLiteral" && typeof inner["value"] === "string")
    return inner["value"];
  return null;
};

const memberPath = (node: unknown): ReadonlyArray<string> | null => {
  const inner = unwrapExpr(node);
  if (!isRec(inner)) return null;
  if (inner["type"] === "Identifier") {
    const name = strProp(inner, "name");
    return name === null ? null : [name];
  }
  if (inner["type"] !== "MemberExpression") return null;
  const obj = memberPath(inner["object"]);
  if (obj === null) return null;
  const prop = propKeyName(inner["property"], inner["computed"] === true);
  return prop === null ? [...obj, "*"] : [...obj, prop];
};

const isGlobalRoot = (name: string): boolean =>
  name === "globalThis" || name === "global";

const isGlobalObjectExpr = (node: unknown): boolean => {
  const p = memberPath(node);
  return p !== null && p.length === 1 && isGlobalRoot(p[0] ?? "");
};

const isProcessEnvExpr = (node: unknown): boolean => {
  const p = memberPath(node);
  if (p === null) return false;
  return (
    (p.length === 2 && p[0] === "process" && p[1] === "env") ||
    (p.length === 3 &&
      isGlobalRoot(p[0] ?? "") &&
      p[1] === "process" &&
      p[2] === "env")
  );
};

const targetOfGlobalMember = (
  node: unknown
): {
  readonly kind: "global-assign" | "process-env-assign";
  readonly target: string | null;
} | null => {
  const p = memberPath(node);
  if (p === null || p.length < 2) return null;
  const head = p[0] ?? "";
  if (p[0] === "process" && p[1] === "env" && p.length >= 3) {
    const key = p[2] ?? "*";
    return {
      kind: "process-env-assign",
      target: key === "*" ? null : `process.env.${key}`,
    };
  }
  if (isGlobalRoot(head)) {
    if (p[1] === "process" && p[2] === "env" && p.length >= 4) {
      const key = p[3] ?? "*";
      return {
        kind: "process-env-assign",
        target: key === "*" ? null : `process.env.${key}`,
      };
    }
    const key = p[1] ?? "*";
    return {
      kind: "global-assign",
      target: key === "*" ? null : `globalThis.${key}`,
    };
  }
  return null;
};

const evalConstBool = (node: unknown): boolean | undefined => {
  const inner = unwrapExpr(node);
  if (!isRec(inner)) return undefined;
  const t = inner["type"];
  if (t === "Literal") {
    const v = inner["value"];
    if (typeof v === "boolean") return v;
    if (typeof v === "number") return v !== 0 && !Number.isNaN(v);
    if (typeof v === "string") return v.length > 0;
    if (v === null) return false;
    return undefined;
  }
  if (t === "BooleanLiteral")
    return typeof inner["value"] === "boolean" ? inner["value"] : undefined;
  if (t === "NumericLiteral") {
    const v = inner["value"];
    return typeof v === "number" ? v !== 0 && !Number.isNaN(v) : undefined;
  }
  if (t === "StringLiteral")
    return typeof inner["value"] === "string"
      ? inner["value"].length > 0
      : undefined;
  if (t === "NullLiteral") return false;
  if (t === "Identifier") {
    if (inner["name"] === "undefined" || inner["name"] === "NaN") return false;
    return undefined;
  }
  if (t === "UnaryExpression") {
    if (inner["operator"] === "!") {
      const arg = evalConstBool(inner["argument"]);
      return arg === undefined ? undefined : !arg;
    }
    if (inner["operator"] === "void") return false;
    return undefined;
  }
  if (t === "LogicalExpression") {
    const left = evalConstBool(inner["left"]);
    const right = evalConstBool(inner["right"]);
    if (inner["operator"] === "&&") {
      if (left === false) return false;
      if (left === true) return right;
      return undefined;
    }
    if (inner["operator"] === "||") {
      if (left === true) return true;
      if (left === false) return right;
      return undefined;
    }
  }
  return undefined;
};

const isDefinitelyNullish = (node: unknown): boolean | undefined => {
  const inner = unwrapExpr(node);
  if (!isRec(inner)) return undefined;
  const t = inner["type"];
  if (t === "NullLiteral") return true;
  if (t === "Literal") return inner["value"] === null;
  if (t === "Identifier" && inner["name"] === "undefined") return true;
  if (t === "BooleanLiteral" || t === "NumericLiteral" || t === "StringLiteral")
    return false;
  return undefined;
};

const parserOptionsFor = (filePath: string): ParserOptions => {
  const lower = Str.toLowerCase(filePath);
  const isTs = /\.[cm]?tsx?$/u.test(lower);
  const isJsx = Str.endsWith(".jsx")(lower) || Str.endsWith(".tsx")(lower);
  const isCjs = Str.endsWith(".cjs")(lower) || Str.endsWith(".cts")(lower);
  const plugins: Array<ParserPlugin> = ["estree", "decorators-legacy"];
  if (isJsx) plugins.push("jsx");
  if (isTs) plugins.push("typescript");
  return {
    sourceType: isCjs ? "commonjs" : "module",
    errorRecovery: false,
    attachComment: false,
    plugins,
  };
};

interface VitestAliases {
  readonly viNames: Set<string>;
  readonly namespaceNames: Set<string>;
  readonly hookAliases: Map<string, TeardownHookKind>;
  readonly describeNames: Set<string>;
}

const collectVitestAliases = (body: ReadonlyArray<unknown>): VitestAliases => {
  const viNames = new Set<string>(["vi"]);
  const namespaceNames = new Set<string>(["vitest"]);
  const hookAliases = new Map<string, TeardownHookKind>([
    ["afterEach", "afterEach"],
    ["afterAll", "afterAll"],
  ]);
  const describeNames = new Set<string>(["describe", "suite"]);
  for (const stmt of body) {
    if (!isRec(stmt) || stmt["type"] !== "ImportDeclaration") continue;
    const src = strProp(stmt["source"], "value");
    if (src !== "vitest") continue;
    if (stmt["importKind"] === "type") continue;
    const specs = stmt["specifiers"];
    if (!Arr.isArray(specs)) continue;
    for (const spec of specs) {
      if (!isRec(spec)) continue;
      if (spec["importKind"] === "type") continue;
      const local = strProp(spec["local"], "name");
      if (local === null) continue;
      if (spec["type"] === "ImportNamespaceSpecifier") {
        namespaceNames.add(local);
      } else if (spec["type"] === "ImportSpecifier") {
        const imported =
          strProp(spec["imported"], "name") ??
          strProp(spec["imported"], "value");
        if (imported === "vi") viNames.add(local);
        if (imported === "afterEach" || imported === "afterAll")
          hookAliases.set(local, imported);
        if (imported === "describe" || imported === "suite")
          describeNames.add(local);
      }
    }
  }
  return { viNames, namespaceNames, hookAliases, describeNames };
};

const viMethodOf = (callee: unknown, aliases: VitestAliases): string | null => {
  const p = memberPath(callee);
  if (p === null) return null;
  if (p.length === 2 && aliases.viNames.has(p[0] ?? "")) return p[1] ?? null;
  if (
    p.length === 3 &&
    isGlobalRoot(p[0] ?? "") &&
    aliases.viNames.has(p[1] ?? "")
  )
    return p[2] ?? null;
  if (p.length === 3 && aliases.namespaceNames.has(p[0] ?? "") && p[1] === "vi")
    return p[2] ?? null;
  return null;
};

const hookKindOf = (
  callee: unknown,
  aliases: VitestAliases
): TeardownHookKind | null => {
  const p = memberPath(callee);
  if (p === null) return null;
  if (p.length === 1) return aliases.hookAliases.get(p[0] ?? "") ?? null;
  if (p.length === 2 && aliases.namespaceNames.has(p[0] ?? "")) {
    const method = p[1] ?? "";
    if (method === "afterEach" || method === "afterAll") return method;
  }
  if (p.length === 2 && isGlobalRoot(p[0] ?? "")) {
    return aliases.hookAliases.get(p[1] ?? "") ?? null;
  }
  return null;
};

const isDescribeCall = (callee: unknown, aliases: VitestAliases): boolean => {
  const p = memberPath(callee);
  if (p === null) return false;
  if (p.length === 1) return aliases.describeNames.has(p[0] ?? "");
  if (p.length === 2 && aliases.namespaceNames.has(p[0] ?? "")) {
    const method = p[1] ?? "";
    return method === "describe" || method === "suite";
  }
  if (p.length === 2 && isGlobalRoot(p[0] ?? "")) {
    return aliases.describeNames.has(p[1] ?? "");
  }
  return false;
};

const isFunctionNode = (v: unknown): boolean =>
  isRec(v) &&
  (v["type"] === "ArrowFunctionExpression" ||
    v["type"] === "FunctionExpression" ||
    v["type"] === "FunctionDeclaration" ||
    v["type"] === "ObjectMethod" ||
    v["type"] === "ClassMethod");

const isMetaKey = (k: string): boolean =>
  k === "loc" || k === "start" || k === "end" || k === "extra" || k === "raw";

const isGlobalOrEnvObjectCall = (
  callee: unknown,
  args: ReadonlyArray<unknown>
): {
  readonly kind: GlobalOrMockMutationKind;
  readonly target: string | null;
  readonly isDelete: boolean;
} | null => {
  const p = memberPath(callee);
  if (p === null || p.length !== 2 || args.length === 0) return null;
  const obj = p[0] ?? "";
  const method = p[1] ?? "";
  const first = args[0];
  const isObjDef =
    (obj === "Object" &&
      (method === "defineProperty" || method === "defineProperties")) ||
    (obj === "Reflect" && method === "defineProperty");
  const isDelete = obj === "Reflect" && method === "deleteProperty";
  const isObjAssign =
    (obj === "Object" && method === "assign") ||
    (obj === "Reflect" && (method === "set" || isDelete));
  if (!isObjDef && !isObjAssign) return null;
  if (isGlobalObjectExpr(first)) {
    const key =
      method === "defineProperties" || method === "assign"
        ? null
        : propKeyName(args[1], true);
    return {
      kind: isObjDef ? "global-define" : "global-assign",
      target: key === null ? null : `globalThis.${key}`,
      isDelete,
    };
  }
  if (isProcessEnvExpr(first)) {
    const key =
      method === "defineProperties" || method === "assign"
        ? null
        : propKeyName(args[1], true);
    return {
      kind: "process-env-assign",
      target: key === null ? null : `process.env.${key}`,
      isDelete,
    };
  }
  return null;
};

const resetKindOfViMethod = (method: string): TeardownResetKind | null => {
  if (method === "resetModules") return "reset-modules";
  if (method === "unstubAllGlobals") return "unstub-all-globals";
  if (method === "unstubAllEnvs") return "unstub-all-envs";
  if (method === "restoreAllMocks") return "restore-all-mocks";
  if (method === "unmock" || method === "doUnmock") return "unmock";
  return null;
};

type ExecCtx = "active" | "conditional" | "dead";

const downgrade = (current: ExecCtx, next: ExecCtx): ExecCtx => {
  if (current === "dead" || next === "dead") return "dead";
  if (current === "conditional" || next === "conditional") return "conditional";
  return "active";
};

const branchExecCtx = (
  cond: boolean | undefined,
  ctx: ExecCtx,
  whenValue: boolean
): ExecCtx => {
  if (cond === whenValue) return ctx;
  if (cond === !whenValue) return downgrade(ctx, "dead");
  return downgrade(ctx, "conditional");
};

const definitelyTerminates = (node: unknown): boolean => {
  if (Arr.isArray(node)) {
    return Arr.some(node, definitelyTerminates);
  }
  if (!isRec(node)) return false;
  const t = node["type"];
  if (t === "ReturnStatement" || t === "ThrowStatement") return true;
  if (t === "BlockStatement") return definitelyTerminates(node["body"]);
  if (t === "IfStatement") {
    const cond = evalConstBool(node["test"]);
    if (cond === true) return definitelyTerminates(node["consequent"]);
    if (cond === false) return definitelyTerminates(node["alternate"]);
    return (
      definitelyTerminates(node["consequent"]) &&
      definitelyTerminates(node["alternate"])
    );
  }
  if (t === "TryStatement") {
    if (definitelyTerminates(node["finalizer"])) return true;
    const tryTerm = definitelyTerminates(node["block"]);
    const handler = node["handler"];
    if (!isRec(handler)) return tryTerm;
    return tryTerm && definitelyTerminates(handler["body"]);
  }
  if (t === "LabeledStatement") return definitelyTerminates(node["body"]);
  return false;
};

const mayTerminate = (node: unknown): boolean => {
  if (Arr.isArray(node)) return Arr.some(node, mayTerminate);
  if (!isRec(node)) return false;
  const t = node["type"];
  if (t === "ReturnStatement" || t === "ThrowStatement") return true;
  if (t === "BlockStatement") return mayTerminate(node["body"]);
  if (t === "IfStatement") {
    const cond = evalConstBool(node["test"]);
    if (cond === true) return mayTerminate(node["consequent"]);
    if (cond === false) return mayTerminate(node["alternate"]);
    return mayTerminate(node["consequent"]) || mayTerminate(node["alternate"]);
  }
  if (t === "SwitchStatement") {
    const cases = node["cases"];
    return (
      Arr.isArray(cases) &&
      Arr.some(cases, (c) => isRec(c) && mayTerminate(c["consequent"]))
    );
  }
  if (t === "TryStatement") {
    return (
      mayTerminate(node["block"]) ||
      (isRec(node["handler"]) && mayTerminate(node["handler"]["body"])) ||
      mayTerminate(node["finalizer"])
    );
  }
  if (
    t === "ForStatement" ||
    t === "ForInStatement" ||
    t === "ForOfStatement" ||
    t === "WhileStatement" ||
    t === "DoWhileStatement" ||
    t === "LabeledStatement"
  ) {
    return mayTerminate(node["body"]);
  }
  return false;
};

interface BindingTracker {
  readonly savedOriginals: Map<string, string>;
  readonly poisoned: Set<string>;
  readonly declaredCount: Map<string, number>;
}

const poisonBinding = (tracker: BindingTracker, name: string): void => {
  tracker.savedOriginals.delete(name);
  tracker.poisoned.add(name);
};

const poisonPattern = (tracker: BindingTracker, pattern: unknown): void => {
  if (Arr.isArray(pattern)) {
    for (const item of pattern) poisonPattern(tracker, item);
    return;
  }
  if (!isRec(pattern)) return;
  const t = pattern["type"];
  if (t === "Identifier") {
    const name = strProp(pattern, "name");
    if (name !== null) poisonBinding(tracker, name);
    return;
  }
  if (t === "AssignmentPattern") {
    poisonPattern(tracker, pattern["left"]);
    return;
  }
  if (t === "RestElement") {
    poisonPattern(tracker, pattern["argument"]);
    return;
  }
  if (t === "ArrayPattern") {
    poisonPattern(tracker, pattern["elements"]);
    return;
  }
  if (t === "ObjectPattern") {
    const props = pattern["properties"];
    if (Arr.isArray(props)) {
      for (const prop of props) {
        if (!isRec(prop)) continue;
        if (prop["type"] === "RestElement")
          poisonPattern(tracker, prop["argument"]);
        else poisonPattern(tracker, prop["value"]);
      }
    }
  }
};

const recordBindingCandidate = (
  tracker: BindingTracker,
  name: string,
  target: string | null
): void => {
  if (tracker.poisoned.has(name) || target === null) {
    poisonBinding(tracker, name);
    return;
  }
  if (tracker.savedOriginals.has(name)) {
    poisonBinding(tracker, name);
    return;
  }
  tracker.savedOriginals.set(name, target);
};

const collectSavedOriginals = (
  body: ReadonlyArray<unknown>,
  aliases: VitestAliases
): BindingTracker => {
  const tracker: BindingTracker = {
    savedOriginals: new Map(),
    poisoned: new Set(),
    declaredCount: new Map(),
  };

  const walk = (node: unknown, insideHook: boolean): void => {
    if (Arr.isArray(node)) {
      for (const item of node) walk(item, insideHook);
      return;
    }
    if (!isRec(node)) return;
    const t = node["type"];

    if (
      t === "ImportSpecifier" ||
      t === "ImportDefaultSpecifier" ||
      t === "ImportNamespaceSpecifier"
    ) {
      const local = strProp(node["local"], "name");
      if (local !== null) poisonBinding(tracker, local);
      return;
    }

    if (t === "VariableDeclarator") {
      const id = node["id"];
      const init = node["init"];
      if (isRec(id) && id["type"] === "Identifier") {
        const name = strProp(id, "name");
        if (name !== null) {
          const count = (tracker.declaredCount.get(name) ?? 0) + 1;
          tracker.declaredCount.set(name, count);
          if (count > 1 || insideHook) {
            poisonBinding(tracker, name);
          } else if (init !== null && init !== undefined) {
            const hit = targetOfGlobalMember(init);
            if (hit !== null && hit.target !== null) {
              recordBindingCandidate(tracker, name, hit.target);
            } else {
              poisonBinding(tracker, name);
            }
          }
        }
      } else {
        poisonPattern(tracker, id);
      }
      if (init !== null && init !== undefined) walk(init, insideHook);
      return;
    }

    if (t === "AssignmentExpression") {
      const left = node["left"];
      const right = node["right"];
      if (isRec(left) && left["type"] === "Identifier") {
        const name = strProp(left, "name");
        if (name !== null) {
          const hit =
            node["operator"] === "=" ? targetOfGlobalMember(right) : null;
          if (!insideHook && hit !== null && hit.target !== null) {
            recordBindingCandidate(tracker, name, hit.target);
          } else {
            poisonBinding(tracker, name);
          }
        }
      } else {
        poisonPattern(tracker, left);
      }
      walk(right, insideHook);
      return;
    }

    if (t === "UpdateExpression") {
      const arg = node["argument"];
      if (isRec(arg) && arg["type"] === "Identifier") {
        const name = strProp(arg, "name");
        if (name !== null) poisonBinding(tracker, name);
      }
      walk(arg, insideHook);
      return;
    }

    if (t === "CatchClause") {
      poisonPattern(tracker, node["param"]);
      walk(node["body"], insideHook);
      return;
    }

    if (t === "CallExpression") {
      const callee = node["callee"];
      const args = Arr.isArray(node["arguments"]) ? node["arguments"] : [];
      const detectedHook = hookKindOf(callee, aliases);
      if (detectedHook !== null && args.length > 0) {
        for (let i = 0; i < args.length; i += 1) {
          walk(args[i], i === 0 ? true : insideHook);
        }
        return;
      }
      walk(callee, insideHook);
      for (const arg of args) walk(arg, insideHook);
      return;
    }

    if (isFunctionNode(node)) {
      if (isRec(node["id"]) && node["id"]["type"] === "Identifier") {
        const fnName = strProp(node["id"], "name");
        if (fnName !== null) poisonBinding(tracker, fnName);
      }
      poisonPattern(tracker, node["params"]);
      walk(node["params"], insideHook);
      walk(node["body"], insideHook);
      return;
    }

    for (const k in node) {
      if (!isMetaKey(k) && Rec.has(node, k)) {
        walk(node[k], insideHook);
      }
    }
  };

  walk(body, false);
  return tracker;
};

const isSavedOriginalRestore = (
  tracker: BindingTracker,
  rhs: unknown,
  target: string | null
): boolean => {
  if (target === null) return false;
  const inner = unwrapExpr(rhs);
  if (!isRec(inner) || inner["type"] !== "Identifier") return false;
  const name = strProp(inner, "name");
  if (name === null || tracker.poisoned.has(name)) return false;
  return tracker.savedOriginals.get(name) === target;
};

export const scanTestSourceHygiene = ({
  source,
  filePath = "test.ts",
}: {
  readonly source: string;
  readonly filePath?: string | undefined;
}): TestSourceHygieneScan => {
  let programBody: ReadonlyArray<unknown>;
  try {
    const parsed = parse(source, parserOptionsFor(filePath));
    programBody = parsed.program.body;
  } catch (e) {
    const msg = e instanceof Error ? e.message : String(e);
    return {
      parseErrors: [msg],
      mutations: [],
      activeResets: [],
      deadBranchResets: [],
      outsideTeardownResets: [],
    };
  }

  const aliases = collectVitestAliases(programBody);
  const bindings = collectSavedOriginals(programBody, aliases);
  const mutations: Array<TestSourceMutationHit> = [];
  const activeResets: Array<TestSourceResetHit> = [];
  const deadBranchResets: Array<TestSourceResetHit> = [];
  const outsideTeardownResets: Array<TestSourceResetHit> = [];
  const hoistedLines: Array<number> = [];
  const scanState = { hasAnyMock: false };

  const recordReset = (
    kind: TeardownResetKind,
    target: string | null,
    line: number,
    hook: TeardownHookKind | null,
    ctx: ExecCtx
  ): void => {
    const hit: TestSourceResetHit = { kind, target, hook, line };
    if (hook === null) {
      outsideTeardownResets.push(hit);
      return;
    }
    if (ctx === "active") activeResets.push(hit);
    else deadBranchResets.push(hit);
  };

  const scanNode = (
    node: unknown,
    hook: TeardownHookKind | null,
    ctx: ExecCtx,
    insideDeferredFn: boolean
  ): void => {
    if (Arr.isArray(node)) {
      let curCtx: ExecCtx = ctx;
      for (let i = 0; i < node.length; i += 1) {
        const item = node[i];
        scanNode(item, hook, curCtx, insideDeferredFn);
        if (definitelyTerminates(item)) {
          curCtx = "dead";
        } else if (mayTerminate(item)) {
          curCtx = downgrade(curCtx, "conditional");
        }
      }
      return;
    }
    if (!isRec(node)) return;
    const t = node["type"];
    const line = lineOf(node);

    if (t === "BlockStatement") {
      scanNode(node["body"], hook, ctx, insideDeferredFn);
      return;
    }

    if (t === "IfStatement") {
      scanNode(node["test"], hook, ctx, insideDeferredFn);
      const cond = evalConstBool(node["test"]);
      const consCtx = branchExecCtx(cond, ctx, true);
      const altCtx = branchExecCtx(cond, ctx, false);
      scanNode(node["consequent"], hook, consCtx, insideDeferredFn);
      if (node["alternate"] !== null && node["alternate"] !== undefined) {
        scanNode(node["alternate"], hook, altCtx, insideDeferredFn);
      }
      return;
    }

    if (t === "ConditionalExpression") {
      scanNode(node["test"], hook, ctx, insideDeferredFn);
      const cond = evalConstBool(node["test"]);
      const consCtx = branchExecCtx(cond, ctx, true);
      const altCtx = branchExecCtx(cond, ctx, false);
      scanNode(node["consequent"], hook, consCtx, insideDeferredFn);
      scanNode(node["alternate"], hook, altCtx, insideDeferredFn);
      return;
    }

    if (t === "LogicalExpression") {
      scanNode(node["left"], hook, ctx, insideDeferredFn);
      const op = node["operator"];
      let rightCtx: ExecCtx = downgrade(ctx, "conditional");
      if (op === "&&") {
        const l = evalConstBool(node["left"]);
        if (l === false) rightCtx = downgrade(ctx, "dead");
        else if (l === true) rightCtx = ctx;
      } else if (op === "||") {
        const l = evalConstBool(node["left"]);
        if (l === true) rightCtx = downgrade(ctx, "dead");
        else if (l === false) rightCtx = ctx;
      } else if (op === "??") {
        const n = isDefinitelyNullish(node["left"]);
        if (n === false) rightCtx = downgrade(ctx, "dead");
        else if (n === true) rightCtx = ctx;
      }
      scanNode(node["right"], hook, rightCtx, insideDeferredFn);
      return;
    }

    if (t === "TryStatement") {
      scanNode(
        node["block"],
        hook,
        downgrade(ctx, "conditional"),
        insideDeferredFn
      );
      if (node["handler"] !== null && node["handler"] !== undefined) {
        scanNode(
          node["handler"],
          hook,
          downgrade(ctx, "conditional"),
          insideDeferredFn
        );
      }
      if (node["finalizer"] !== null && node["finalizer"] !== undefined) {
        scanNode(node["finalizer"], hook, ctx, insideDeferredFn);
      }
      return;
    }

    if (t === "SwitchStatement") {
      scanNode(node["discriminant"], hook, ctx, insideDeferredFn);
      const cases = node["cases"];
      if (Arr.isArray(cases)) {
        for (const c of cases) {
          scanNode(c, hook, downgrade(ctx, "conditional"), insideDeferredFn);
        }
      }
      return;
    }

    if (
      t === "ForStatement" ||
      t === "ForInStatement" ||
      t === "ForOfStatement" ||
      t === "WhileStatement" ||
      t === "DoWhileStatement"
    ) {
      if (t === "WhileStatement" || t === "ForStatement") {
        const cond = evalConstBool(node["test"]);
        const bodyCtx =
          cond === false
            ? downgrade(ctx, "dead")
            : downgrade(ctx, "conditional");
        if (t === "ForStatement") {
          scanNode(node["init"], hook, ctx, insideDeferredFn);
          scanNode(node["test"], hook, ctx, insideDeferredFn);
          scanNode(node["update"], hook, bodyCtx, insideDeferredFn);
        } else {
          scanNode(node["test"], hook, ctx, insideDeferredFn);
        }
        scanNode(node["body"], hook, bodyCtx, insideDeferredFn);
        return;
      }
      scanNode(
        node["body"],
        hook,
        downgrade(ctx, "conditional"),
        insideDeferredFn
      );
      return;
    }

    if (t === "AssignmentExpression") {
      const hit = targetOfGlobalMember(node["left"]);
      if (hit !== null) {
        const isValidRestore =
          hook !== null &&
          !insideDeferredFn &&
          node["operator"] === "=" &&
          isSavedOriginalRestore(bindings, node["right"], hit.target);
        if (isValidRestore) {
          recordReset("explicit-global-restore", hit.target, line, hook, ctx);
        } else {
          mutations.push({ kind: hit.kind, target: hit.target, line });
        }
      }
      scanNode(node["right"], hook, ctx, insideDeferredFn);
      return;
    }

    if (t === "UpdateExpression") {
      const hit = targetOfGlobalMember(node["argument"]);
      if (hit !== null) {
        mutations.push({ kind: hit.kind, target: hit.target, line });
      }
      scanNode(node["argument"], hook, ctx, insideDeferredFn);
      return;
    }

    if (t === "UnaryExpression" && node["operator"] === "delete") {
      const hit = targetOfGlobalMember(node["argument"]);
      if (hit !== null) {
        if (hook !== null && !insideDeferredFn) {
          recordReset("explicit-global-restore", hit.target, line, hook, ctx);
        } else {
          mutations.push({ kind: hit.kind, target: hit.target, line });
        }
      }
      scanNode(node["argument"], hook, ctx, insideDeferredFn);
      return;
    }

    if (t === "CallExpression") {
      const callee = node["callee"];
      const args = Arr.isArray(node["arguments"]) ? node["arguments"] : [];

      const detectedHook = hookKindOf(callee, aliases);
      if (detectedHook !== null && hook === null && args.length > 0) {
        const hookCtx: ExecCtx = insideDeferredFn ? "dead" : ctx;
        const fn = args[0];
        if (isFunctionNode(fn) && isRec(fn)) {
          scanNode(fn["params"], detectedHook, "dead", true);
          scanNode(fn["body"], detectedHook, hookCtx, false);
        }
        for (let i = 1; i < args.length; i += 1) {
          scanNode(args[i], null, ctx, insideDeferredFn);
        }
        return;
      }

      if (
        isDescribeCall(callee, aliases) &&
        hook === null &&
        args.length >= 2
      ) {
        scanNode(callee, hook, ctx, insideDeferredFn);
        for (let i = 0; i < args.length; i += 1) {
          const arg = args[i];
          if (i === args.length - 1 && isFunctionNode(arg) && isRec(arg)) {
            scanNode(arg["params"], hook, "dead", true);
            scanNode(arg["body"], hook, ctx, insideDeferredFn);
          } else {
            scanNode(arg, hook, ctx, insideDeferredFn);
          }
        }
        return;
      }

      const viMethod = viMethodOf(callee, aliases);
      if (viMethod !== null) {
        const resetKind = resetKindOfViMethod(viMethod);
        if (resetKind !== null) {
          const resetTarget =
            resetKind === "unmock" ? propKeyName(args[0], true) : null;
          recordReset(
            resetKind,
            resetTarget,
            line,
            insideDeferredFn ? null : hook,
            ctx
          );
        } else if (viMethod === "stubGlobal") {
          const target = propKeyName(args[0], true);
          mutations.push({
            kind: "vi-stub-global",
            target: target === null ? null : `globalThis.${target}`,
            line,
          });
        } else if (viMethod === "stubEnv") {
          const target = propKeyName(args[0], true);
          mutations.push({
            kind: "vi-stub-env",
            target: target === null ? null : `process.env.${target}`,
            line,
          });
        } else if (viMethod === "spyOn") {
          if (
            args.length > 0 &&
            (isGlobalObjectExpr(args[0]) || isProcessEnvExpr(args[0]))
          ) {
            const target = propKeyName(args[1], true);
            mutations.push({
              kind: "vi-spy-global",
              target:
                target === null
                  ? null
                  : `${isProcessEnvExpr(args[0]) ? "process.env" : "globalThis"}.${target}`,
              line,
            });
          }
        } else if (viMethod === "mock") {
          scanState.hasAnyMock = true;
          mutations.push({
            kind: "vi-mock",
            target: propKeyName(args[0], true),
            line,
          });
        } else if (viMethod === "doMock") {
          scanState.hasAnyMock = true;
          mutations.push({
            kind: "vi-do-mock",
            target: propKeyName(args[0], true),
            line,
          });
        } else if (viMethod === "hoisted") {
          hoistedLines.push(line);
        }
      }

      const objHit = isGlobalOrEnvObjectCall(callee, args);
      if (objHit !== null) {
        if (hook !== null && !insideDeferredFn && objHit.isDelete) {
          recordReset(
            "explicit-global-restore",
            objHit.target,
            line,
            hook,
            ctx
          );
        } else {
          mutations.push({ kind: objHit.kind, target: objHit.target, line });
        }
      }

      scanNode(callee, hook, ctx, insideDeferredFn);
      for (const arg of args) {
        scanNode(arg, hook, ctx, insideDeferredFn);
      }
      return;
    }

    if (isFunctionNode(node)) {
      scanNode(node["params"], hook, "dead", true);
      scanNode(node["body"], hook, hook === null ? ctx : "dead", true);
      return;
    }

    for (const k in node) {
      if (!isMetaKey(k) && Rec.has(node, k)) {
        scanNode(node[k], hook, ctx, insideDeferredFn);
      }
    }
  };

  scanNode(programBody, null, "active", false);

  if (hoistedLines.length > 0 && scanState.hasAnyMock) {
    for (const line of hoistedLines) {
      mutations.push({ kind: "vi-hoisted-mock", target: null, line });
    }
  }

  return {
    parseErrors: [],
    mutations,
    activeResets,
    deadBranchResets,
    outsideTeardownResets,
  };
};

const isSharedWorker = (
  record: TestFileHygieneRecord,
  pool: TestReceiptWorkerPool | undefined
): boolean => {
  if (record.sharedWorker === true || record.isolate === false) return true;
  if (record.sharedWorker === false || record.isolate === true) return false;
  if (pool !== undefined)
    return pool.sharedWorker === true || pool.isolate === false;
  return true;
};

const isGlobalMutation = (k: GlobalOrMockMutationKind): boolean =>
  k === "global-assign" || k === "global-define";

const isEnvMutation = (k: GlobalOrMockMutationKind): boolean =>
  k === "process-env-assign";

const isMockMutation = (k: GlobalOrMockMutationKind): boolean =>
  k === "vi-mock" || k === "vi-do-mock" || k === "vi-hoisted-mock";

const explicitRestoreCovers = (
  activeResets: ReadonlyArray<TestSourceResetHit>,
  target: string | null
): boolean => {
  if (target === null) return false;
  return Arr.some(
    activeResets,
    (r) => r.kind === "explicit-global-restore" && r.target === target
  );
};

const unmockCovers = (
  activeResets: ReadonlyArray<TestSourceResetHit>,
  target: string | null
): boolean => {
  if (target === null) return false;
  return Arr.some(
    activeResets,
    (r) => r.kind === "unmock" && r.target === target
  );
};

const checkHygieneSource = (input: {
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
}): { readonly mutating: boolean } => {
  let sourceText: string | undefined;
  let sourceMissing = false;

  if (input.sourceMap !== undefined) {
    if (!input.sourceMap.has(input.lookupPath)) {
      sourceMissing = true;
    } else {
      const disk = input.sourceMap.get(input.lookupPath);
      if (disk === null || disk === undefined) {
        sourceMissing = true;
      } else {
        if (input.inlineSource !== undefined && input.inlineSource !== disk) {
          input.violations.push({
            code: "source-content-mismatch",
            filePath: input.filePath,
            detail: input.lookupPath,
            message: `Inline source for ${input.filePath} differs from disk source ${input.lookupPath}`,
          });
          return { mutating: false };
        }
        sourceText = disk;
      }
    }
    if (sourceMissing) {
      input.violations.push({
        code: "unresolved-source",
        filePath: input.filePath,
        detail: input.lookupPath,
        message: `Test source file missing, unreadable, symlinked, or invalid UTF-8: ${input.lookupPath}`,
      });
      return { mutating: false };
    }
  } else if (input.inlineSource !== undefined) {
    sourceText = input.inlineSource;
  } else if (input.scanReceiptFiles) {
    input.violations.push({
      code: "unresolved-source",
      filePath: input.filePath,
      detail: input.lookupPath,
      message: `Test source file missing for requested receipt scan: ${input.lookupPath}`,
    });
    return { mutating: false };
  }

  const scanned =
    sourceText === undefined
      ? undefined
      : scanTestSourceHygiene({
          source: sourceText,
          filePath: input.lookupPath,
        });

  if (scanned !== undefined && scanned.parseErrors.length > 0) {
    input.violations.push({
      code: "unparseable-test-source",
      filePath: input.filePath,
      detail: scanned.parseErrors[0] ?? "syntax error",
      message: `Unable to parse test source ${input.lookupPath}: ${scanned.parseErrors[0] ?? "syntax error"}`,
    });
    return { mutating: false };
  }

  const mutationHits: Array<{
    readonly kind: GlobalOrMockMutationKind;
    readonly target: string | null;
    readonly fromSource: boolean;
  }> = [];
  if (scanned !== undefined) {
    for (const m of scanned.mutations) {
      mutationHits.push({ kind: m.kind, target: m.target, fromSource: true });
    }
  }
  for (const k of input.declaredMutations) {
    mutationHits.push({ kind: k, target: null, fromSource: false });
  }

  if (mutationHits.length === 0) return { mutating: false };
  if (!input.shared) return { mutating: true };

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
  const hasResetModules = activeResetKinds.has("reset-modules");

  if (!hasResetModules) {
    input.violations.push({
      code: "missing-module-reset-in-teardown",
      filePath: input.filePath,
      message: `Shared-worker test ${input.filePath} mutates globals/mocks without active vi.resetModules() in afterEach/afterAll`,
    });
    if (hasDeadReset) {
      input.violations.push({
        code: "dead-branch-teardown-reset",
        filePath: input.filePath,
        message: `Test ${input.filePath} contains dead-branch or conditional teardown reset that is not guaranteed to run`,
      });
    }
  }

  const needsGlobalRestore = Arr.filter(mutationHits, (m) =>
    isGlobalMutation(m.kind)
  );
  const hasStubGlobal = Arr.some(
    mutationHits,
    (m) => m.kind === "vi-stub-global"
  );
  const needsEnvRestore = Arr.filter(mutationHits, (m) =>
    isEnvMutation(m.kind)
  );
  const hasStubEnv = Arr.some(mutationHits, (m) => m.kind === "vi-stub-env");
  const hasSpyGlobal = Arr.some(
    mutationHits,
    (m) => m.kind === "vi-spy-global"
  );
  const mockMutations = Arr.filter(mutationHits, (m) => isMockMutation(m.kind));

  const hasUnstubAllGlobals = activeResetKinds.has("unstub-all-globals");
  const hasUnstubAllEnvs = activeResetKinds.has("unstub-all-envs");
  const hasRestoreAllMocks = activeResetKinds.has("restore-all-mocks");
  const hasUnmock = activeResetKinds.has("unmock");

  const stubGlobalUncovered = hasStubGlobal && !hasUnstubAllGlobals;
  const directGlobalUncovered = Arr.some(needsGlobalRestore, (m) => {
    if (!m.fromSource) return !activeResetKinds.has("explicit-global-restore");
    return !explicitRestoreCovers(activeSourceResets, m.target);
  });
  if (stubGlobalUncovered || directGlobalUncovered) {
    input.violations.push({
      code: "missing-global-restore-in-teardown",
      filePath: input.filePath,
      message: `Shared-worker test ${input.filePath} mutates globals without vi.unstubAllGlobals() or matching restoration in afterEach/afterAll`,
    });
  }

  const stubEnvUncovered = hasStubEnv && !hasUnstubAllEnvs;
  const directEnvUncovered = Arr.some(needsEnvRestore, (m) => {
    if (!m.fromSource) return !activeResetKinds.has("explicit-global-restore");
    return !explicitRestoreCovers(activeSourceResets, m.target);
  });
  if (stubEnvUncovered || directEnvUncovered) {
    input.violations.push({
      code: "missing-env-restore-in-teardown",
      filePath: input.filePath,
      message: `Shared-worker test ${input.filePath} mutates process.env without vi.unstubAllEnvs() or matching restoration in afterEach/afterAll`,
    });
  }

  if (hasSpyGlobal && !hasRestoreAllMocks) {
    input.violations.push({
      code: "missing-mock-restore-in-teardown",
      filePath: input.filePath,
      message: `Shared-worker test ${input.filePath} spies on globals without vi.restoreAllMocks() in afterEach/afterAll`,
    });
  }

  const mockUncovered = Arr.some(mockMutations, (m) => {
    if (!m.fromSource) return !hasUnmock;
    if (m.kind === "vi-hoisted-mock") return !hasUnmock;
    return !unmockCovers(activeSourceResets, m.target);
  });
  if (mockUncovered) {
    input.violations.push({
      code: "missing-mock-restore-in-teardown",
      filePath: input.filePath,
      message: `Shared-worker test ${input.filePath} mocks modules without matching vi.unmock()/vi.doUnmock() in afterEach/afterAll`,
    });
  }

  if (hasDeadReset && hasResetModules) {
    input.violations.push({
      code: "dead-branch-teardown-reset",
      filePath: input.filePath,
      message: `Test ${input.filePath} contains dead-branch or conditional teardown reset`,
    });
  }

  return { mutating: true };
};

const evaluateHygiene = (input: {
  readonly records: ReadonlyArray<TestFileHygieneRecord>;
  readonly pool: TestReceiptWorkerPool | undefined;
  readonly sourceMap: ReadonlyMap<string, string | null> | undefined;
  readonly scanReceiptFiles: boolean;
  readonly receiptFileSet: ReadonlySet<string>;
  readonly violations: Array<TestReceiptIntegrityFinding>;
}): {
  readonly checkedHygieneFiles: ReadonlyArray<string>;
  readonly sharedWorkerFiles: number;
  readonly mutatingFiles: number;
} => {
  const checkedHygieneFiles: Array<string> = [];
  const seenPaths = new Set<string>();
  let sharedWorkerFiles = 0;
  let mutatingFiles = 0;

  const sortedRecords = kit.sortBy(input.records, (h) =>
    canonicalJson([h.filePath, canonicalJson(canonicalHygieneRecord(h))])
  );

  for (const rec of sortedRecords) {
    if (seenPaths.has(rec.filePath)) {
      input.violations.push({
        code: "duplicate-hygiene-record",
        filePath: rec.filePath,
        message: `Duplicate hygiene record for ${rec.filePath}`,
      });
      continue;
    }
    seenPaths.add(rec.filePath);
    checkedHygieneFiles.push(rec.filePath);

    const shared = isSharedWorker(rec, input.pool);
    if (shared) sharedWorkerFiles += 1;

    const lookupPath = rec.sourcePath ?? rec.filePath;
    const primary = checkHygieneSource({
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
    let isMutating = primary.mutating;

    if (
      input.scanReceiptFiles &&
      lookupPath !== rec.filePath &&
      input.receiptFileSet.has(rec.filePath)
    ) {
      const actual = checkHygieneSource({
        filePath: rec.filePath,
        lookupPath: rec.filePath,
        inlineSource: undefined,
        shared,
        declaredMutations: [],
        declaredResets: [],
        teardownHook: undefined,
        sourceMap: input.sourceMap,
        scanReceiptFiles: true,
        violations: input.violations,
      });
      if (actual.mutating) isMutating = true;
    }

    if (isMutating) mutatingFiles += 1;
  }

  return { checkedHygieneFiles, sharedWorkerFiles, mutatingFiles };
};

const evaluateValidated = (
  input: TestReceiptIntegrityInput,
  sources: ReadonlyArray<TestReceiptIntegritySource> | undefined
): TestReceiptIntegrityVerdict => {
  const inputDigest = computeTestReceiptIntegrityInputDigest(input);
  const sourcesDigest =
    sources === undefined
      ? null
      : computeTestReceiptIntegritySourcesDigest(sources);
  const sourceMap =
    sources === undefined
      ? undefined
      : new Map(Arr.map(sources, (s) => [s.path, s.content] as const));

  const violations: Array<TestReceiptIntegrityFinding> = [];

  let minPassed = 1;
  let minAssertions = 1;
  if (input.parserPolicy !== undefined) {
    const p = input.parserPolicy;
    if (
      p.minExecutedPassedTests < 1 ||
      p.minExecutedAssertions < 1 ||
      p.requireExecutedCountsOnPassed !== true
    ) {
      violations.push({
        code: "weak-parser-policy",
        filePath: "<parser-policy>",
        message:
          "CI receipt parser policy must require minExecutedPassedTests >= 1, minExecutedAssertions >= 1, and requireExecutedCountsOnPassed === true",
      });
    }
    minPassed = Math.max(1, p.minExecutedPassedTests);
    minAssertions = Math.max(1, p.minExecutedAssertions);
  }

  const requiredSet = new Set<string>();
  const requiredInput = sortStrings(input.requiredFiles ?? []);
  for (const req of requiredInput) {
    if (requiredSet.has(req)) {
      violations.push({
        code: "duplicate-required-file",
        filePath: req,
        message: `Duplicate required file entry: ${req}`,
      });
    } else {
      requiredSet.add(req);
    }
  }

  if (input.files.length === 0) {
    violations.push({
      code: "empty-receipt",
      filePath: "<receipt>",
      message: "Test receipt contains zero files",
    });
  }

  const sortedFiles = kit.sortBy(input.files, (f) =>
    canonicalJson([f.filePath, canonicalJson(canonicalFileEntry(f))])
  );

  const seenFiles = new Set<string>();
  const checkedFiles: Array<string> = [];
  let sumPassed = 0;
  let sumFailed = 0;
  let sumSkipped = 0;
  let sumTodo = 0;
  let sumPending = 0;
  let sumAssertions = 0;
  let validPassedTests = 0;
  let validExecutedAssertions = 0;

  for (const file of sortedFiles) {
    if (seenFiles.has(file.filePath)) {
      violations.push({
        code: "duplicate-file-receipt",
        filePath: file.filePath,
        message: `Duplicate file receipt: ${file.filePath}`,
      });
      continue;
    }
    seenFiles.add(file.filePath);
    checkedFiles.push(file.filePath);

    const nextPassed = sumPassed + file.passedTests;
    const nextFailed = sumFailed + file.failedTests;
    const nextSkipped = sumSkipped + file.skippedTests;
    const nextTodo = sumTodo + file.todoTests;
    const nextPending = sumPending + file.pendingTests;
    const nextAssertions = sumAssertions + file.executedAssertions;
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
    sumPassed = nextPassed;
    sumFailed = nextFailed;
    sumSkipped = nextSkipped;
    sumTodo = nextTodo;
    sumPending = nextPending;
    sumAssertions = nextAssertions;

    const sumCounts =
      file.passedTests +
      file.failedTests +
      file.skippedTests +
      file.todoTests +
      file.pendingTests;
    const sumMatchesTotal =
      Number.isSafeInteger(file.passedTests + file.failedTests) &&
      Number.isSafeInteger(file.skippedTests + file.todoTests) &&
      Number.isSafeInteger(sumCounts) &&
      sumCounts === file.totalTests;
    if (!sumMatchesTotal) {
      violations.push({
        code: "inconsistent-test-counts",
        filePath: file.filePath,
        message: `Count mismatch for ${file.filePath}: sum(${String(sumCounts)}) !== totalTests(${String(file.totalTests)})`,
      });
    }

    const assertionMatches =
      file.assertionCount === undefined ||
      file.assertionCount === file.executedAssertions;
    if (!assertionMatches) {
      violations.push({
        code: "inconsistent-test-counts",
        filePath: file.filePath,
        message: `Assertion count mismatch for ${file.filePath}: assertionCount(${String(file.assertionCount)}) !== executedAssertions(${String(file.executedAssertions)})`,
      });
    }

    const isRequired = file.required === true || requiredSet.has(file.filePath);

    if (file.status === "passed" && file.failedTests > 0) {
      violations.push({
        code: "failed-tests-marked-passed",
        filePath: file.filePath,
        message: `File ${file.filePath} claims status "passed" with ${String(file.failedTests)} failed tests`,
      });
    } else if (file.status === "failed" || file.failedTests > 0) {
      violations.push({
        code: "file-status-failed",
        filePath: file.filePath,
        message: `File ${file.filePath} failed (${String(file.failedTests)} failed tests)`,
      });
    }

    if (file.status === "failed" && file.failedTests === 0) {
      violations.push({
        code: "inconsistent-test-counts",
        filePath: file.filePath,
        message: `File ${file.filePath} reports status "failed" with 0 failed tests`,
      });
    } else if (
      file.status === "skipped" &&
      (file.skippedTests === 0 || file.passedTests > 0)
    ) {
      violations.push({
        code: "inconsistent-test-counts",
        filePath: file.filePath,
        message: `File ${file.filePath} reports status "skipped" with ${String(file.skippedTests)} skipped and ${String(file.passedTests)} passed tests`,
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

    if (file.status === "passed") {
      if (file.passedTests < minPassed) {
        if (
          file.passedTests === 0 &&
          file.skippedTests > 0 &&
          file.failedTests === 0 &&
          file.todoTests === 0 &&
          file.pendingTests === 0
        ) {
          violations.push({
            code: "skipped-only-passed-file",
            filePath: file.filePath,
            message: `File ${file.filePath} reports status "passed" with only skipped tests (${String(file.skippedTests)} skipped, 0 executed)`,
          });
        } else if (
          file.passedTests === 0 &&
          file.todoTests > 0 &&
          file.failedTests === 0 &&
          file.skippedTests === 0 &&
          file.pendingTests === 0
        ) {
          violations.push({
            code: "todo-only-passed-file",
            filePath: file.filePath,
            message: `File ${file.filePath} reports status "passed" with only todo tests (${String(file.todoTests)} todo, 0 executed)`,
          });
        } else {
          violations.push({
            code: "zero-executed-passed-tests",
            filePath: file.filePath,
            message: `File ${file.filePath} reports status "passed" with ${String(file.passedTests)} executed passed tests (required >= ${String(minPassed)})`,
          });
        }
      }
      if (file.executedAssertions < minAssertions) {
        violations.push({
          code: "insufficient-executed-assertions",
          filePath: file.filePath,
          message: `File ${file.filePath} reports status "passed" with ${String(file.executedAssertions)} executed assertions (required >= ${String(minAssertions)})`,
        });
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
    } else if (isRequired && file.status !== "failed") {
      violations.push({
        code: "required-file-not-executed",
        filePath: file.filePath,
        message: `Required file ${file.filePath} has non-passed status "${file.status}"`,
      });
    } else if (
      file.passedTests > 0 &&
      file.executedAssertions < minAssertions
    ) {
      violations.push({
        code: "insufficient-executed-assertions",
        filePath: file.filePath,
        message: `File ${file.filePath} has ${String(file.passedTests)} passed tests but only ${String(file.executedAssertions)} executed assertions (required >= ${String(minAssertions)})`,
      });
    }
  }

  for (const req of requiredSet) {
    if (!seenFiles.has(req)) {
      violations.push({
        code: "missing-required-file",
        filePath: req,
        message: `Required test file is missing from receipt: ${req}`,
      });
    }
  }

  if (
    input.files.length > 0 &&
    (validPassedTests < 1 || validExecutedAssertions < 1)
  ) {
    violations.push({
      code: "vacuous-receipt",
      filePath: "<receipt>",
      message: `Receipt executed ${String(validPassedTests)} coherent passed tests and ${String(validExecutedAssertions)} assertions across valid passed files (require >= 1 each)`,
    });
  }

  const scanReceiptFiles = input.scanReceiptFiles === true;
  const baseHygiene = input.hygiene ?? [];
  const hygieneByFile = new Set(Arr.map(baseHygiene, (h) => h.filePath));
  const extraHygiene: Array<TestFileHygieneRecord> = scanReceiptFiles
    ? Arr.flatMap([...seenFiles], (filePath) =>
        hygieneByFile.has(filePath) ? [] : [{ filePath }]
      )
    : [];
  const allHygiene = [...baseHygiene, ...extraHygiene];

  const hygieneStats = evaluateHygiene({
    records: allHygiene,
    pool: input.workerPool,
    sourceMap,
    scanReceiptFiles,
    receiptFileSet: seenFiles,
    violations,
  });

  return buildVerdict({
    receiptId: input.receiptId,
    inputDigest,
    sourcesDigest,
    checkedFiles,
    checkedHygieneFiles: hygieneStats.checkedHygieneFiles,
    totals: {
      files: seenFiles.size,
      requiredFiles: requiredSet.size,
      passedTests: validPassedTests,
      failedTests: sumFailed,
      skippedTests: sumSkipped,
      todoTests: sumTodo,
      pendingTests: sumPending,
      executedAssertions: validExecutedAssertions,
      hygieneFiles: hygieneStats.checkedHygieneFiles.length,
      sharedWorkerFiles: hygieneStats.sharedWorkerFiles,
      mutatingFiles: hygieneStats.mutatingFiles,
    },
    violations,
  });
};

export const evaluateTestReceiptIntegritySeam = (
  raw: unknown
): TestReceiptIntegrityVerdict => {
  const decoded = decodeTestReceiptIntegrityInput(raw);
  if (Result.isFailure(decoded)) {
    return refuseTestReceiptIntegrity(decoded.failure.message);
  }
  return evaluateValidated(decoded.success, undefined);
};

export const evaluateTestReceiptIntegritySeamJson = (
  raw: string
): TestReceiptIntegrityVerdict => {
  const decoded = decodeTestReceiptIntegrityInputJson(raw);
  if (Result.isFailure(decoded)) {
    return refuseTestReceiptIntegrity(decoded.failure);
  }
  return evaluateValidated(decoded.success, undefined);
};

export const evaluateTestReceiptIntegritySeamWithSources = ({
  input,
  sources,
}: {
  readonly input: TestReceiptIntegrityInput;
  readonly sources: ReadonlyArray<TestReceiptIntegritySource>;
}): TestReceiptIntegrityVerdict => {
  const decoded = decodeTestReceiptIntegrityInput(input);
  if (Result.isFailure(decoded)) {
    return refuseTestReceiptIntegrity(decoded.failure.message);
  }
  const sourceBoundsErr = checkSourcesBounds(sources);
  if (sourceBoundsErr !== undefined) {
    return refuseTestReceiptIntegrity(
      `Invalid test-receipt-integrity sources: ${sourceBoundsErr}`
    );
  }
  return evaluateValidated(decoded.success, sources);
};
