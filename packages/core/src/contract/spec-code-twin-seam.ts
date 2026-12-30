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
  evaluateTestReceiptIntegritySeam,
  TestReceiptFileEntry,
  TestReceiptParserPolicy,
} from "./test-receipt-integrity-seam.ts";
import {
  digestOf,
  Sha256Digest as H,
  kit,
  Nat,
  sha256Digest,
  strict,
} from "./text.ts";

export const SPEC_CODE_TWIN_SCHEMA_VERSION = "spec-code-twin-seam/1" as const;

export const SUPPORTED_SPOCK_VERSION = "0.21.0" as const;

export const SPEC_CODE_TWIN_SCOPE_NOTE =
  "A recorded trace establishes refinement only for the runs that were recorded; it does not prove unrecorded executions." as const;

export const MAX_SPEC_CODE_TWIN_SPECS = 64;
export const MAX_SPEC_CODE_TWIN_SYMBOLS = 256;
export const MAX_SPEC_CODE_TWIN_TRACES = 64;
export const MAX_SPEC_CODE_TWIN_TRACE_STEPS = 4096;
export const MAX_SPEC_CODE_TWIN_CONTROLS = 256;
export const MAX_SPEC_CODE_TWIN_SOURCES = 512;
export const MAX_SPEC_CODE_TWIN_SOURCE_CHARS = 1_048_576;
export const MAX_SPEC_CODE_TWIN_PATH_LENGTH = 512;
export const MAX_SPEC_CODE_TWIN_SYMBOL_LENGTH = 256;
export const MAX_SPEC_CODE_TWIN_DIAGNOSTICS = 256;

const PATH_PART = /^(?!\.{1,2}$)[A-Za-z0-9_@.+-]+$/u;
const GIT_SHA_RE = /^[0-9a-f]{40}$/u;
const SEMVER_RE = /^(0|[1-9]\d*)\.(0|[1-9]\d*)\.(0|[1-9]\d*)$/u;
const FORBIDDEN_KEYS: ReadonlySet<string> = new Set([
  "__proto__",
  "constructor",
  "prototype",
]);

const {
  Struct: St,
  Array: A,
  Literal: L,
  Literals: Lit,
  Union: U,
  optionalKey: Opt,
} = S;

const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "count cannot be -0")
);

export const SpecCodeTwinRepoPath = NB.check(
  S.makeFilter(
    (p: string) =>
      (p.length <= MAX_SPEC_CODE_TWIN_PATH_LENGTH &&
        isConfinedPath(p) &&
        Arr.every(Str.split("/")(p), (part) => PATH_PART.test(part))) ||
      "path must be a normalized repo-relative file"
  )
);
export type SpecCodeTwinRepoPath = typeof SpecCodeTwinRepoPath.Type;

export const SpecCodeTwinSymbolName = NB.check(
  S.makeFilter(
    (s: string) =>
      (Str.trim(s) === s &&
        s.length <= MAX_SPEC_CODE_TWIN_SYMBOL_LENGTH &&
        !FORBIDDEN_KEYS.has(s)) ||
      "symbol must be trimmed, non-reserved, and within length limit"
  )
);
export type SpecCodeTwinSymbolName = typeof SpecCodeTwinSymbolName.Type;

export const SpecCodeTwinCommitSha = NB.check(
  S.makeFilter(
    (s: string) =>
      GIT_SHA_RE.test(s) || "commit must be a 40-character lowercase hex SHA"
  )
);
export type SpecCodeTwinCommitSha = typeof SpecCodeTwinCommitSha.Type;

export const SpecCodeTwinLanguage = Lit([
  "typescript",
  "javascript",
  "rust",
  "lean",
]);
export type SpecCodeTwinLanguage = typeof SpecCodeTwinLanguage.Type;

export const SpecCodeTwinRule = Lit([
  "symbol-changed",
  "symbol-renamed",
  "symbol-moved",
  "symbol-deleted",
  "commit-content-mismatch",
  "shallow-clone",
  "missing-commit",
  "twin-test-missing",
  "twin-test-repeated",
  "twin-test-skipped",
  "twin-test-focused",
  "twin-test-filtered",
  "twin-test-retried",
  "twin-test-stale",
  "twin-test-receipt-violation",
  "unsupported-spock-version",
  "empty-trace",
  "truncated-trace",
  "unknown-action",
  "spock-timeout",
  "refinement-requires-failed",
  "refinement-ensures-failed",
  "refinement-invariant-failed",
  "refinement-guarantee-failed",
  "refinement-diverged",
]);
export type SpecCodeTwinRule = typeof SpecCodeTwinRule.Type;

export const SPEC_CODE_TWIN_RULES: ReadonlyArray<SpecCodeTwinRule> = [
  "symbol-changed",
  "symbol-renamed",
  "symbol-moved",
  "symbol-deleted",
  "commit-content-mismatch",
  "shallow-clone",
  "missing-commit",
  "twin-test-missing",
  "twin-test-repeated",
  "twin-test-skipped",
  "twin-test-focused",
  "twin-test-filtered",
  "twin-test-retried",
  "twin-test-stale",
  "twin-test-receipt-violation",
  "unsupported-spock-version",
  "empty-trace",
  "truncated-trace",
  "unknown-action",
  "spock-timeout",
  "refinement-requires-failed",
  "refinement-ensures-failed",
  "refinement-invariant-failed",
  "refinement-guarantee-failed",
  "refinement-diverged",
];

export const SpecCodeTwinViolationCode = Lit([
  "invalid-input",
  "empty-declaration",
  "zero-checked-items",
  "duplicate-spec-id",
  "duplicate-symbol-id",
  "duplicate-trace-id",
  "unresolved-source",
  "unparseable-source",
  "symbol-ambiguous",
  "symbol-changed",
  "symbol-renamed",
  "symbol-moved",
  "symbol-deleted",
  "commit-content-mismatch",
  "shallow-clone",
  "missing-commit",
  "twin-test-missing",
  "twin-test-repeated",
  "twin-test-skipped",
  "twin-test-focused",
  "twin-test-filtered",
  "twin-test-retried",
  "twin-test-stale",
  "twin-test-receipt-violation",
  "unsupported-spock-version",
  "empty-trace",
  "truncated-trace",
  "unknown-action",
  "spock-timeout",
  "spock-error",
  "trace-mismatch",
  "refinement-requires-failed",
  "refinement-ensures-failed",
  "refinement-invariant-failed",
  "refinement-guarantee-failed",
  "refinement-guarantees-unchecked",
  "refinement-diverged",
  "unused-action",
  "unused-rule",
  "missing-planted-control",
  "duplicate-planted-control",
  "noop-planted-control",
  "unnoticed-planted-control",
  "misattributed-planted-control",
]);
export type SpecCodeTwinViolationCode = typeof SpecCodeTwinViolationCode.Type;

export const SpecCodeTwinCategory = Lit([
  "input",
  "sync",
  "twin",
  "refinement",
  "control",
]);
export type SpecCodeTwinCategory = typeof SpecCodeTwinCategory.Type;

export const SpecCodeTwinSeverity = Lit(["finding", "refusal"]);
export type SpecCodeTwinSeverity = typeof SpecCodeTwinSeverity.Type;

export const SpecCodeTwinSymbolBinding = St({
  id: SpecCodeTwinSymbolName,
  language: SpecCodeTwinLanguage,
  path: SpecCodeTwinRepoPath,
  symbol: SpecCodeTwinSymbolName,
  contentDigest: H,
  commit: Opt(SpecCodeTwinCommitSha),
});
export type SpecCodeTwinSymbolBinding = typeof SpecCodeTwinSymbolBinding.Type;

export const SpecCodeTwinAssertionResult = St({
  title: NB,
  fullName: Opt(NB),
  ancestorTitles: Opt(A(NB)),
  status: NB,
  retryCount: Opt(StrictNat),
  retries: Opt(StrictNat),
  invocations: Opt(StrictNat),
  numPassingAsserts: Opt(StrictNat),
  failureMessages: Opt(A(S.String)),
});
export type SpecCodeTwinAssertionResult =
  typeof SpecCodeTwinAssertionResult.Type;

export const SpecCodeTwinSuiteResult = St({
  name: NB,
  status: Opt(NB),
  assertionResults: A(SpecCodeTwinAssertionResult),
});
export type SpecCodeTwinSuiteResult = typeof SpecCodeTwinSuiteResult.Type;

export const SpecCodeTwinTestReport = St({
  sourceDigests: S.Record(SpecCodeTwinRepoPath, H),
  filtered: Opt(S.Boolean),
  filterPattern: Opt(S.String),
  testResults: A(SpecCodeTwinSuiteResult),
});
export type SpecCodeTwinTestReport = typeof SpecCodeTwinTestReport.Type;

export const SpecCodeTwinRef = St({
  path: SpecCodeTwinRepoPath,
  test: NB,
  requireAssertions: Opt(S.Boolean),
  parserPolicy: Opt(TestReceiptParserPolicy),
  receiptFile: TestReceiptFileEntry,
  report: U([SpecCodeTwinTestReport, S.String]),
});
export type SpecCodeTwinRef = typeof SpecCodeTwinRef.Type;

export const SpecCodeTwinTraceStep = St({
  action: NB,
  args: Opt(A(S.Unknown)),
  state: S.Record(NB, S.Unknown),
});
export type SpecCodeTwinTraceStep = typeof SpecCodeTwinTraceStep.Type;

export const SpecCodeTwinTraceRecord = St({
  traceId: SpecCodeTwinSymbolName,
  steps: A(SpecCodeTwinTraceStep),
  complete: S.Boolean,
  timedOut: Opt(S.Boolean),
  exitCode: Opt(S.Int),
  spockTraceJson: Opt(S.String),
  spockTraceDigest: Opt(H),
});
export type SpecCodeTwinTraceRecord = typeof SpecCodeTwinTraceRecord.Type;

export const SpecCodeTwinRefinement = St({
  traces: A(SpecCodeTwinTraceRecord),
  spockCheckJson: Opt(S.String),
  requireAllActions: Opt(S.Boolean),
  requireAllRules: Opt(S.Boolean),
  requireGuaranteesCheck: Opt(S.Boolean),
});
export type SpecCodeTwinRefinement = typeof SpecCodeTwinRefinement.Type;

export const SpecCodeTwinSpec = St({
  id: SpecCodeTwinSymbolName,
  specPath: SpecCodeTwinRepoPath,
  modelName: SpecCodeTwinSymbolName,
  specDigest: Opt(H),
  symbols: S.NonEmptyArray(SpecCodeTwinSymbolBinding),
  twinTestRef: SpecCodeTwinRef,
  refinement: SpecCodeTwinRefinement,
});
export type SpecCodeTwinSpec = typeof SpecCodeTwinSpec.Type;

export const SpecCodeTwinSource = St({
  path: SpecCodeTwinRepoPath,
  content: S.NullOr(S.String),
});
export type SpecCodeTwinSource = typeof SpecCodeTwinSource.Type;

export const SpecCodeTwinCommitInfo = St({
  sha: SpecCodeTwinCommitSha,
  present: S.Boolean,
});
export type SpecCodeTwinCommitInfo = typeof SpecCodeTwinCommitInfo.Type;

export const SpecCodeTwinCommitSnapshot = St({
  commit: SpecCodeTwinCommitSha,
  path: SpecCodeTwinRepoPath,
  content: S.NullOr(S.String),
});
export type SpecCodeTwinCommitSnapshot = typeof SpecCodeTwinCommitSnapshot.Type;

export const SpecCodeTwinGitState = St({
  shallow: S.Boolean,
  commits: A(SpecCodeTwinCommitInfo),
  snapshots: A(SpecCodeTwinCommitSnapshot),
});
export type SpecCodeTwinGitState = typeof SpecCodeTwinGitState.Type;

export const SpecCodeTwinPlantedControl = St({
  controlId: SpecCodeTwinSymbolName,
  targetRule: SpecCodeTwinRule,
  baselineSpecId: SpecCodeTwinSymbolName,
  mutatedSpec: SpecCodeTwinSpec,
  mutatedSpockVersion: Opt(S.String),
  mutatedSources: Opt(A(SpecCodeTwinSource)),
  mutatedGitState: Opt(SpecCodeTwinGitState),
});
export type SpecCodeTwinPlantedControl = typeof SpecCodeTwinPlantedControl.Type;

export const SpecCodeTwinInput = St({
  schemaVersion: L(SPEC_CODE_TWIN_SCHEMA_VERSION),
  seamId: NB,
  spockVersion: NB,
  specs: A(SpecCodeTwinSpec),
  plantedControls: A(SpecCodeTwinPlantedControl),
});
export type SpecCodeTwinInput = typeof SpecCodeTwinInput.Type;

export const SpecCodeTwinFinding = St({
  code: SpecCodeTwinViolationCode,
  category: SpecCodeTwinCategory,
  severity: SpecCodeTwinSeverity,
  specPath: NB,
  target: NB,
  detail: Opt(NB),
  message: NB,
});
export type SpecCodeTwinFinding = typeof SpecCodeTwinFinding.Type;

export const SpecCodeTwinUnchecked = St({
  target: NB,
  reason: NB,
});
export type SpecCodeTwinUnchecked = typeof SpecCodeTwinUnchecked.Type;

export const SpecCodeTwinModelCoverage = St({
  specId: NB,
  specPath: NB,
  modelName: NB,
  exercisedActions: A(NB),
  unusedActions: A(NB),
  exercisedRules: A(NB),
  unusedRules: A(NB),
});
export type SpecCodeTwinModelCoverage = typeof SpecCodeTwinModelCoverage.Type;

export const SpecCodeTwinChecked = St({
  specs: A(NB),
  symbols: A(NB),
  twinTests: A(NB),
  traces: A(NB),
  plantedControls: A(NB),
});
export type SpecCodeTwinChecked = typeof SpecCodeTwinChecked.Type;

export const SpecCodeTwinCounts = St({
  specs: StrictNat,
  symbols: StrictNat,
  twinTests: StrictNat,
  traces: StrictNat,
  plantedControls: StrictNat,
  totalChecked: StrictNat,
  findings: StrictNat,
  refusals: StrictNat,
  unusedActions: StrictNat,
  unusedRules: StrictNat,
  couldNotCheck: StrictNat,
});
export type SpecCodeTwinCounts = typeof SpecCodeTwinCounts.Type;

export const SpecCodeTwinVerdict = St({
  schemaVersion: L(SPEC_CODE_TWIN_SCHEMA_VERSION),
  seamId: NB,
  accepted: S.Boolean,
  scopeNote: L(SPEC_CODE_TWIN_SCOPE_NOTE),
  inputDigest: S.NullOr(H),
  sourcesDigest: S.NullOr(H),
  checked: SpecCodeTwinChecked,
  counts: SpecCodeTwinCounts,
  couldNotCheck: A(SpecCodeTwinUnchecked),
  modelCoverage: A(SpecCodeTwinModelCoverage),
  findings: A(SpecCodeTwinFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.findings.length === 0 && v.counts.totalChecked > 0)
      ? undefined
      : "accepted iff zero findings and at least one checked item"
  )
);
export type SpecCodeTwinVerdict = typeof SpecCodeTwinVerdict.Type;

export const isSupportedSpockVersion = (raw: string): boolean => {
  if (typeof raw !== "string") return false;
  const trimmed = Str.trim(raw);
  const cleaned = Str.startsWith("spock ")(trimmed)
    ? Str.trim(Str.slice("spock ".length)(trimmed))
    : trimmed;
  const match = SEMVER_RE.exec(cleaned);
  if (match === null) return false;
  const major = Number(match[1]);
  const minor = Number(match[2]);
  const patch = Number(match[3]);
  return (
    Number.isSafeInteger(major) &&
    Number.isSafeInteger(minor) &&
    Number.isSafeInteger(patch) &&
    major === 0 &&
    minor === 21
  );
};

const sortStrings = (xs: ReadonlyArray<string>): ReadonlyArray<string> =>
  Arr.sort(xs, Order.String);

const normalizeText = (s: string): string =>
  Str.trim(Str.replaceAll("\r\n", "\n")(s));

const normalizePath = (p: string): string =>
  Str.replace(/^\.\//u, "")(Str.replaceAll("\\", "/")(p));

const findForbiddenKey = (
  value: unknown,
  seen: WeakSet<object>,
  depth: number
): string | undefined => {
  if (depth > 64 || typeof value !== "object" || value === null)
    return undefined;
  if (seen.has(value)) return undefined;
  seen.add(value);
  if (Arr.isArray(value)) {
    for (const item of value) {
      const hit = findForbiddenKey(item, seen, depth + 1);
      if (hit !== undefined) return hit;
    }
    return undefined;
  }
  for (const key of Object.getOwnPropertyNames(value)) {
    if (FORBIDDEN_KEYS.has(key)) return key;
  }
  if (isPlainRecord(value)) {
    for (const [, v] of Rec.toEntries(value)) {
      const hit = findForbiddenKey(v, seen, depth + 1);
      if (hit !== undefined) return hit;
    }
  }
  return undefined;
};

const toJsonSafe = (value: unknown, depth = 0): S.Json => {
  if (depth > 64 || value === null || value === undefined) return null;
  if (typeof value === "boolean" || typeof value === "string") return value;
  if (typeof value === "number")
    return Number.isFinite(value) ? value : String(value);
  if (Arr.isArray(value))
    return Arr.map(value, (item) => toJsonSafe(item, depth + 1));
  if (isPlainRecord(value)) {
    const entries: Array<readonly [string, S.Json]> = [];
    for (const [k, v] of Rec.toEntries(value)) {
      if (v !== undefined) entries.push([k, toJsonSafe(v, depth + 1)]);
    }
    return Rec.fromEntries(entries);
  }
  if (typeof value === "bigint" || typeof value === "symbol")
    return String(value);
  return null;
};

const checkSourcesBounds = (
  sources: ReadonlyArray<SpecCodeTwinSource>
): string | undefined => {
  if (!Arr.isArray(sources)) return "sources must be an array";
  if (sources.length > MAX_SPEC_CODE_TWIN_SOURCES)
    return `sources exceed max count ${String(MAX_SPEC_CODE_TWIN_SOURCES)}`;
  const seen = new Set<string>();
  for (const s of sources) {
    if (!isPlainRecord(s)) return "source entry must be a plain object";
    if (!isNonBlankWellFormed(s["path"]))
      return "source path must be non-blank well-formed text";
    if (
      s["path"].length > MAX_SPEC_CODE_TWIN_PATH_LENGTH ||
      !isConfinedPath(s["path"])
    )
      return `source path is invalid or escapes root: ${s["path"]}`;
    if (seen.has(s["path"])) return `duplicate source path: ${s["path"]}`;
    seen.add(s["path"]);
    const content = s["content"];
    if (content !== null) {
      if (
        typeof content !== "string" ||
        !content.isWellFormed() ||
        Str.includes("\0")(content)
      )
        return `source content must be null or well-formed text: ${s["path"]}`;
      if (content.length > MAX_SPEC_CODE_TWIN_SOURCE_CHARS)
        return `source content exceeds max chars: ${s["path"]}`;
    }
  }
  return undefined;
};

const checkInputBounds = (raw: unknown): string | undefined => {
  const badKey = findForbiddenKey(raw, new WeakSet(), 0);
  if (badKey !== undefined) return `forbidden object key detected: ${badKey}`;
  if (!isPlainRecord(raw)) return "input must be a plain object";
  const specs = raw["specs"];
  if (Arr.isArray(specs) && specs.length > MAX_SPEC_CODE_TWIN_SPECS)
    return `specs exceed max count ${String(MAX_SPEC_CODE_TWIN_SPECS)}`;
  if (Arr.isArray(specs)) {
    let symbolCount = 0;
    let traceCount = 0;
    for (const sp of specs) {
      if (!isPlainRecord(sp)) continue;
      const syms = sp["symbols"];
      if (Arr.isArray(syms)) symbolCount += syms.length;
      const ref = sp["refinement"];
      if (isPlainRecord(ref) && Arr.isArray(ref["traces"])) {
        traceCount += ref["traces"].length;
        for (const tr of ref["traces"]) {
          if (
            isPlainRecord(tr) &&
            Arr.isArray(tr["steps"]) &&
            tr["steps"].length > MAX_SPEC_CODE_TWIN_TRACE_STEPS
          )
            return `trace steps exceed max count ${String(MAX_SPEC_CODE_TWIN_TRACE_STEPS)}`;
        }
      }
    }
    if (symbolCount > MAX_SPEC_CODE_TWIN_SYMBOLS)
      return `symbols exceed max count ${String(MAX_SPEC_CODE_TWIN_SYMBOLS)}`;
    if (traceCount > MAX_SPEC_CODE_TWIN_TRACES)
      return `traces exceed max count ${String(MAX_SPEC_CODE_TWIN_TRACES)}`;
  }
  const controls = raw["plantedControls"];
  if (Arr.isArray(controls) && controls.length > MAX_SPEC_CODE_TWIN_CONTROLS)
    return `plantedControls exceed max count ${String(MAX_SPEC_CODE_TWIN_CONTROLS)}`;
  return undefined;
};

export const decodeSpecCodeTwinInput = (
  raw: unknown
): Result.Result<SpecCodeTwinInput, string> => {
  const boundsErr = checkInputBounds(raw);
  if (boundsErr !== undefined) return Result.fail(boundsErr);
  return Result.mapError(
    S.decodeUnknownResult(SpecCodeTwinInput)(raw, strict),
    (e) => e.message
  );
};

export const decodeSpecCodeTwinInputJson = (
  raw: string
): Result.Result<SpecCodeTwinInput, string> => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  return decodeSpecCodeTwinInput(parsed.success);
};

export const computeSpecCodeTwinInputDigest = (input: SpecCodeTwinInput): H =>
  digestOf("spec-code-twin-input/1", [canonicalJson(toJsonSafe(input))]);

export const computeSpecCodeTwinSourcesDigest = (
  sources: ReadonlyArray<SpecCodeTwinSource>
): H => {
  const sorted = kit.sortBy(sources, (s) => s.path);
  return digestOf("spec-code-twin-sources/1", [
    canonicalJson(
      Arr.map(sorted, (s) => ({
        path: s.path,
        contentDigest: s.content === null ? null : sha256Digest(s.content),
      }))
    ),
  ]);
};

export const specCodeTwinSourcePaths = (
  input: SpecCodeTwinInput
): ReadonlyArray<string> => {
  const paths = new Set<string>();
  const addSpec = (spec: SpecCodeTwinSpec) => {
    paths.add(spec.specPath);
    for (const sym of spec.symbols) paths.add(sym.path);
    paths.add(spec.twinTestRef.path);
  };
  for (const spec of input.specs) addSpec(spec);
  for (const ctrl of input.plantedControls) addSpec(ctrl.mutatedSpec);
  return sortStrings(Arr.fromIterable(paths));
};

const EMPTY_CHECKED: SpecCodeTwinChecked = {
  specs: [],
  symbols: [],
  twinTests: [],
  traces: [],
  plantedControls: [],
};

const findingSortKey = (f: SpecCodeTwinFinding): string =>
  canonicalJson([
    f.severity,
    f.category,
    f.code,
    f.specPath,
    f.target,
    f.detail ?? "",
    f.message,
  ]);

const buildVerdict = (body: {
  readonly seamId: string;
  readonly inputDigest: H | null;
  readonly sourcesDigest: H | null;
  readonly checked: SpecCodeTwinChecked;
  readonly couldNotCheck: ReadonlyArray<SpecCodeTwinUnchecked>;
  readonly modelCoverage: ReadonlyArray<SpecCodeTwinModelCoverage>;
  readonly findings: ReadonlyArray<SpecCodeTwinFinding>;
}): SpecCodeTwinVerdict => {
  const seamId = isNonBlankWellFormed(body.seamId) ? body.seamId : "<input>";
  const checked: SpecCodeTwinChecked = {
    specs: sortStrings(Arr.dedupe(body.checked.specs)),
    symbols: sortStrings(Arr.dedupe(body.checked.symbols)),
    twinTests: sortStrings(Arr.dedupe(body.checked.twinTests)),
    traces: sortStrings(Arr.dedupe(body.checked.traces)),
    plantedControls: sortStrings(Arr.dedupe(body.checked.plantedControls)),
  };
  const sortedFindings = kit.sortBy(body.findings, findingSortKey);
  const capped =
    sortedFindings.length > MAX_SPEC_CODE_TWIN_DIAGNOSTICS
      ? sortedFindings.slice(0, MAX_SPEC_CODE_TWIN_DIAGNOSTICS)
      : sortedFindings;
  const sortedUnchecked = kit.sortBy(body.couldNotCheck, (u) =>
    canonicalJson([u.target, u.reason])
  );
  const sortedCoverage = kit.sortBy(body.modelCoverage, (c) =>
    canonicalJson([c.specId, c.specPath, c.modelName])
  );
  const totalChecked =
    checked.specs.length +
    checked.symbols.length +
    checked.twinTests.length +
    checked.traces.length +
    checked.plantedControls.length;
  let unusedActions = 0;
  let unusedRules = 0;
  for (const cov of sortedCoverage) {
    unusedActions += cov.unusedActions.length;
    unusedRules += cov.unusedRules.length;
  }
  const refusals = Arr.filter(capped, (f) => f.severity === "refusal").length;
  const counts: SpecCodeTwinCounts = {
    specs: checked.specs.length,
    symbols: checked.symbols.length,
    twinTests: checked.twinTests.length,
    traces: checked.traces.length,
    plantedControls: checked.plantedControls.length,
    totalChecked,
    findings: capped.length,
    refusals,
    unusedActions,
    unusedRules,
    couldNotCheck: sortedUnchecked.length,
  };
  const accepted = capped.length === 0 && totalChecked > 0;
  const sealed = {
    schemaVersion: SPEC_CODE_TWIN_SCHEMA_VERSION,
    seamId,
    accepted,
    scopeNote: SPEC_CODE_TWIN_SCOPE_NOTE,
    inputDigest: body.inputDigest,
    sourcesDigest: body.sourcesDigest,
    checked,
    counts,
    couldNotCheck: sortedUnchecked,
    modelCoverage: sortedCoverage,
    findings: capped,
  };
  return {
    ...sealed,
    verdictDigest: digestOf("spec-code-twin-verdict/1", [
      canonicalJson({
        ...sealed,
        checked: { ...sealed.checked },
        counts: { ...sealed.counts },
        couldNotCheck: Arr.map(sortedUnchecked, (u) => ({ ...u })),
        modelCoverage: Arr.map(sortedCoverage, (c) => ({ ...c })),
        findings: Arr.map(capped, (f) => ({ ...f })),
      }),
    ]),
  };
};

export const refuseSpecCodeTwin = (message: string): SpecCodeTwinVerdict =>
  buildVerdict({
    seamId: "<input>",
    inputDigest: null,
    sourcesDigest: null,
    checked: EMPTY_CHECKED,
    couldNotCheck: [],
    modelCoverage: [],
    findings: [
      {
        code: "invalid-input",
        category: "input",
        severity: "refusal",
        specPath: "<input>",
        target: "<input>",
        message: isNonBlankWellFormed(message)
          ? message
          : "Spec-code-twin input was refused",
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

const jsParserOptions = (
  filePath: string,
  language: "typescript" | "javascript"
): ParserOptions => {
  const lower = Str.toLowerCase(filePath);
  const isJsx = Str.endsWith(".jsx")(lower) || Str.endsWith(".tsx")(lower);
  const isCjs = Str.endsWith(".cjs")(lower) || Str.endsWith(".cts")(lower);
  const plugins: Array<ParserPlugin> = ["decorators-legacy"];
  if (isJsx) plugins.push("jsx");
  if (language === "typescript") plugins.push("typescript");
  return {
    sourceType: isCjs ? "commonjs" : "module",
    errorRecovery: false,
    attachComment: false,
    plugins,
  };
};

interface ExtractedSymbol {
  readonly names: ReadonlyArray<string>;
  readonly content: string;
  readonly digest: H;
}

const keyNameOf = (node: unknown): string | null => {
  if (!isRec(node)) return null;
  if (node["type"] === "Identifier") return strProp(node, "name");
  if (node["type"] === "StringLiteral") return strProp(node, "value");
  if (node["type"] === "PrivateName") return keyNameOf(node["id"]);
  return null;
};

const nodeSpanText = (source: string, node: unknown): string | null => {
  if (!isRec(node)) return null;
  const start = node["start"];
  const end = node["end"];
  if (typeof start !== "number" || typeof end !== "number" || end < start)
    return null;
  return normalizeText(Str.slice(start, end)(source));
};

const canonicalSymbolDigest = (
  source: string,
  start: number,
  end: number,
  idStart: number | undefined,
  idEnd: number | undefined
): H => {
  if (
    idStart !== undefined &&
    idEnd !== undefined &&
    idStart >= start &&
    idEnd <= end &&
    idEnd >= idStart
  ) {
    const masked =
      Str.slice(start, idStart)(source) +
      "<self>" +
      Str.slice(idEnd, end)(source);
    return sha256Digest(normalizeText(masked));
  }
  return sha256Digest(normalizeText(Str.slice(start, end)(source)));
};

const nodeRange = (
  node: unknown
): { readonly start: number; readonly end: number } | null => {
  if (!isRec(node)) return null;
  const start = node["start"];
  const end = node["end"];
  return typeof start === "number" && typeof end === "number" && end >= start
    ? { start, end }
    : null;
};

const parseJsSymbols = (
  filePath: string,
  source: string,
  language: "typescript" | "javascript"
): Result.Result<ReadonlyArray<ExtractedSymbol>, string> => {
  let ast: unknown;
  try {
    ast = parse(source, jsParserOptions(filePath, language));
  } catch (err) {
    return Result.fail(
      `Failed to parse ${filePath}: ${err instanceof Error ? err.message : String(err)}`
    );
  }
  const program = isRec(ast) ? ast["program"] : undefined;
  const body = isRec(program) ? program["body"] : undefined;
  if (!Arr.isArray(body)) return Result.fail(`Invalid AST for ${filePath}`);
  const out: Array<ExtractedSymbol> = [];
  const push = (
    names: ReadonlyArray<string>,
    node: unknown,
    idNode?: unknown
  ) => {
    const text = nodeSpanText(source, node);
    const range = nodeRange(node);
    if (text === null || text === "" || range === null) return;
    const idRange = idNode === undefined ? null : nodeRange(idNode);
    out.push({
      names,
      content: text,
      digest: canonicalSymbolDigest(
        source,
        range.start,
        range.end,
        idRange?.start,
        idRange?.end
      ),
    });
  };
  const visitDecl = (node: unknown) => {
    if (!isRec(node)) return;
    const type = node["type"];
    if (
      type === "ExportNamedDeclaration" ||
      type === "ExportDefaultDeclaration"
    ) {
      visitDecl(node["declaration"]);
      return;
    }
    if (type === "FunctionDeclaration") {
      const name = keyNameOf(node["id"]);
      if (name !== null) push([name], node, node["id"]);
      return;
    }
    if (type === "ClassDeclaration") {
      const className = keyNameOf(node["id"]);
      if (className !== null) push([className], node, node["id"]);
      const classBody = isRec(node["body"]) ? node["body"]["body"] : undefined;
      if (className !== null && Arr.isArray(classBody)) {
        for (const member of classBody) {
          if (!isRec(member)) continue;
          const mType = member["type"];
          if (
            mType === "ClassMethod" ||
            mType === "ClassPrivateMethod" ||
            mType === "ClassProperty" ||
            mType === "PropertyDefinition"
          ) {
            const mName = keyNameOf(member["key"]);
            if (mName !== null)
              push(
                [`${className}.${mName}`, `${className}::${mName}`],
                member,
                member["key"]
              );
          }
        }
      }
      return;
    }
    if (type === "VariableDeclaration") {
      const decls = node["declarations"];
      if (!Arr.isArray(decls)) return;
      for (const decl of decls) {
        if (!isRec(decl)) continue;
        const vName = keyNameOf(decl["id"]);
        if (vName === null) continue;
        push([vName], decl, decl["id"]);
        const init = decl["init"];
        if (isRec(init) && init["type"] === "ObjectExpression") {
          const props = init["properties"];
          if (Arr.isArray(props)) {
            for (const prop of props) {
              if (!isRec(prop)) continue;
              if (
                prop["type"] === "ObjectMethod" ||
                prop["type"] === "ObjectProperty"
              ) {
                const pName = keyNameOf(prop["key"]);
                if (pName !== null)
                  push(
                    [`${vName}.${pName}`, `${vName}::${pName}`],
                    prop,
                    prop["key"]
                  );
              }
            }
          }
        }
      }
      return;
    }
    if (
      type === "TSEnumDeclaration" ||
      type === "TSInterfaceDeclaration" ||
      type === "TSTypeAliasDeclaration"
    ) {
      const name = keyNameOf(node["id"]);
      if (name !== null) push([name], node, node["id"]);
    }
  };
  for (const stmt of body) visitDecl(stmt);
  return Result.succeed(out);
};

interface LexToken {
  readonly kind: "ident" | "punct" | "string" | "char";
  readonly text: string;
  readonly start: number;
  readonly end: number;
}

const isIdentStart = (ch: string): boolean => /^[A-Za-z_]$/u.test(ch);
const isIdentPart = (ch: string): boolean => /^[A-Za-z0-9_]$/u.test(ch);

const tokenizeRust = (
  source: string
): Result.Result<ReadonlyArray<LexToken>, string> => {
  const tokens: Array<LexToken> = [];
  let i = 0;
  const n = source.length;
  while (i < n) {
    const ch = source[i] ?? "";
    if (/\s/u.test(ch)) {
      i += 1;
      continue;
    }
    const two = Str.slice(i, i + 2)(source);
    if (two === "//") {
      i += 2;
      while (i < n && source[i] !== "\n") i += 1;
      continue;
    }
    if (two === "/*") {
      let depth = 1;
      i += 2;
      while (i < n && depth > 0) {
        const pair = Str.slice(i, i + 2)(source);
        if (pair === "/*") {
          depth += 1;
          i += 2;
        } else if (pair === "*/") {
          depth -= 1;
          i += 2;
        } else {
          i += 1;
        }
      }
      if (depth !== 0) return Result.fail("Unterminated Rust block comment");
      continue;
    }
    if (ch === "r" && (source[i + 1] === '"' || source[i + 1] === "#")) {
      const start = i;
      let j = i + 1;
      let hashes = 0;
      while (j < n && source[j] === "#") {
        hashes += 1;
        j += 1;
      }
      if (source[j] === '"') {
        j += 1;
        const close = '"' + Str.repeat(hashes)("#");
        const found = Str.indexOf(close)(Str.slice(j)(source));
        if (Option.isNone(found))
          return Result.fail("Unterminated Rust raw string literal");
        const end = j + found.value + close.length;
        tokens.push({
          kind: "string",
          text: Str.slice(start, end)(source),
          start,
          end,
        });
        i = end;
        continue;
      }
    }
    if (ch === '"') {
      const start = i;
      i += 1;
      let closed = false;
      while (i < n) {
        const cur = source[i] ?? "";
        if (cur === "\\") {
          i += 2;
          continue;
        }
        if (cur === '"') {
          i += 1;
          closed = true;
          break;
        }
        i += 1;
      }
      if (!closed) return Result.fail("Unterminated Rust string literal");
      tokens.push({
        kind: "string",
        text: Str.slice(start, i)(source),
        start,
        end: i,
      });
      continue;
    }
    if (ch === "'") {
      const start = i;
      if (source[i + 1] === "\\") {
        let j = i + 2;
        while (j < n && source[j] !== "'" && source[j] !== "\n") j += 1;
        if (source[j] !== "'")
          return Result.fail("Unterminated Rust char literal");
        i = j + 1;
        tokens.push({
          kind: "char",
          text: Str.slice(start, i)(source),
          start,
          end: i,
        });
        continue;
      }
      if (i + 2 < n && source[i + 2] === "'") {
        i += 3;
        tokens.push({
          kind: "char",
          text: Str.slice(start, i)(source),
          start,
          end: i,
        });
        continue;
      }
      tokens.push({ kind: "punct", text: ch, start, end: start + 1 });
      i += 1;
      continue;
    }
    if (isIdentStart(ch)) {
      const start = i;
      i += 1;
      while (i < n && isIdentPart(source[i] ?? "")) i += 1;
      tokens.push({
        kind: "ident",
        text: Str.slice(start, i)(source),
        start,
        end: i,
      });
      continue;
    }
    tokens.push({ kind: "punct", text: ch, start: i, end: i + 1 });
    i += 1;
  }
  return Result.succeed(tokens);
};

const matchDelimiter = (
  tokens: ReadonlyArray<LexToken>,
  startIdx: number,
  open: string,
  close: string
): number => {
  let depth = 0;
  for (let i = startIdx; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t === undefined) break;
    if (t.kind === "punct") {
      if (t.text === open) depth += 1;
      else if (t.text === close) {
        depth -= 1;
        if (depth === 0) return i;
      }
    }
  }
  return -1;
};

const RUST_ITEM_KEYWORDS: ReadonlySet<string> = new Set([
  "fn",
  "struct",
  "enum",
  "const",
  "static",
  "type",
  "trait",
]);

const RUST_MODIFIERS: ReadonlySet<string> = new Set([
  "pub",
  "async",
  "unsafe",
  "extern",
  "default",
]);

const parseRustSymbols = (
  filePath: string,
  source: string
): Result.Result<ReadonlyArray<ExtractedSymbol>, string> => {
  const tokRes = tokenizeRust(source);
  if (Result.isFailure(tokRes))
    return Result.fail(`Failed to parse ${filePath}: ${tokRes.failure}`);
  const tokens = tokRes.success;
  let braceBalance = 0;
  for (const t of tokens) {
    if (t.kind === "punct" && t.text === "{") braceBalance += 1;
    else if (t.kind === "punct" && t.text === "}") {
      braceBalance -= 1;
      if (braceBalance < 0)
        return Result.fail(`Failed to parse ${filePath}: unmatched '}'`);
    }
  }
  if (braceBalance !== 0)
    return Result.fail(`Failed to parse ${filePath}: unmatched '{'`);

  const out: Array<ExtractedSymbol> = [];
  const implOwnerByDepth = new Map<number, string>();
  const implDepthStack: Array<number> = [];
  let depth = 0;

  const findItemStart = (kwIdx: number): number => {
    let start = kwIdx;
    let j = kwIdx - 1;
    while (j >= 0) {
      const prev = tokens[j];
      if (prev === undefined) break;
      if (prev.kind === "ident" && RUST_MODIFIERS.has(prev.text)) {
        start = j;
        j -= 1;
        continue;
      }
      if (prev.kind === "string" && tokens[j - 1]?.text === "extern") {
        start = j - 1;
        j -= 2;
        continue;
      }
      if (prev.kind === "punct" && prev.text === ")") {
        let pd = 1;
        let k = j - 1;
        while (k >= 0 && pd > 0) {
          if (tokens[k]?.kind === "punct" && tokens[k]?.text === ")") pd += 1;
          else if (tokens[k]?.kind === "punct" && tokens[k]?.text === "(")
            pd -= 1;
          k -= 1;
        }
        if (tokens[k]?.kind === "ident" && tokens[k]?.text === "pub") {
          start = k;
          j = k - 1;
          continue;
        }
      }
      break;
    }
    return start;
  };

  for (let i = 0; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t === undefined) break;
    if (
      t.kind === "ident" &&
      t.text === "macro_rules" &&
      tokens[i + 1]?.kind === "punct" &&
      tokens[i + 1]?.text === "!"
    ) {
      let j = i + 2;
      if (tokens[j]?.kind === "ident") j += 1;
      const openTok = tokens[j];
      if (openTok?.kind === "punct") {
        let closeCh: string | undefined;
        if (openTok.text === "{") closeCh = "}";
        else if (openTok.text === "(") closeCh = ")";
        else if (openTok.text === "[") closeCh = "]";
        if (closeCh !== undefined) {
          const endIdx = matchDelimiter(tokens, j, openTok.text, closeCh);
          if (endIdx >= j) {
            i = endIdx;
            continue;
          }
        }
      }
    }
    if (t.kind === "punct" && t.text === "{") {
      depth += 1;
      continue;
    }
    if (t.kind === "punct" && t.text === "}") {
      if (implDepthStack[implDepthStack.length - 1] === depth) {
        implDepthStack.pop();
        implOwnerByDepth.delete(depth);
      }
      depth = Math.max(0, depth - 1);
      continue;
    }
    if (t.kind === "ident" && t.text === "impl" && depth === 0) {
      let j = i + 1;
      let owner: string | undefined;
      while (j < tokens.length) {
        const cur = tokens[j];
        if (cur === undefined) break;
        if (cur.kind === "punct" && cur.text === "<") {
          let ad = 1;
          j += 1;
          while (j < tokens.length && ad > 0) {
            if (tokens[j]?.kind === "punct" && tokens[j]?.text === "<") ad += 1;
            else if (tokens[j]?.kind === "punct" && tokens[j]?.text === ">")
              ad -= 1;
            j += 1;
          }
          continue;
        }
        if (cur.kind === "ident" && cur.text === "for") {
          owner = undefined;
          j += 1;
          if (tokens[j]?.kind === "ident") owner = tokens[j]?.text;
          j += 1;
          continue;
        }
        if (cur.kind === "ident" && cur.text === "where") {
          while (
            j < tokens.length &&
            !(tokens[j]?.kind === "punct" && tokens[j]?.text === "{")
          )
            j += 1;
          continue;
        }
        if (cur.kind === "punct" && cur.text === "{") {
          if (owner !== undefined) {
            implOwnerByDepth.set(depth + 1, owner);
            implDepthStack.push(depth + 1);
          }
          break;
        }
        if (cur.kind === "ident" && owner === undefined) owner = cur.text;
        j += 1;
      }
      continue;
    }
    if (t.kind === "ident" && RUST_ITEM_KEYWORDS.has(t.text)) {
      if (t.text === "const" && tokens[i + 1]?.text === "fn") continue;
      if (t.text === "const" && tokens[i + 1]?.text === "unsafe") continue;
      const nameTok = tokens[i + 1];
      if (nameTok?.kind !== "ident") continue;
      const itemStartIdx = findItemStart(i);
      const startTok = tokens[itemStartIdx];
      if (startTok === undefined) continue;
      let j = i + 2;
      let pDepth = 0;
      let bDepth = 0;
      let aDepth = 0;
      let endIdx = -1;
      while (j < tokens.length) {
        const cur = tokens[j];
        if (cur === undefined) break;
        if (cur.kind === "punct") {
          if (cur.text === "(") pDepth += 1;
          else if (cur.text === ")") pDepth = Math.max(0, pDepth - 1);
          else if (cur.text === "[") bDepth += 1;
          else if (cur.text === "]") bDepth = Math.max(0, bDepth - 1);
          else if (cur.text === "<" && pDepth === 0 && bDepth === 0)
            aDepth += 1;
          else if (
            cur.text === ">" &&
            pDepth === 0 &&
            bDepth === 0 &&
            aDepth > 0
          )
            aDepth -= 1;
          else if (
            pDepth === 0 &&
            bDepth === 0 &&
            aDepth === 0 &&
            cur.text === ";"
          ) {
            endIdx = j;
            break;
          } else if (
            pDepth === 0 &&
            bDepth === 0 &&
            aDepth === 0 &&
            cur.text === "{"
          ) {
            endIdx = matchDelimiter(tokens, j, "{", "}");
            break;
          }
        }
        j += 1;
      }
      if (endIdx < 0) continue;
      const endTok = tokens[endIdx];
      if (endTok === undefined) continue;
      const text = normalizeText(Str.slice(startTok.start, endTok.end)(source));
      const digest = canonicalSymbolDigest(
        source,
        startTok.start,
        endTok.end,
        nameTok.start,
        nameTok.end
      );
      const ownerDepth = implDepthStack[implDepthStack.length - 1];
      const owner =
        ownerDepth !== undefined ? implOwnerByDepth.get(ownerDepth) : undefined;
      if (owner !== undefined && depth === ownerDepth) {
        out.push({
          names: [`${owner}::${nameTok.text}`, `${owner}.${nameTok.text}`],
          content: text,
          digest,
        });
      } else if (depth === 0) {
        out.push({
          names: [nameTok.text],
          content: text,
          digest,
        });
      }
    }
  }
  return Result.succeed(out);
};

const LEAN_DECL_KEYWORDS: ReadonlySet<string> = new Set([
  "def",
  "abbrev",
  "theorem",
  "lemma",
  "structure",
  "inductive",
  "class",
  "instance",
  "axiom",
  "constant",
  "opaque",
]);

const LEAN_BOUNDARY_KEYWORDS: ReadonlySet<string> = new Set([
  ...LEAN_DECL_KEYWORDS,
  "namespace",
  "section",
  "end",
  "open",
  "variable",
  "variables",
  "universe",
  "import",
  "private",
  "protected",
  "noncomputable",
  "partial",
  "unsafe",
]);

interface LeanToken {
  readonly kind: "ident" | "symbol" | "string";
  readonly text: string;
  readonly start: number;
  readonly end: number;
  readonly col: number;
}

const tokenizeLean = (
  source: string
): Result.Result<ReadonlyArray<LeanToken>, string> => {
  const tokens: Array<LeanToken> = [];
  let i = 0;
  let col = 0;
  const n = source.length;
  while (i < n) {
    const ch = source[i] ?? "";
    if (ch === "\n") {
      i += 1;
      col = 0;
      continue;
    }
    if (/\s/u.test(ch)) {
      i += 1;
      col += 1;
      continue;
    }
    const two = Str.slice(i, i + 2)(source);
    if (two === "--") {
      while (i < n && source[i] !== "\n") {
        i += 1;
        col += 1;
      }
      continue;
    }
    if (two === "/-") {
      let depth = 1;
      i += 2;
      col += 2;
      while (i < n && depth > 0) {
        const pair = Str.slice(i, i + 2)(source);
        if (pair === "/-") {
          depth += 1;
          i += 2;
          col += 2;
        } else if (pair === "-/") {
          depth -= 1;
          i += 2;
          col += 2;
        } else {
          if (source[i] === "\n") col = 0;
          else col += 1;
          i += 1;
        }
      }
      if (depth !== 0) return Result.fail("Unterminated Lean block comment");
      continue;
    }
    if (ch === '"') {
      const start = i;
      const startCol = col;
      i += 1;
      col += 1;
      let closed = false;
      while (i < n) {
        const cur = source[i] ?? "";
        if (cur === "\\") {
          i += 2;
          col += 2;
          continue;
        }
        if (cur === '"') {
          i += 1;
          col += 1;
          closed = true;
          break;
        }
        if (cur === "\n") col = 0;
        else col += 1;
        i += 1;
      }
      if (!closed) return Result.fail("Unterminated Lean string literal");
      tokens.push({
        kind: "string",
        text: Str.slice(start, i)(source),
        start,
        end: i,
        col: startCol,
      });
      continue;
    }
    if (/^[A-Za-z_]/u.test(ch)) {
      const start = i;
      const startCol = col;
      i += 1;
      col += 1;
      while (i < n && /^[A-Za-z0-9_.'!?]/u.test(source[i] ?? "")) {
        i += 1;
        col += 1;
      }
      tokens.push({
        kind: "ident",
        text: Str.slice(start, i)(source),
        start,
        end: i,
        col: startCol,
      });
      continue;
    }
    tokens.push({ kind: "symbol", text: ch, start: i, end: i + 1, col });
    i += 1;
    col += 1;
  }
  return Result.succeed(tokens);
};

const parseLeanSymbols = (
  filePath: string,
  source: string
): Result.Result<ReadonlyArray<ExtractedSymbol>, string> => {
  const tokRes = tokenizeLean(source);
  if (Result.isFailure(tokRes))
    return Result.fail(`Failed to parse ${filePath}: ${tokRes.failure}`);
  const tokens = tokRes.success;
  const scopeStack: Array<{
    readonly kind: "namespace" | "section";
    readonly name: string | null;
  }> = [];
  const decls: Array<{
    readonly names: ReadonlyArray<string>;
    readonly start: number;
    readonly boundaryIdx: number;
    readonly idStart: number;
    readonly idEnd: number;
  }> = [];
  for (let i = 0; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t === undefined || t.kind !== "ident") continue;
    if (t.col === 0 && t.text === "namespace") {
      const next = tokens[i + 1];
      if (next?.kind === "ident") {
        for (const part of Str.split(".")(next.text)) {
          scopeStack.push({ kind: "namespace", name: part });
        }
      }
      continue;
    }
    if (t.col === 0 && t.text === "section") {
      const next = tokens[i + 1];
      scopeStack.push({
        kind: "section",
        name:
          next?.kind === "ident" && !LEAN_BOUNDARY_KEYWORDS.has(next.text)
            ? next.text
            : null,
      });
      continue;
    }
    if (t.col === 0 && t.text === "end") {
      if (scopeStack.length > 0) scopeStack.pop();
      continue;
    }
    if (LEAN_DECL_KEYWORDS.has(t.text)) {
      const nameTok = tokens[i + 1];
      if (nameTok?.kind !== "ident") continue;
      let startIdx = i;
      if (t.col > 0) {
        let j = i - 1;
        while (j >= 0) {
          const prev = tokens[j];
          if (prev?.kind === "ident" && LEAN_BOUNDARY_KEYWORDS.has(prev.text)) {
            startIdx = j;
            if (prev.col === 0) break;
            j -= 1;
          } else break;
        }
      }
      const startTok = tokens[startIdx];
      if (startTok === undefined) continue;
      const nsParts: Array<string> = [];
      for (const frame of scopeStack) {
        if (frame.kind === "namespace" && frame.name !== null)
          nsParts.push(frame.name);
      }
      const fullName =
        nsParts.length > 0
          ? `${Arr.join(nsParts, ".")}.${nameTok.text}`
          : nameTok.text;
      const names =
        fullName === nameTok.text ? [nameTok.text] : [fullName, nameTok.text];
      decls.push({
        names,
        start: startTok.start,
        boundaryIdx: startIdx,
        idStart: nameTok.start,
        idEnd: nameTok.end,
      });
    }
  }
  const out: Array<ExtractedSymbol> = [];
  for (let d = 0; d < decls.length; d += 1) {
    const cur = decls[d];
    if (cur === undefined) continue;
    let endOffset = source.length;
    for (let k = cur.boundaryIdx + 1; k < tokens.length; k += 1) {
      const tok = tokens[k];
      if (tok === undefined) break;
      if (
        tok.kind === "ident" &&
        tok.col === 0 &&
        LEAN_BOUNDARY_KEYWORDS.has(tok.text) &&
        tok.start > cur.start
      ) {
        endOffset = tok.start;
        break;
      }
    }
    const text = normalizeText(Str.slice(cur.start, endOffset)(source));
    if (text !== "")
      out.push({
        names: cur.names,
        content: text,
        digest: canonicalSymbolDigest(
          source,
          cur.start,
          endOffset,
          cur.idStart,
          cur.idEnd
        ),
      });
  }
  return Result.succeed(out);
};

const extractSymbolsFromSource = (
  filePath: string,
  source: string,
  language: SpecCodeTwinLanguage
): Result.Result<ReadonlyArray<ExtractedSymbol>, string> => {
  switch (language) {
    case "typescript":
      return parseJsSymbols(filePath, source, "typescript");
    case "javascript":
      return parseJsSymbols(filePath, source, "javascript");
    case "rust":
      return parseRustSymbols(filePath, source);
    case "lean":
      return parseLeanSymbols(filePath, source);
  }
};

const inferLanguageFromPath = (
  filePath: string
): SpecCodeTwinLanguage | undefined => {
  const lower = Str.toLowerCase(filePath);
  if (/\.[cm]?tsx?$/u.test(lower)) return "typescript";
  if (/\.[cm]?jsx?$/u.test(lower)) return "javascript";
  if (Str.endsWith(".rs")(lower)) return "rust";
  if (Str.endsWith(".lean")(lower)) return "lean";
  return undefined;
};

interface TestCallSite {
  readonly title: string;
  readonly skipped: boolean;
  readonly focused: boolean;
}

interface TestFileAstScan {
  readonly tests: ReadonlyArray<TestCallSite>;
  readonly anyFocused: boolean;
}

const TEST_ROOT_NAMES = new Set(["it", "test", "xit", "xtest", "fit", "ftest"]);
const DESCRIBE_ROOT_NAMES = new Set([
  "describe",
  "suite",
  "xdescribe",
  "fdescribe",
]);

const extractTestChain = (
  callee: unknown
): {
  readonly root: string;
  readonly props: ReadonlyArray<string>;
} | null => {
  if (!isRec(callee)) return null;
  if (callee["type"] === "CallExpression")
    return extractTestChain(callee["callee"]);
  if (callee["type"] === "Identifier") {
    const name = strProp(callee, "name");
    return name === null ? null : { root: name, props: [] };
  }
  if (callee["type"] === "MemberExpression") {
    const base = extractTestChain(callee["object"]);
    if (base === null) return null;
    const prop =
      callee["computed"] === true ? null : keyNameOf(callee["property"]);
    return prop === null
      ? base
      : { root: base.root, props: [...base.props, prop] };
  }
  return null;
};

const scanTestFileAst = (
  filePath: string,
  source: string
): Result.Result<TestFileAstScan, string> => {
  const lang = inferLanguageFromPath(filePath) ?? "typescript";
  if (lang !== "typescript" && lang !== "javascript")
    return Result.fail(`Unsupported test file language for ${filePath}`);
  let ast: unknown;
  try {
    ast = parse(source, jsParserOptions(filePath, lang));
  } catch (err) {
    return Result.fail(
      `Failed to parse test file ${filePath}: ${err instanceof Error ? err.message : String(err)}`
    );
  }
  const tests: Array<TestCallSite> = [];
  let anyFocused = false;
  const walk = (
    node: unknown,
    suiteSkipped: boolean,
    suiteFocused: boolean
  ) => {
    if (Arr.isArray(node)) {
      for (const child of node) walk(child, suiteSkipped, suiteFocused);
      return;
    }
    if (!isRec(node)) return;
    if (node["type"] === "CallExpression") {
      const chain = extractTestChain(node["callee"]);
      const args = node["arguments"];
      if (chain !== null && Arr.isArray(args) && args.length >= 1) {
        const isSkipProp = Arr.some(
          chain.props,
          (p) => p === "skip" || p === "todo" || p === "skipIf" || p === "runIf"
        );
        const isOnlyProp = Arr.some(chain.props, (p) => p === "only");
        const isRootSkip =
          chain.root === "xit" ||
          chain.root === "xtest" ||
          chain.root === "xdescribe";
        const isRootOnly =
          chain.root === "fit" ||
          chain.root === "ftest" ||
          chain.root === "fdescribe";
        const localSkipped = isSkipProp || isRootSkip;
        const localFocused = isOnlyProp || isRootOnly;
        const firstArg = args[0];
        const title =
          isRec(firstArg) && firstArg["type"] === "StringLiteral"
            ? strProp(firstArg, "value")
            : null;
        if (DESCRIBE_ROOT_NAMES.has(chain.root)) {
          if (localFocused) anyFocused = true;
          const bodyArg = args.length >= 2 ? args[1] : undefined;
          walk(
            bodyArg,
            suiteSkipped || localSkipped,
            suiteFocused || localFocused
          );
          return;
        }
        if (TEST_ROOT_NAMES.has(chain.root)) {
          if (localFocused) anyFocused = true;
          if (title !== null) {
            tests.push({
              title,
              skipped: suiteSkipped || localSkipped,
              focused: suiteFocused || localFocused,
            });
          }
          return;
        }
      }
    }
    for (const [k, v] of Rec.toEntries(node)) {
      if (k === "loc" || k === "start" || k === "end" || k === "extra")
        continue;
      walk(v, suiteSkipped, suiteFocused);
    }
  };
  walk(ast, false, false);
  return Result.succeed({ tests, anyFocused });
};

interface SpockModelDecls {
  readonly actions: ReadonlyArray<string>;
  readonly invariants: ReadonlyArray<string>;
  readonly stepProperties: ReadonlyArray<string>;
  readonly properties: ReadonlyArray<string>;
  readonly hasGuarantees: boolean;
  readonly contractRules: ReadonlyArray<string>;
}

const stripSpockComments = (source: string): string =>
  Str.replaceAll(
    /"(?:\\.|[^"\\])*"|\/\/[^\n]*|\/\*[\s\S]*?\*\//gu,
    " "
  )(source);

const extractListItems = (
  body: string,
  field: string
): ReadonlyArray<string> => {
  const re = new RegExp(`\\b${field}\\s*=\\s*\\[([^\\]]*)\\]`, "u");
  const m = re.exec(body);
  if (m === null || m[1] === undefined) return [];
  const items: Array<string> = [];
  for (const part of Str.split(",")(m[1])) {
    const trimmed = Str.trim(part);
    if (trimmed !== "") items.push(trimmed);
  }
  return items;
};

const readSpockModelDecls = (
  source: string,
  modelName: string
): SpockModelDecls | undefined => {
  const clean = stripSpockComments(source);
  const models = new Map<string, string>();
  for (const [, name, body] of Str.matchAll(/\bmodel\s+(\w+)\s*\{([^{}]*)\}/gu)(
    clean
  )) {
    if (name !== undefined && body !== undefined) models.set(name, body);
  }
  const ownBody = models.get(modelName);
  if (ownBody === undefined) return undefined;
  const parentMatch = /^\s*\.\.\s*(\w+)\s*;/u.exec(ownBody);
  const parentBody =
    parentMatch?.[1] !== undefined ? models.get(parentMatch[1]) : undefined;
  const merged =
    parentBody === undefined ? ownBody : `${parentBody}\n${ownBody}`;
  const invariants = extractListItems(merged, "invariants");
  const stepProperties = extractListItems(merged, "step_properties");
  const properties = extractListItems(merged, "properties");
  let hasGuarantees = false;
  for (const prop of properties) {
    const fnName = Str.trim(prop);
    if (fnName === "") continue;
    const escaped = Str.replace(/[.*+?^${}()|[\]\\]/gu, "\\$&")(fnName);
    if (
      new RegExp(
        `\\bfn\\s+${escaped}\\s*\\([^)]*\\)\\s*->\\s*Temporal[\\s\\S]*?guarantees\\s*\\(`,
        "u"
      ).test(clean)
    ) {
      hasGuarantees = true;
    }
  }
  const actions: Array<string> = [];
  const contractRules: Array<string> = [];
  for (const m of Str.matchAll(
    /\baction\s+(\w+)\s*\([^)]*\)(?:\s*->\s*[^{\n]+)?([\s\S]*?)\{/gu
  )(clean)) {
    const actName = m[1];
    const header = m[2] ?? "";
    if (actName === undefined || actName === "init" || actName === "next")
      continue;
    const qualified = `State::${actName}`;
    actions.push(qualified);
    if (/\brequires\b/u.test(header))
      contractRules.push(`${qualified}::requires`);
    if (/\bensures\b/u.test(header))
      contractRules.push(`${qualified}::ensures`);
  }
  return {
    actions: sortStrings(Arr.dedupe(actions)),
    invariants: sortStrings(Arr.dedupe(invariants)),
    stepProperties: sortStrings(Arr.dedupe(stepProperties)),
    properties: sortStrings(Arr.dedupe(properties)),
    hasGuarantees: hasGuarantees && properties.length > 0,
    contractRules: sortStrings(Arr.dedupe(contractRules)),
  };
};

export const formatSpockTraceNdjson = ({
  steps,
  complete,
}: {
  readonly steps: ReadonlyArray<SpecCodeTwinTraceStep>;
  readonly complete: boolean;
}): Result.Result<string, string> => {
  if (steps.length === 0) return Result.fail("trace has zero steps");
  const lines: Array<string> = [];
  for (let i = 0; i < steps.length; i += 1) {
    const step = steps[i];
    if (step === undefined || !isNonBlankWellFormed(step.action))
      return Result.fail(`trace step ${String(i)} has invalid action`);
    if (!isPlainRecord(step.state))
      return Result.fail(
        `trace step ${String(i)} state must be a plain object`
      );
    const badKey = findForbiddenKey(step, new WeakSet(), 0);
    if (badKey !== undefined)
      return Result.fail(`trace step ${String(i)} has forbidden key ${badKey}`);
    const entry = {
      action: step.action,
      ...(step.args === undefined ? {} : { args: toJsonSafe(step.args) }),
      state: toJsonSafe(step.state),
    };
    lines.push(canonicalJson(entry));
  }
  if (complete) lines.push(canonicalJson({ end: true }));
  return Result.succeed(`${Arr.join(lines, "\n")}\n`);
};

const SpockCoverageSchema = St({
  actions: A(S.String),
  leaf_actions: A(S.String),
  missing_actions: A(S.String),
  observed_fields: A(S.String),
  spec_fields: A(S.String),
  missing_fields: A(S.String),
  stutters: StrictNat,
  ended: Opt(S.Boolean),
});

const SpockTraceReportSchema = St({
  version: S.Number,
  spec: S.String,
  model: S.NullOr(S.String),
  trace: S.String,
  outcome: St({
    kind: S.String,
    message: Opt(S.String),
    name: Opt(S.String),
    line: Opt(S.NullOr(S.Number)),
    errors: Opt(A(S.String)),
    misses: Opt(A(S.Unknown)),
    location: Opt(S.Unknown),
  }),
  states: StrictNat,
  matched: StrictNat,
  most: StrictNat,
  generated: StrictNat,
  seconds: S.Number,
  behavior: A(S.Unknown),
  coverage: Opt(SpockCoverageSchema),
});

const SpockCheckReportSchema = St({
  version: S.Number,
  spec: S.String,
  model: S.NullOr(S.String),
  outcome: St({
    kind: S.String,
    name: Opt(S.String),
    message: Opt(S.String),
    location: Opt(S.Unknown),
    contract: Opt(S.Unknown),
  }),
  distinct: StrictNat,
  generated: StrictNat,
  depth: StrictNat,
  seconds: S.Number,
  unchecked: A(S.String),
  trace: A(S.Unknown),
  expected: Opt(S.NullOr(S.String)),
  expectation_matched: Opt(S.Boolean),
  passed: Opt(S.Boolean),
  used_gpu: Opt(S.Boolean),
  obligations: Opt(S.Unknown),
  back_to: Opt(S.Number),
});

const parseSpockTraceJsonl = (
  raw: string
): Result.Result<typeof SpockTraceReportSchema.Type, string> => {
  const lines = Arr.filter(
    Arr.map(Str.split("\n")(raw), (l) => Str.trim(l)),
    (l) => l !== ""
  );
  if (lines.length === 0)
    return Result.fail("spock trace JSON output is empty");
  let report: typeof SpockTraceReportSchema.Type | undefined;
  for (let i = 0; i < lines.length; i += 1) {
    const line = lines[i] ?? "";
    const parsed = parseStrictJson(line);
    if (Result.isFailure(parsed))
      return Result.fail(
        `Invalid spock trace JSON line ${String(i + 1)}: ${parsed.failure.message}`
      );
    const obj = parsed.success;
    if (i === 0) {
      const decoded = S.decodeUnknownResult(SpockTraceReportSchema)(
        obj,
        strict
      );
      if (Result.isFailure(decoded))
        return Result.fail(
          `Invalid spock trace report schema: ${decoded.failure.message}`
        );
      report = decoded.success;
    }
  }
  return report === undefined
    ? Result.fail("Missing spock trace report line")
    : Result.succeed(report);
};

const parseSpockCheckJson = (
  raw: string
): Result.Result<typeof SpockCheckReportSchema.Type, string> => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed))
    return Result.fail(`Invalid spock check JSON: ${parsed.failure.message}`);
  const decoded = S.decodeUnknownResult(SpockCheckReportSchema)(
    parsed.success,
    strict
  );
  return Result.isFailure(decoded)
    ? Result.fail(
        `Invalid spock check report schema: ${decoded.failure.message}`
      )
    : Result.succeed(decoded.success);
};

const parseTestReport = (
  raw: SpecCodeTwinRef["report"]
): Result.Result<SpecCodeTwinTestReport, string> => {
  if (typeof raw === "string") {
    const parsed = parseStrictJson(raw);
    if (Result.isFailure(parsed))
      return Result.fail(`Invalid test report JSON: ${parsed.failure.message}`);
    return Result.mapError(
      S.decodeUnknownResult(SpecCodeTwinTestReport)(parsed.success, strict),
      (e) => `Invalid test report schema: ${e.message}`
    );
  }
  return Result.mapError(
    S.decodeResult(SpecCodeTwinTestReport)(raw, strict),
    (e) => `Invalid test report schema: ${e.message}`
  );
};

interface CoreEvalContext {
  readonly spockVersion: string;
  readonly sourceMap: ReadonlyMap<string, string | null>;
  readonly parsedCache: Map<
    string,
    Result.Result<ReadonlyArray<ExtractedSymbol>, string>
  >;
  readonly gitState: SpecCodeTwinGitState | undefined;
}

const getSymbolsForFile = (
  ctx: CoreEvalContext,
  path: string,
  content: string,
  language: SpecCodeTwinLanguage
): Result.Result<ReadonlyArray<ExtractedSymbol>, string> => {
  const key = `${language}:${path}:${sha256Digest(content)}`;
  const cached = ctx.parsedCache.get(key);
  if (cached !== undefined) return cached;
  const parsed = extractSymbolsFromSource(path, content, language);
  ctx.parsedCache.set(key, parsed);
  return parsed;
};

const evaluateSingleSpec = (
  spec: SpecCodeTwinSpec,
  ctx: CoreEvalContext,
  pushFinding: (f: SpecCodeTwinFinding) => void,
  couldNotCheck: Array<SpecCodeTwinUnchecked>,
  checked: {
    specs: Array<string>;
    symbols: Array<string>;
    twinTests: Array<string>;
    traces: Array<string>;
  }
): SpecCodeTwinModelCoverage => {
  checked.specs.push(spec.id);
  const specSource = ctx.sourceMap.has(spec.specPath)
    ? ctx.sourceMap.get(spec.specPath)
    : undefined;
  let modelDecls: SpockModelDecls | undefined;
  if (specSource === undefined || specSource === null) {
    pushFinding({
      code: "unresolved-source",
      category: "sync",
      severity: "refusal",
      specPath: spec.specPath,
      target: spec.specPath,
      message: `Specification source is missing or unreadable: ${spec.specPath}`,
    });
  } else if (Str.trim(specSource) === "") {
    pushFinding({
      code: "unparseable-source",
      category: "sync",
      severity: "refusal",
      specPath: spec.specPath,
      target: spec.specPath,
      message: `Specification source is empty: ${spec.specPath}`,
    });
  } else {
    if (spec.specDigest !== undefined) {
      const actualSpecDigest = sha256Digest(specSource);
      if (actualSpecDigest !== spec.specDigest) {
        pushFinding({
          code: "symbol-changed",
          category: "sync",
          severity: "finding",
          specPath: spec.specPath,
          target: spec.specPath,
          detail: actualSpecDigest,
          message: `Specification digest drifted for ${spec.specPath}`,
        });
      }
    }
    modelDecls = readSpockModelDecls(specSource, spec.modelName);
    if (modelDecls === undefined) {
      pushFinding({
        code: "unparseable-source",
        category: "refinement",
        severity: "refusal",
        specPath: spec.specPath,
        target: spec.modelName,
        message: `Model ${spec.modelName} was not found in ${spec.specPath}`,
      });
    }
  }

  const seenSymIds = new Set<string>();
  const commitBySha = new Map<string, boolean>();
  const snapshotByKey = new Map<string, string | null>();
  if (ctx.gitState !== undefined) {
    for (const c of ctx.gitState.commits) commitBySha.set(c.sha, c.present);
    for (const sn of ctx.gitState.snapshots)
      snapshotByKey.set(`${sn.commit}:${sn.path}`, sn.content);
  }

  for (const sym of spec.symbols) {
    if (seenSymIds.has(sym.id)) {
      pushFinding({
        code: "duplicate-symbol-id",
        category: "input",
        severity: "refusal",
        specPath: spec.specPath,
        target: sym.id,
        message: `Duplicate symbol binding id ${sym.id} in spec ${spec.id}`,
      });
      continue;
    }
    seenSymIds.add(sym.id);
    checked.symbols.push(`${spec.id}:${sym.id}`);

    const rawContent = ctx.sourceMap.has(sym.path)
      ? ctx.sourceMap.get(sym.path)
      : undefined;
    if (rawContent === undefined || rawContent === null) {
      pushFinding({
        code: "unresolved-source",
        category: "sync",
        severity: "refusal",
        specPath: spec.specPath,
        target: `${sym.path}#${sym.symbol}`,
        message: `Symbol source file is missing or unreadable: ${sym.path}`,
      });
    } else {
      const symRes = getSymbolsForFile(ctx, sym.path, rawContent, sym.language);
      if (Result.isFailure(symRes)) {
        pushFinding({
          code: "unparseable-source",
          category: "sync",
          severity: "refusal",
          specPath: spec.specPath,
          target: `${sym.path}#${sym.symbol}`,
          message: symRes.failure,
        });
      } else {
        const allSyms = symRes.success;
        const matches = Arr.filter(allSyms, (entry) =>
          Arr.contains(entry.names, sym.symbol)
        );
        if (matches.length > 1) {
          pushFinding({
            code: "symbol-ambiguous",
            category: "sync",
            severity: "finding",
            specPath: spec.specPath,
            target: `${sym.path}#${sym.symbol}`,
            message: `Symbol ${sym.symbol} matched ${String(matches.length)} declarations in ${sym.path}`,
          });
        } else if (matches.length === 1) {
          const hit = matches[0];
          if (hit !== undefined && hit.digest !== sym.contentDigest) {
            pushFinding({
              code: "symbol-changed",
              category: "sync",
              severity: "finding",
              specPath: spec.specPath,
              target: `${sym.path}#${sym.symbol}`,
              detail: hit.digest,
              message: `Symbol ${sym.symbol} content in ${sym.path} changed from reviewed digest ${sym.contentDigest} to ${hit.digest}`,
            });
          }
        } else {
          const renamedHit = Arr.findFirst(
            allSyms,
            (entry) => entry.digest === sym.contentDigest
          );
          if (Option.isSome(renamedHit)) {
            pushFinding({
              code: "symbol-renamed",
              category: "sync",
              severity: "finding",
              specPath: spec.specPath,
              target: `${sym.path}#${sym.symbol}`,
              ...(renamedHit.value.names[0] === undefined
                ? {}
                : { detail: renamedHit.value.names[0] }),
              message: `Symbol ${sym.symbol} in ${sym.path} appears renamed to ${renamedHit.value.names[0] ?? "unknown"}`,
            });
          } else {
            let movedTo: string | undefined;
            for (const [otherPath, otherContent] of ctx.sourceMap.entries()) {
              if (
                otherPath === sym.path ||
                otherContent === null ||
                otherPath === spec.specPath
              )
                continue;
              const otherLang = inferLanguageFromPath(otherPath);
              if (otherLang !== sym.language) continue;
              const otherRes = getSymbolsForFile(
                ctx,
                otherPath,
                otherContent,
                otherLang
              );
              if (Result.isFailure(otherRes)) continue;
              const foundOther = Arr.findFirst(
                otherRes.success,
                (entry) =>
                  Arr.contains(entry.names, sym.symbol) ||
                  entry.digest === sym.contentDigest
              );
              if (Option.isSome(foundOther)) {
                movedTo = otherPath;
                break;
              }
            }
            if (movedTo !== undefined) {
              pushFinding({
                code: "symbol-moved",
                category: "sync",
                severity: "finding",
                specPath: spec.specPath,
                target: `${sym.path}#${sym.symbol}`,
                detail: movedTo,
                message: `Symbol ${sym.symbol} moved from ${sym.path} to ${movedTo}`,
              });
            } else {
              pushFinding({
                code: "symbol-deleted",
                category: "sync",
                severity: "finding",
                specPath: spec.specPath,
                target: `${sym.path}#${sym.symbol}`,
                message: `Symbol ${sym.symbol} was deleted or not found in ${sym.path}`,
              });
            }
          }
        }
      }
    }

    if (sym.commit !== undefined) {
      if (ctx.gitState === undefined) {
        pushFinding({
          code: "missing-commit",
          category: "sync",
          severity: "refusal",
          specPath: spec.specPath,
          target: `${sym.path}#${sym.symbol}`,
          detail: sym.commit,
          message: `Recorded commit ${sym.commit} cannot be verified because gitState is missing`,
        });
      } else if (ctx.gitState.shallow) {
        pushFinding({
          code: "shallow-clone",
          category: "sync",
          severity: "refusal",
          specPath: spec.specPath,
          target: `${sym.path}#${sym.symbol}`,
          detail: sym.commit,
          message: `Cannot verify recorded commit ${sym.commit} in a shallow clone`,
        });
      } else if (commitBySha.get(sym.commit) !== true) {
        pushFinding({
          code: "missing-commit",
          category: "sync",
          severity: "refusal",
          specPath: spec.specPath,
          target: `${sym.path}#${sym.symbol}`,
          detail: sym.commit,
          message: `Recorded commit ${sym.commit} is missing from repository history`,
        });
      } else {
        const snapKey = `${sym.commit}:${sym.path}`;
        const snapContent = snapshotByKey.has(snapKey)
          ? snapshotByKey.get(snapKey)
          : undefined;
        if (snapContent === undefined || snapContent === null) {
          pushFinding({
            code: "commit-content-mismatch",
            category: "sync",
            severity: "finding",
            specPath: spec.specPath,
            target: `${sym.path}#${sym.symbol}`,
            detail: sym.commit,
            message: `File ${sym.path} was not found at recorded commit ${sym.commit}`,
          });
        } else {
          const snapRes = getSymbolsForFile(
            ctx,
            snapKey,
            snapContent,
            sym.language
          );
          if (Result.isFailure(snapRes)) {
            pushFinding({
              code: "commit-content-mismatch",
              category: "sync",
              severity: "finding",
              specPath: spec.specPath,
              target: `${sym.path}#${sym.symbol}`,
              detail: sym.commit,
              message: `Symbol ${sym.symbol} at commit ${sym.commit} could not be parsed`,
            });
          } else {
            const snapMatches = Arr.filter(snapRes.success, (e) =>
              Arr.contains(e.names, sym.symbol)
            );
            const snapHit = snapMatches[0];
            if (
              snapMatches.length !== 1 ||
              snapHit === undefined ||
              snapHit.digest !== sym.contentDigest
            ) {
              pushFinding({
                code: "commit-content-mismatch",
                category: "sync",
                severity: "finding",
                specPath: spec.specPath,
                target: `${sym.path}#${sym.symbol}`,
                detail: sym.commit,
                message: `Recorded commit ${sym.commit} does not contain expected content digest ${sym.contentDigest} for ${sym.symbol}`,
              });
            }
          }
        }
      }
    }
  }

  const twin = spec.twinTestRef;
  checked.twinTests.push(`${spec.id}:${twin.path}::${twin.test}`);
  const testContent = ctx.sourceMap.has(twin.path)
    ? ctx.sourceMap.get(twin.path)
    : undefined;
  if (testContent === undefined || testContent === null) {
    pushFinding({
      code: "unresolved-source",
      category: "twin",
      severity: "refusal",
      specPath: spec.specPath,
      target: `${twin.path}::${twin.test}`,
      message: `Twin test source file is missing or unreadable: ${twin.path}`,
    });
  } else {
    const astRes = scanTestFileAst(twin.path, testContent);
    if (Result.isFailure(astRes)) {
      pushFinding({
        code: "unparseable-source",
        category: "twin",
        severity: "refusal",
        specPath: spec.specPath,
        target: `${twin.path}::${twin.test}`,
        message: astRes.failure,
      });
    } else {
      const scan = astRes.success;
      const astMatches = Arr.filter(scan.tests, (t) => t.title === twin.test);
      if (astMatches.length === 0) {
        pushFinding({
          code: "twin-test-missing",
          category: "twin",
          severity: "finding",
          specPath: spec.specPath,
          target: `${twin.path}::${twin.test}`,
          message: `Twin test "${twin.test}" was not found in ${twin.path}`,
        });
      } else if (astMatches.length > 1) {
        pushFinding({
          code: "twin-test-repeated",
          category: "twin",
          severity: "finding",
          specPath: spec.specPath,
          target: `${twin.path}::${twin.test}`,
          message: `Twin test "${twin.test}" is defined ${String(astMatches.length)} times in ${twin.path}`,
        });
      } else {
        const match = astMatches[0];
        if (match?.skipped === true) {
          pushFinding({
            code: "twin-test-skipped",
            category: "twin",
            severity: "finding",
            specPath: spec.specPath,
            target: `${twin.path}::${twin.test}`,
            message: `Twin test "${twin.test}" is skipped or disabled in ${twin.path}`,
          });
        }
        if (match?.focused === true || scan.anyFocused) {
          pushFinding({
            code: "twin-test-focused",
            category: "twin",
            severity: "finding",
            specPath: spec.specPath,
            target: `${twin.path}::${twin.test}`,
            message: `Twin test file ${twin.path} contains a focused (.only/fit/ftest) test`,
          });
        }
      }
    }
  }

  const receiptVerdict = evaluateTestReceiptIntegritySeam({
    schemaVersion: "test-receipt-integrity-seam/1",
    receiptId: `${spec.id}:twin-receipt`,
    ...(twin.parserPolicy === undefined
      ? {}
      : { parserPolicy: twin.parserPolicy }),
    requiredFiles: [twin.path],
    files: [twin.receiptFile],
  });
  for (const rv of receiptVerdict.violations) {
    pushFinding({
      code: "twin-test-receipt-violation",
      category: "twin",
      severity: "finding",
      specPath: spec.specPath,
      target: `${twin.path}::${twin.test}`,
      detail: rv.code,
      message: `Test receipt integrity violation (${rv.code}): ${rv.message}`,
    });
  }

  const reportRes = parseTestReport(twin.report);
  if (Result.isFailure(reportRes)) {
    pushFinding({
      code: "twin-test-stale",
      category: "twin",
      severity: "refusal",
      specPath: spec.specPath,
      target: `${twin.path}::${twin.test}`,
      message: reportRes.failure,
    });
  } else {
    const report = reportRes.success;
    if (
      report.filtered === true ||
      (report.filterPattern !== undefined &&
        Str.trim(report.filterPattern) !== "")
    ) {
      pushFinding({
        code: "twin-test-filtered",
        category: "twin",
        severity: "finding",
        specPath: spec.specPath,
        target: `${twin.path}::${twin.test}`,
        message: `Test report for ${twin.path} was produced by a filtered run`,
      });
    }

    const expectedPaths = sortStrings(
      Arr.dedupe([twin.path, ...Arr.map(spec.symbols, (s) => s.path)])
    );
    for (const p of expectedPaths) {
      const actualContent = ctx.sourceMap.get(p);
      if (actualContent === undefined || actualContent === null) continue;
      const expectedDigest = sha256Digest(actualContent);
      const recordedDigest = Rec.has(report.sourceDigests, p)
        ? report.sourceDigests[p]
        : undefined;
      if (recordedDigest === undefined) {
        pushFinding({
          code: "twin-test-stale",
          category: "twin",
          severity: "finding",
          specPath: spec.specPath,
          target: `${twin.path}::${twin.test}`,
          detail: p,
          message: `Test report is missing source digest binding for ${p}`,
        });
      } else if (recordedDigest !== expectedDigest) {
        pushFinding({
          code: "twin-test-stale",
          category: "twin",
          severity: "finding",
          specPath: spec.specPath,
          target: `${twin.path}::${twin.test}`,
          detail: p,
          message: `Test report is stale for ${p}: expected ${expectedDigest}, got ${recordedDigest}`,
        });
      }
    }

    const normTwinPath = normalizePath(twin.path);
    const reportMatches: Array<SpecCodeTwinAssertionResult> = [];
    for (const suite of report.testResults) {
      const suiteNorm = normalizePath(suite.name);
      if (
        suiteNorm !== normTwinPath &&
        !Str.endsWith(`/${normTwinPath}`)(suiteNorm)
      )
        continue;
      for (const ar of suite.assertionResults) {
        if (ar.title === twin.test) reportMatches.push(ar);
      }
    }
    if (reportMatches.length === 0) {
      pushFinding({
        code: "twin-test-missing",
        category: "twin",
        severity: "finding",
        specPath: spec.specPath,
        target: `${twin.path}::${twin.test}`,
        message: `Twin test "${twin.test}" has no result in test report for ${twin.path}`,
      });
    } else if (reportMatches.length > 1) {
      pushFinding({
        code: "twin-test-repeated",
        category: "twin",
        severity: "finding",
        specPath: spec.specPath,
        target: `${twin.path}::${twin.test}`,
        message: `Twin test "${twin.test}" appears ${String(reportMatches.length)} times in test report for ${twin.path}`,
      });
    } else {
      const ar = reportMatches[0];
      if (ar !== undefined) {
        const retried =
          (ar.retryCount !== undefined && ar.retryCount > 0) ||
          (ar.retries !== undefined && ar.retries > 0) ||
          (ar.invocations !== undefined && ar.invocations > 1) ||
          (ar.status === "passed" &&
            ar.failureMessages !== undefined &&
            ar.failureMessages.length > 0);
        if (retried) {
          pushFinding({
            code: "twin-test-retried",
            category: "twin",
            severity: "finding",
            specPath: spec.specPath,
            target: `${twin.path}::${twin.test}`,
            message: `Twin test "${twin.test}" was retried before passing`,
          });
        }
        if (
          ar.status === "skipped" ||
          ar.status === "pending" ||
          ar.status === "todo" ||
          ar.status === "disabled"
        ) {
          pushFinding({
            code: "twin-test-skipped",
            category: "twin",
            severity: "finding",
            specPath: spec.specPath,
            target: `${twin.path}::${twin.test}`,
            detail: ar.status,
            message: `Twin test "${twin.test}" did not run (status: ${ar.status})`,
          });
        } else if (ar.status !== "passed") {
          pushFinding({
            code: "twin-test-receipt-violation",
            category: "twin",
            severity: "finding",
            specPath: spec.specPath,
            target: `${twin.path}::${twin.test}`,
            detail: ar.status,
            message: `Twin test "${twin.test}" failed with status: ${ar.status}`,
          });
        } else if (
          twin.requireAssertions !== false &&
          ar.numPassingAsserts !== undefined &&
          ar.numPassingAsserts < 1
        ) {
          pushFinding({
            code: "twin-test-receipt-violation",
            category: "twin",
            severity: "finding",
            specPath: spec.specPath,
            target: `${twin.path}::${twin.test}`,
            detail: "zero-assertions",
            message: `Twin test "${twin.test}" passed with zero executed assertions`,
          });
        }
      }
    }
  }

  const ref = spec.refinement;
  const spockOk = isSupportedSpockVersion(ctx.spockVersion);
  if (!spockOk) {
    pushFinding({
      code: "unsupported-spock-version",
      category: "refinement",
      severity: "refusal",
      specPath: spec.specPath,
      target: "spockVersion",
      detail: ctx.spockVersion,
      message: `Spock version "${ctx.spockVersion}" is outside supported range 0.21.x`,
    });
  }

  const leafActions = new Set<string>(modelDecls?.actions ?? []);
  const exercisedActions = new Set<string>();
  const exercisedRules = new Set<string>();
  const seenTraceIds = new Set<string>();
  let guaranteesTraceUnsupported = false;
  let anyMatchedTrace = false;
  let anyTransitionTrace = false;

  if (ref.traces.length === 0) {
    pushFinding({
      code: "empty-trace",
      category: "refinement",
      severity: "refusal",
      specPath: spec.specPath,
      target: spec.modelName,
      message: `Refinement declaration for ${spec.modelName} contains zero recorded traces`,
    });
  }

  for (const trace of ref.traces) {
    if (seenTraceIds.has(trace.traceId)) {
      pushFinding({
        code: "duplicate-trace-id",
        category: "input",
        severity: "refusal",
        specPath: spec.specPath,
        target: trace.traceId,
        message: `Duplicate trace id ${trace.traceId} in spec ${spec.id}`,
      });
      continue;
    }
    seenTraceIds.add(trace.traceId);
    checked.traces.push(`${spec.id}:${trace.traceId}`);

    if (trace.timedOut === true) {
      pushFinding({
        code: "spock-timeout",
        category: "refinement",
        severity: "refusal",
        specPath: spec.specPath,
        target: trace.traceId,
        message: `Spock trace check timed out for ${trace.traceId}`,
      });
      continue;
    }

    if (trace.steps.length === 0) {
      pushFinding({
        code: "empty-trace",
        category: "refinement",
        severity: "refusal",
        specPath: spec.specPath,
        target: trace.traceId,
        message: `Recorded trace ${trace.traceId} is empty`,
      });
      continue;
    }

    if (!trace.complete) {
      pushFinding({
        code: "truncated-trace",
        category: "refinement",
        severity: "refusal",
        specPath: spec.specPath,
        target: trace.traceId,
        message: `Recorded trace ${trace.traceId} is missing its explicit end marker`,
      });
      continue;
    }

    const formattedRes = formatSpockTraceNdjson({
      steps: trace.steps,
      complete: trace.complete,
    });
    if (Result.isFailure(formattedRes)) {
      pushFinding({
        code: "trace-mismatch",
        category: "refinement",
        severity: "refusal",
        specPath: spec.specPath,
        target: trace.traceId,
        message: formattedRes.failure,
      });
      continue;
    }
    const expectedTraceDigest = sha256Digest(formattedRes.success);
    if (
      trace.spockTraceDigest !== undefined &&
      trace.spockTraceDigest !== expectedTraceDigest
    ) {
      pushFinding({
        code: "trace-mismatch",
        category: "refinement",
        severity: "refusal",
        specPath: spec.specPath,
        target: trace.traceId,
        message: `Trace ${trace.traceId} digest mismatch against formatted Spock NDJSON`,
      });
      continue;
    }

    if (!spockOk) continue;

    if (trace.spockTraceJson === undefined) {
      pushFinding({
        code: "spock-error",
        category: "refinement",
        severity: "refusal",
        specPath: spec.specPath,
        target: trace.traceId,
        message: `Missing Spock trace output for ${trace.traceId}`,
      });
      continue;
    }

    const spockRes = parseSpockTraceJsonl(trace.spockTraceJson);
    if (Result.isFailure(spockRes)) {
      pushFinding({
        code: "spock-error",
        category: "refinement",
        severity: "refusal",
        specPath: spec.specPath,
        target: trace.traceId,
        message: spockRes.failure,
      });
      continue;
    }
    const report = spockRes.success;
    if (report.model !== null && report.model !== spec.modelName) {
      pushFinding({
        code: "trace-mismatch",
        category: "refinement",
        severity: "refusal",
        specPath: spec.specPath,
        target: trace.traceId,
        message: `Spock trace report model "${report.model}" does not match declared model "${spec.modelName}"`,
      });
      continue;
    }
    if (report.coverage !== undefined) {
      for (const a of report.coverage.leaf_actions) leafActions.add(a);
    }

    const kind = report.outcome.kind;
    const msg = report.outcome.message ?? "";
    if (kind === "matches") {
      if (report.coverage?.ended === false) {
        pushFinding({
          code: "truncated-trace",
          category: "refinement",
          severity: "refusal",
          specPath: spec.specPath,
          target: trace.traceId,
          message: `Spock reported trace ${trace.traceId} ended without an end marker`,
        });
      } else {
        anyMatchedTrace = true;
        if (report.matched >= 2) anyTransitionTrace = true;
        if (report.coverage !== undefined) {
          for (const a of report.coverage.actions) {
            exercisedActions.add(a);
            if (modelDecls?.contractRules.includes(`${a}::requires`))
              exercisedRules.add(`${a}::requires`);
            if (modelDecls?.contractRules.includes(`${a}::ensures`))
              exercisedRules.add(`${a}::ensures`);
          }
        }
      }
    } else if (kind === "coverage") {
      const errs = Arr.join(report.outcome.errors ?? [], "; ");
      if (
        report.coverage?.ended === false ||
        Str.includes("end marker")(errs)
      ) {
        pushFinding({
          code: "truncated-trace",
          category: "refinement",
          severity: "refusal",
          specPath: spec.specPath,
          target: trace.traceId,
          message: errs || `Trace ${trace.traceId} ended without an end marker`,
        });
      } else {
        pushFinding({
          code: "spock-error",
          category: "refinement",
          severity: "refusal",
          specPath: spec.specPath,
          target: trace.traceId,
          message: errs || `Spock coverage failed for ${trace.traceId}`,
        });
      }
    } else if (kind === "diverges") {
      pushFinding({
        code: "refinement-diverged",
        category: "refinement",
        severity: "finding",
        specPath: spec.specPath,
        target: trace.traceId,
        message: `Trace ${trace.traceId} diverged from model ${spec.modelName}${report.outcome.line === null || report.outcome.line === undefined ? "" : ` at line ${String(report.outcome.line)}`}`,
      });
    } else if (kind === "invariant") {
      pushFinding({
        code: "refinement-invariant-failed",
        category: "refinement",
        severity: "finding",
        specPath: spec.specPath,
        target: trace.traceId,
        ...(report.outcome.name === undefined
          ? {}
          : { detail: report.outcome.name }),
        message: `Trace ${trace.traceId} violated invariant ${report.outcome.name ?? "unknown"}`,
      });
    } else if (kind === "step_property" || kind === "property") {
      pushFinding({
        code: "refinement-guarantee-failed",
        category: "refinement",
        severity: "finding",
        specPath: spec.specPath,
        target: trace.traceId,
        ...(report.outcome.name === undefined
          ? {}
          : { detail: report.outcome.name }),
        message: `Trace ${trace.traceId} violated ${kind} ${report.outcome.name ?? "unknown"}`,
      });
    } else if (kind === "error") {
      if (Str.includes("the trace has no states")(msg)) {
        pushFinding({
          code: "empty-trace",
          category: "refinement",
          severity: "refusal",
          specPath: spec.specPath,
          target: trace.traceId,
          message: msg,
        });
      } else if (Str.includes("the model has no action")(msg)) {
        pushFinding({
          code: "unknown-action",
          category: "refinement",
          severity: "refusal",
          specPath: spec.specPath,
          target: trace.traceId,
          message: msg,
        });
      } else if (Str.includes("requires clause of")(msg)) {
        pushFinding({
          code: "refinement-requires-failed",
          category: "refinement",
          severity: "finding",
          specPath: spec.specPath,
          target: trace.traceId,
          message: msg,
        });
      } else if (Str.includes("ensures clause of")(msg)) {
        pushFinding({
          code: "refinement-ensures-failed",
          category: "refinement",
          severity: "finding",
          specPath: spec.specPath,
          target: trace.traceId,
          message: msg,
        });
      } else if (
        Str.includes("does not check `guarantees`")(msg) ||
        Str.includes("guarantees")(msg)
      ) {
        guaranteesTraceUnsupported = true;
        couldNotCheck.push({
          target: `${spec.modelName}:guarantees`,
          reason: msg,
        });
      } else {
        pushFinding({
          code: "spock-error",
          category: "refinement",
          severity: "refusal",
          specPath: spec.specPath,
          target: trace.traceId,
          message: msg || `Spock returned error for ${trace.traceId}`,
        });
      }
    } else {
      pushFinding({
        code: "spock-error",
        category: "refinement",
        severity: "refusal",
        specPath: spec.specPath,
        target: trace.traceId,
        message: `Unknown Spock trace outcome kind: ${kind}`,
      });
    }
  }

  if (ref.spockCheckJson !== undefined && spockOk) {
    const checkRes = parseSpockCheckJson(ref.spockCheckJson);
    if (Result.isFailure(checkRes)) {
      pushFinding({
        code: "spock-error",
        category: "refinement",
        severity: "refusal",
        specPath: spec.specPath,
        target: spec.modelName,
        message: checkRes.failure,
      });
    } else {
      const check = checkRes.success;
      if (check.model !== null && check.model !== spec.modelName) {
        pushFinding({
          code: "trace-mismatch",
          category: "refinement",
          severity: "refusal",
          specPath: spec.specPath,
          target: spec.modelName,
          message: `Spock check model "${check.model}" does not match declared model "${spec.modelName}"`,
        });
      } else if (
        check.outcome.kind !== "ok" ||
        check.passed === false ||
        check.expectation_matched === false ||
        check.unchecked.length > 0
      ) {
        pushFinding({
          code: "refinement-guarantee-failed",
          category: "refinement",
          severity: "finding",
          specPath: spec.specPath,
          target: spec.modelName,
          ...(check.outcome.name === undefined
            ? {}
            : { detail: check.outcome.name }),
          message: `Spock check failed for ${spec.modelName}: ${check.outcome.kind}${check.unchecked.length > 0 ? ` (unchecked: ${Arr.join(check.unchecked, ", ")})` : ""}`,
        });
      } else if (modelDecls?.hasGuarantees) {
        for (const p of modelDecls.properties) exercisedRules.add(p);
      }
    }
  } else if (
    (modelDecls?.hasGuarantees === true || guaranteesTraceUnsupported) &&
    ref.requireGuaranteesCheck !== false
  ) {
    pushFinding({
      code: "refinement-guarantees-unchecked",
      category: "refinement",
      severity: "refusal",
      specPath: spec.specPath,
      target: spec.modelName,
      message: `Model ${spec.modelName} declares guarantees properties that spock trace cannot check; supply spockCheckJson from spock check`,
    });
  } else if (modelDecls?.hasGuarantees === true || guaranteesTraceUnsupported) {
    couldNotCheck.push({
      target: `${spec.modelName}:guarantees`,
      reason: "spockCheckJson was not supplied for guarantees verification",
    });
  }

  if (anyMatchedTrace) {
    for (const inv of modelDecls?.invariants ?? []) exercisedRules.add(inv);
  }
  if (anyTransitionTrace) {
    for (const sp of modelDecls?.stepProperties ?? []) exercisedRules.add(sp);
  }

  const allRules = sortStrings(
    Arr.dedupe([
      ...(modelDecls?.invariants ?? []),
      ...(modelDecls?.stepProperties ?? []),
      ...(modelDecls?.properties ?? []),
      ...(modelDecls?.contractRules ?? []),
    ])
  );
  const unusedActions = sortStrings(
    Arr.filter(Arr.fromIterable(leafActions), (a) => !exercisedActions.has(a))
  );
  const unusedRules = sortStrings(
    Arr.filter(allRules, (r) => !exercisedRules.has(r))
  );

  if (ref.requireAllActions === true) {
    for (const a of unusedActions) {
      pushFinding({
        code: "unused-action",
        category: "refinement",
        severity: "finding",
        specPath: spec.specPath,
        target: a,
        message: `Model action ${a} was not exercised by any trace`,
      });
    }
  }
  if (ref.requireAllRules === true) {
    for (const r of unusedRules) {
      pushFinding({
        code: "unused-rule",
        category: "refinement",
        severity: "finding",
        specPath: spec.specPath,
        target: r,
        message: `Model rule ${r} was not exercised by any trace`,
      });
    }
  }

  couldNotCheck.push({
    target: `${spec.modelName}:unrecorded-runs`,
    reason: SPEC_CODE_TWIN_SCOPE_NOTE,
  });

  return {
    specId: spec.id,
    specPath: spec.specPath,
    modelName: spec.modelName,
    exercisedActions: sortStrings(Arr.fromIterable(exercisedActions)),
    unusedActions,
    exercisedRules: sortStrings(Arr.fromIterable(exercisedRules)),
    unusedRules,
  };
};

const evaluateControls = (
  input: SpecCodeTwinInput,
  baseSourceMap: ReadonlyMap<string, string | null>,
  baseGitState: SpecCodeTwinGitState | undefined,
  pushFinding: (f: SpecCodeTwinFinding) => void,
  checkedControls: Array<string>
): void => {
  const baseById = new Map<string, SpecCodeTwinSpec>();
  for (const s of input.specs) {
    if (!baseById.has(s.id)) baseById.set(s.id, s);
  }
  const seenIds = new Set<string>();
  const seenPayloads = new Set<string>();
  const coveredRules = new Set<SpecCodeTwinRule>();

  for (const ctrl of input.plantedControls) {
    if (seenIds.has(ctrl.controlId)) {
      pushFinding({
        code: "duplicate-planted-control",
        category: "control",
        severity: "refusal",
        specPath: ctrl.mutatedSpec.specPath,
        target: ctrl.controlId,
        message: `Duplicate planted control id: ${ctrl.controlId}`,
      });
      continue;
    }
    seenIds.add(ctrl.controlId);
    checkedControls.push(ctrl.controlId);
    coveredRules.add(ctrl.targetRule);

    const baseline = baseById.get(ctrl.baselineSpecId);
    if (baseline === undefined) {
      pushFinding({
        code: "missing-planted-control",
        category: "control",
        severity: "refusal",
        specPath: ctrl.mutatedSpec.specPath,
        target: ctrl.controlId,
        message: `Planted control ${ctrl.controlId} references unknown baseline spec ${ctrl.baselineSpecId}`,
      });
      continue;
    }

    const ctrlVersion = ctrl.mutatedSpockVersion ?? input.spockVersion;
    const ctrlSources = new Map<string, string | null>(baseSourceMap);
    if (ctrl.mutatedSources !== undefined) {
      const bErr = checkSourcesBounds(ctrl.mutatedSources);
      if (bErr !== undefined) {
        pushFinding({
          code: "invalid-input",
          category: "control",
          severity: "refusal",
          specPath: ctrl.mutatedSpec.specPath,
          target: ctrl.controlId,
          message: `Planted control ${ctrl.controlId} has invalid mutatedSources: ${bErr}`,
        });
        continue;
      }
      for (const s of ctrl.mutatedSources) ctrlSources.set(s.path, s.content);
    }
    const ctrlGitState = ctrl.mutatedGitState ?? baseGitState;

    const baseDigest = digestOf("spec-code-twin-ctrl/1", [
      canonicalJson(
        toJsonSafe({
          version: input.spockVersion,
          spec: baseline,
          sources: Arr.map(
            sortStrings(Arr.fromIterable(baseSourceMap.keys())),
            (p) => [p, baseSourceMap.get(p) ?? null]
          ),
          gitState: baseGitState ?? null,
        })
      ),
    ]);
    const mutDigest = digestOf("spec-code-twin-ctrl/1", [
      canonicalJson(
        toJsonSafe({
          version: ctrlVersion,
          spec: ctrl.mutatedSpec,
          sources: Arr.map(
            sortStrings(Arr.fromIterable(ctrlSources.keys())),
            (p) => [p, ctrlSources.get(p) ?? null]
          ),
          gitState: ctrlGitState ?? null,
        })
      ),
    ]);

    if (baseDigest === mutDigest) {
      pushFinding({
        code: "noop-planted-control",
        category: "control",
        severity: "refusal",
        specPath: ctrl.mutatedSpec.specPath,
        target: ctrl.controlId,
        detail: ctrl.targetRule,
        message: `Planted control ${ctrl.controlId} for rule ${ctrl.targetRule} makes no change to baseline`,
      });
      continue;
    }

    const payloadKey = `${ctrl.targetRule}:${mutDigest}`;
    if (seenPayloads.has(payloadKey)) {
      pushFinding({
        code: "duplicate-planted-control",
        category: "control",
        severity: "refusal",
        specPath: ctrl.mutatedSpec.specPath,
        target: ctrl.controlId,
        detail: ctrl.targetRule,
        message: `Planted control ${ctrl.controlId} duplicates an existing control for ${ctrl.targetRule}`,
      });
      continue;
    }
    seenPayloads.add(payloadKey);

    const ctrlFindings: Array<SpecCodeTwinFinding> = [];
    const ctrlCtx: CoreEvalContext = {
      spockVersion: ctrlVersion,
      sourceMap: ctrlSources,
      parsedCache: new Map(),
      gitState: ctrlGitState,
    };
    evaluateSingleSpec(
      ctrl.mutatedSpec,
      ctrlCtx,
      (f) => {
        ctrlFindings.push(f);
      },
      [],
      { specs: [], symbols: [], twinTests: [], traces: [] }
    );
    const codes = sortStrings(Arr.dedupe(Arr.map(ctrlFindings, (f) => f.code)));
    if (codes.length === 0) {
      pushFinding({
        code: "unnoticed-planted-control",
        category: "control",
        severity: "refusal",
        specPath: ctrl.mutatedSpec.specPath,
        target: ctrl.controlId,
        detail: ctrl.targetRule,
        message: `Planted control ${ctrl.controlId} for rule ${ctrl.targetRule} was not caught`,
      });
    } else if (codes.length !== 1 || codes[0] !== ctrl.targetRule) {
      pushFinding({
        code: "misattributed-planted-control",
        category: "control",
        severity: "refusal",
        specPath: ctrl.mutatedSpec.specPath,
        target: ctrl.controlId,
        detail: Arr.join(codes, ","),
        message: `Planted control ${ctrl.controlId} expected only ${ctrl.targetRule}, got [${Arr.join(codes, ", ")}]`,
      });
    }
  }

  for (const rule of SPEC_CODE_TWIN_RULES) {
    if (!coveredRules.has(rule)) {
      pushFinding({
        code: "missing-planted-control",
        category: "control",
        severity: "refusal",
        specPath: "<controls>",
        target: rule,
        message: `Missing planted control for rule ${rule}`,
      });
    }
  }
};

const evaluateValidated = (
  input: SpecCodeTwinInput,
  sources: ReadonlyArray<SpecCodeTwinSource>,
  gitState: SpecCodeTwinGitState | undefined
): SpecCodeTwinVerdict => {
  const inputDigest = computeSpecCodeTwinInputDigest(input);
  const sourcesDigest = computeSpecCodeTwinSourcesDigest(sources);
  const sourceMap = new Map<string, string | null>(
    Arr.map(sources, (s) => [s.path, s.content] as const)
  );
  const findings: Array<SpecCodeTwinFinding> = [];
  const couldNotCheck: Array<SpecCodeTwinUnchecked> = [];
  const modelCoverage: Array<SpecCodeTwinModelCoverage> = [];
  const checked = {
    specs: [] as Array<string>,
    symbols: [] as Array<string>,
    twinTests: [] as Array<string>,
    traces: [] as Array<string>,
    plantedControls: [] as Array<string>,
  };

  if (input.specs.length === 0) {
    findings.push({
      code: "empty-declaration",
      category: "input",
      severity: "refusal",
      specPath: "<declaration>",
      target: "<declaration>",
      message: "Spec-code-twin declaration contains zero specs",
    });
    return buildVerdict({
      seamId: input.seamId,
      inputDigest,
      sourcesDigest,
      checked,
      couldNotCheck,
      modelCoverage,
      findings,
    });
  }

  const ctx: CoreEvalContext = {
    spockVersion: input.spockVersion,
    sourceMap,
    parsedCache: new Map(),
    gitState,
  };
  const seenSpecIds = new Set<string>();
  for (const spec of input.specs) {
    if (seenSpecIds.has(spec.id)) {
      findings.push({
        code: "duplicate-spec-id",
        category: "input",
        severity: "refusal",
        specPath: spec.specPath,
        target: spec.id,
        message: `Duplicate spec id: ${spec.id}`,
      });
      continue;
    }
    seenSpecIds.add(spec.id);
    const cov = evaluateSingleSpec(
      spec,
      ctx,
      (f) => {
        findings.push(f);
      },
      couldNotCheck,
      checked
    );
    modelCoverage.push(cov);
  }

  evaluateControls(
    input,
    sourceMap,
    gitState,
    (f) => {
      findings.push(f);
    },
    checked.plantedControls
  );

  const totalChecked =
    checked.specs.length +
    checked.symbols.length +
    checked.twinTests.length +
    checked.traces.length +
    checked.plantedControls.length;
  if (totalChecked === 0) {
    findings.push({
      code: "zero-checked-items",
      category: "input",
      severity: "refusal",
      specPath: "<declaration>",
      target: "<declaration>",
      message: "Zero items were checked by spec-code-twin seam",
    });
  }

  return buildVerdict({
    seamId: input.seamId,
    inputDigest,
    sourcesDigest,
    checked,
    couldNotCheck,
    modelCoverage,
    findings,
  });
};

export const extractSpecCodeTwinSymbol = (args: {
  readonly path: string;
  readonly content: string;
  readonly language: SpecCodeTwinLanguage;
  readonly symbol: string;
}): Result.Result<{ readonly content: string; readonly digest: H }, string> => {
  const res = extractSymbolsFromSource(args.path, args.content, args.language);
  if (Result.isFailure(res)) return Result.fail(res.failure);
  const matches = Arr.filter(res.success, (e) =>
    Arr.contains(e.names, args.symbol)
  );
  if (matches.length === 0)
    return Result.fail(`Symbol ${args.symbol} not found in ${args.path}`);
  if (matches.length > 1)
    return Result.fail(
      `Symbol ${args.symbol} is ambiguous (${String(matches.length)} matches) in ${args.path}`
    );
  const hit = matches[0];
  return hit === undefined
    ? Result.fail(`Symbol ${args.symbol} not found in ${args.path}`)
    : Result.succeed({ content: hit.content, digest: hit.digest });
};

export const evaluateSpecCodeTwinSeam = (args: {
  readonly input: unknown;
  readonly sources: ReadonlyArray<SpecCodeTwinSource>;
  readonly gitState?: SpecCodeTwinGitState;
}): SpecCodeTwinVerdict => {
  const decoded = decodeSpecCodeTwinInput(args.input);
  if (Result.isFailure(decoded)) return refuseSpecCodeTwin(decoded.failure);
  const boundsErr = checkSourcesBounds(args.sources);
  if (boundsErr !== undefined) return refuseSpecCodeTwin(boundsErr);
  if (args.gitState !== undefined) {
    const gitDecoded = S.decodeResult(SpecCodeTwinGitState)(
      args.gitState,
      strict
    );
    if (Result.isFailure(gitDecoded))
      return refuseSpecCodeTwin(
        `Invalid gitState: ${gitDecoded.failure.message}`
      );
    return evaluateValidated(decoded.success, args.sources, gitDecoded.success);
  }
  return evaluateValidated(decoded.success, args.sources, undefined);
};

export const evaluateSpecCodeTwinSeamJson = (args: {
  readonly inputJson: string;
  readonly sources: ReadonlyArray<SpecCodeTwinSource>;
  readonly gitState?: SpecCodeTwinGitState;
}): SpecCodeTwinVerdict => {
  const decoded = decodeSpecCodeTwinInputJson(args.inputJson);
  if (Result.isFailure(decoded)) return refuseSpecCodeTwin(decoded.failure);
  return evaluateSpecCodeTwinSeam({
    input: decoded.success,
    sources: args.sources,
    ...(args.gitState === undefined ? {} : { gitState: args.gitState }),
  });
};
