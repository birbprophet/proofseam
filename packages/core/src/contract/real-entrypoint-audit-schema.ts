import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import {
  digestOf,
  Sha256Digest as H,
  kit,
  Nat,
  WellFormedString as NE,
  Pos,
  WellFormedText as Txt,
} from "./text.ts";

export const REAL_ENTRYPOINT_AUDIT_SCHEMA_VERSION =
  "real-entrypoint-audit/1" as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;
const { Boolean: B, NullOr: Null } = S;

const GLOB = /[*?[\]{}!#]/u;
const SHA256_RE = /^sha256:[0-9a-f]{64}$/u;

const isNormalizedPath = (p: string): boolean =>
  p.length > 0 &&
  p.isWellFormed() &&
  !Str.startsWith("/")(p) &&
  !Str.includes("\\")(p) &&
  !Str.includes("\0")(p) &&
  !/^[A-Za-z]:/u.test(p) &&
  !GLOB.test(p) &&
  Arr.every(
    Str.split("/")(p),
    (part) => part !== "" && part !== "." && part !== ".."
  );

const SafeText = Txt.check(
  S.makeFilter((s: string) => !Str.includes("\0")(s) || "NUL byte disallowed")
);

export const EntrypointTargetKind = Lit(["rust", "wasm", "ffi", "ts"]);
export type EntrypointTargetKind = typeof EntrypointTargetKind.Type;

export const AuditFindingTarget = Lit(["rust", "wasm", "ffi", "ts", "<input>"]);
export type AuditFindingTarget = typeof AuditFindingTarget.Type;

export const SeamExecutionStatus = Lit([
  "executed",
  "skipped",
  "stubbed",
  "failed",
  "inconclusive",
]);
export type SeamExecutionStatus = typeof SeamExecutionStatus.Type;

export const SeamEntrypointContract = St({
  seam: SafeText,
  target: EntrypointTargetKind,
  symbol: SafeText,
  modulePath: SafeText,
  artifactPath: SafeText,
  expectedArtifactDigest: Null(SafeText),
  minVectors: Opt(Pos),
});
export type SeamEntrypointContract = typeof SeamEntrypointContract.Type;

export const ProductionEntrypointRecord = St({
  target: EntrypointTargetKind,
  symbol: SafeText,
  modulePath: SafeText,
  artifactPath: SafeText,
  artifactDigest: Null(SafeText),
  resolvedOriginPath: Opt(SafeText),
  resolvedOriginSymbol: Opt(SafeText),
  exportChain: Opt(A(SafeText)),
  implementationMarker: Opt(SafeText),
  isTestOnly: Opt(B),
});
export type ProductionEntrypointRecord = typeof ProductionEntrypointRecord.Type;

export const SeamExecutionTrace = St({
  seam: SafeText,
  target: EntrypointTargetKind,
  symbol: SafeText,
  artifactPath: SafeText,
  artifactDigest: Null(SafeText),
  actualCallee: Null(SafeText),
  actualModulePath: Opt(SafeText),
  calleeChain: Opt(A(SafeText)),
  executedVectors: Nat,
  status: SeamExecutionStatus,
  errorMarker: Opt(SafeText),
  shadowedByLocalHelper: Opt(B),
});
export type SeamExecutionTrace = typeof SeamExecutionTrace.Type;

export const RealEntrypointAuditInput = St({
  schemaVersion: L(REAL_ENTRYPOINT_AUDIT_SCHEMA_VERSION),
  seams: A(SeamEntrypointContract),
  inventory: A(ProductionEntrypointRecord),
  traces: A(SeamExecutionTrace),
});
export type RealEntrypointAuditInput = typeof RealEntrypointAuditInput.Type;

export const RealEntrypointViolationCode = Lit([
  "invalid-input",
  "empty-seams",
  "empty-inventory",
  "empty-traces",
  "duplicate-declaration",
  "malformed-declaration",
  "missing-entrypoint",
  "missing-artifact-digest",
  "artifact-digest-mismatch",
  "module-path-mismatch",
  "artifact-path-mismatch",
  "stubbed-callee",
  "aliased-stub",
  "synthetic-implementation",
  "shadowed-entrypoint",
  "unexercised-entrypoint",
  "target-skipped",
  "zero-executed-vectors",
  "trace-not-executed",
  "undeclared-seam-trace",
]);
export type RealEntrypointViolationCode =
  typeof RealEntrypointViolationCode.Type;

export const RealEntrypointFinding = St({
  seam: NE,
  target: AuditFindingTarget,
  symbol: NE,
  artifactPath: NE,
  actualCallee: Null(Txt),
  code: RealEntrypointViolationCode,
  message: NE,
});
export type RealEntrypointFinding = typeof RealEntrypointFinding.Type;

export const RealEntrypointAuditVerdict = St({
  schemaVersion: L(REAL_ENTRYPOINT_AUDIT_SCHEMA_VERSION),
  accepted: B,
  auditedSeams: A(NE),
  exercisedSymbols: A(NE),
  totalExecutedVectors: Nat,
  findings: A(RealEntrypointFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.findings.length === 0)
      ? undefined
      : "accepted iff zero findings"
  )
);
export type RealEntrypointAuditVerdict = typeof RealEntrypointAuditVerdict.Type;

export const STUB_SINGLE_TOKENS = new Set([
  "mock",
  "mocks",
  "mocked",
  "mocking",
  "stub",
  "stubs",
  "stubbed",
  "stubbing",
  "fake",
  "fakes",
  "faked",
  "faking",
  "shim",
  "shims",
  "shimmed",
  "shimming",
  "placeholder",
  "dummy",
  "noop",
  "synthetic",
  "unimplemented",
  "unreachable",
  "unbuilt",
  "todo",
]);

const TEST_ONLY_SEGMENTS = new Set([
  "test",
  "tests",
  "__tests__",
  "__mocks__",
  "__stubs__",
  "__fakes__",
  "fixtures",
  "fakes",
  "mocks",
  "stubs",
  "shims",
  "test-helpers",
  "test_helpers",
  "test-utils",
  "test_utils",
  "testutil",
  "testutils",
]);

const TEST_ONLY_FILE_RE =
  /(?:\.(?:test|spec|fake|mock|stub|shim)\.[a-z]+|_(?:test|mock|stub|fake|shim)\.[a-z]+)$/iu;

export const SHADOW_QUALIFIER_TOKENS = new Set([
  "local",
  "helper",
  "helpers",
  "shadow",
  "shadowed",
  "wrapper",
  "test",
  "tests",
]);

export const COMPACT_SUBSTRING_MARKERS: ReadonlyArray<
  readonly [string, string]
> = [
  ["notbuiltyet", "not-built-yet"],
  ["notyetbuilt", "not-yet-built"],
  ["notimplemented", "not-implemented"],
  ["unimplemented", "unimplemented"],
  ["placeholder", "placeholder"],
  ["inmemoryfake", "in-memory-fake"],
  ["testdouble", "test-double"],
  ["testonly", "test-only"],
  ["unbuilt", "unbuilt"],
  ["synthetic", "synthetic"],
  ["unreachable", "unreachable"],
  ["dryrun", "dry-run"],
  ["dummy", "dummy"],
  ["mock", "mock"],
  ["stub", "stub"],
  ["fake", "fake"],
  ["faking", "fake"],
];

const splitIdentifierTokens = (raw: string): ReadonlyArray<string> => {
  const expanded = Str.replace(
    /([A-Z]+)([A-Z][a-z])/gu,
    "$1 $2"
  )(Str.replace(/([a-z0-9])([A-Z])/gu, "$1 $2")(raw));
  return Option.getOrElse(
    Str.match(/[a-z0-9]+/gu)(Str.toLowerCase(expanded)),
    () => []
  );
};

const isTestOnlyPath = (path: string): boolean => {
  const normalized = Str.toLowerCase(path);
  if (TEST_ONLY_FILE_RE.test(normalized)) return true;
  const parts = Str.split("/")(normalized);
  return Arr.some(parts, (part) => TEST_ONLY_SEGMENTS.has(part));
};

const lastIndexOrNeg = (needle: string, haystack: string): number =>
  Option.getOrElse(Str.lastIndexOf(needle)(haystack), () => -1);

const splitCallee = (
  callee: string
): { readonly qualifier: string; readonly leaf: string } => {
  const trimmed = Str.trim(callee);
  const sepIdx = Math.max(
    lastIndexOrNeg("::", trimmed),
    lastIndexOrNeg("#", trimmed),
    lastIndexOrNeg(".", trimmed),
    lastIndexOrNeg("/", trimmed)
  );
  if (sepIdx === -1) return { qualifier: "", leaf: trimmed };
  const step = Str.slice(sepIdx, sepIdx + 2)(trimmed) === "::" ? 2 : 1;
  return {
    qualifier: Str.slice(0, sepIdx)(trimmed),
    leaf: Str.slice(sepIdx + step)(trimmed),
  };
};

const CODE_EXT_RE =
  /\.(?:rs|ts|tsx|mts|cts|js|jsx|mjs|cjs|wasm|rlib|so|dylib|dll|a|c|cc|cpp|h)$/iu;

export const JS_TS_COLLAPSE_STEMS = new Set(["index"]);
export const RUST_FILE_EXT_RE = /\.rs$/iu;
export const JS_TS_FILE_EXT_RE = /\.(?:ts|tsx|mts|cts|js|jsx|mjs|cjs)$/iu;

const stripCodeExt = (seg: string): string => Str.replace(CODE_EXT_RE, "")(seg);

const normalizeSeg = (seg: string, target: EntrypointTargetKind): string =>
  target === "ts" ? seg : Str.replace(/-/gu, "_")(seg);

const normalizeQualifierSegments = (
  raw: string,
  target: EntrypointTargetKind
): ReadonlyArray<string> | undefined => {
  const trimmed = Str.trim(raw);
  if (trimmed === "") return [];
  const cleaned = stripCodeExt(trimmed);
  const parts = Str.split(/::|[/#.]/u)(cleaned);
  if (parts.length === 0) return undefined;
  const out: Array<string> = [];
  for (const p of parts) {
    if (p === "" || p === "." || p === "..") return undefined;
    out.push(normalizeSeg(p, target));
  }
  return out;
};

const findingKey = (f: RealEntrypointFinding): string =>
  canonicalJson([
    f.code,
    f.seam,
    f.target,
    f.symbol,
    f.artifactPath,
    f.actualCallee,
    f.message,
  ]);

const sortedStrings = (xs: Iterable<string>): ReadonlyArray<string> =>
  Arr.sort(Arr.dedupe([...xs]), Order.String);

const buildVerdict = (input: {
  readonly auditedSeams: ReadonlyArray<string>;
  readonly exercisedSymbols: ReadonlyArray<string>;
  readonly totalExecutedVectors: number;
  readonly findings: ReadonlyArray<RealEntrypointFinding>;
}): RealEntrypointAuditVerdict => {
  const auditedSeams = sortedStrings(input.auditedSeams);
  const exercisedSymbols = sortedStrings(input.exercisedSymbols);
  const findings = kit.sortBy(input.findings, findingKey);
  const accepted = findings.length === 0;
  return {
    schemaVersion: REAL_ENTRYPOINT_AUDIT_SCHEMA_VERSION,
    accepted,
    auditedSeams,
    exercisedSymbols,
    totalExecutedVectors: input.totalExecutedVectors,
    findings,
    verdictDigest: digestOf("real-entrypoint-audit-verdict/1", [
      REAL_ENTRYPOINT_AUDIT_SCHEMA_VERSION,
      accepted,
      [...auditedSeams],
      [...exercisedSymbols],
      input.totalExecutedVectors,
      Arr.map(findings, (f) => [
        f.code,
        f.seam,
        f.target,
        f.symbol,
        f.artifactPath,
        f.actualCallee,
        f.message,
      ]),
    ]),
  };
};

const refuse = (message: string): RealEntrypointAuditVerdict =>
  buildVerdict({
    auditedSeams: [],
    exercisedSymbols: [],
    totalExecutedVectors: 0,
    findings: [
      {
        seam: "<input>",
        target: "<input>",
        symbol: "<input>",
        artifactPath: "<input>",
        actualCallee: null,
        code: "invalid-input",
        message,
      },
    ],
  });

const isValidDigest = (d: string | null): d is H =>
  d !== null && SHA256_RE.test(d);

const seamKey = (seam: string, target: EntrypointTargetKind, symbol: string) =>
  canonicalJson([seam, target, symbol]);

const inventoryKey = (
  target: EntrypointTargetKind,
  symbol: string,
  artifactPath: string
) => canonicalJson([target, symbol, artifactPath]);

export const realEntrypointSchemaOps = {
  isNormalizedPath,
  splitIdentifierTokens,
  isTestOnlyPath,
  splitCallee,
  stripCodeExt,
  normalizeSeg,
  normalizeQualifierSegments,
  buildVerdict,
  refuse,
  isValidDigest,
  seamKey,
  inventoryKey,
};
