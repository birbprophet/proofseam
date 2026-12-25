import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Predicate from "effect/Predicate";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  digestOf,
  Sha256Digest as H,
  kit,
  Nat,
  WellFormedString as NE,
  Pos,
  WellFormedText as Txt,
  strict,
} from "./text.ts";

export const REAL_ENTRYPOINT_AUDIT_SCHEMA_VERSION =
  "real-entrypoint-audit/1" as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;
const { Boolean: B, NullOr: Null } = S;

const GLOB = /[*?[\]{}!#]/u;
const SHA256_RE = /^sha256:[0-9a-f]{64}$/u;
const FORBIDDEN_KEYS = new Set(["__proto__", "constructor", "prototype"]);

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

const STUB_SINGLE_TOKENS = new Set([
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

const STUB_PHRASES: ReadonlyArray<ReadonlyArray<string>> = [
  ["not", "built", "yet"],
  ["not", "yet", "built"],
  ["not", "implemented"],
  ["no", "op"],
  ["to", "do"],
  ["test", "only"],
  ["test", "double"],
  ["dry", "run"],
  ["in", "memory", "fake"],
];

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

const SHADOW_QUALIFIER_TOKENS = new Set([
  "local",
  "helper",
  "helpers",
  "shadow",
  "shadowed",
  "wrapper",
  "test",
  "tests",
]);

const COMPACT_SUBSTRING_MARKERS: ReadonlyArray<readonly [string, string]> = [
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

const TODO_BENIGN_RE =
  /(?:mastodon|(?:auto|proto|photo|crypto)(?:doc|domain|download)|to(?:double|domain|doc|down))/gu;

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

export const detectStubMarker = (text: string): string | undefined => {
  const tokens = splitIdentifierTokens(text);
  for (const token of tokens) if (STUB_SINGLE_TOKENS.has(token)) return token;
  for (const phrase of STUB_PHRASES) {
    if (tokens.length < phrase.length) continue;
    for (let i = 0; i <= tokens.length - phrase.length; i += 1) {
      let all = true;
      for (let j = 0; j < phrase.length; j += 1) {
        if (tokens[i + j] !== phrase[j]) {
          all = false;
          break;
        }
      }
      if (all) return Arr.join(phrase, "-");
    }
  }
  const compact = Arr.join(tokens, "");
  if (compact !== "") {
    for (const [needle, label] of COMPACT_SUBSTRING_MARKERS) {
      if (Str.includes(needle)(compact)) return label;
    }
    if (/shim(?!mer)/u.test(compact)) return "shim";
    if (Str.includes("noop")(Str.replace(/snoop/gu, "")(compact)))
      return "noop";
  }
  for (const token of tokens) {
    if (Str.includes("todo")(Str.replace(TODO_BENIGN_RE, "")(token)))
      return "todo";
  }
  return undefined;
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

const RUST_COLLAPSE_STEMS = new Set(["lib", "main", "mod"]);

const JS_TS_COLLAPSE_STEMS = new Set(["index"]);

const RUST_FILE_EXT_RE = /\.rs$/iu;

const JS_TS_FILE_EXT_RE = /\.(?:ts|tsx|mts|cts|js|jsx|mjs|cjs)$/iu;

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

const allowedCalleeQualifiers = (
  contract: SeamEntrypointContract
): ReadonlySet<string> => {
  const allowed = new Set<string>();
  const add = (segs: ReadonlyArray<string>) => {
    if (segs.length > 0) allowed.add(Arr.join(segs, "::"));
  };
  const modNorm = normalizeQualifierSegments(
    contract.modulePath,
    contract.target
  );
  if (modNorm !== undefined) add(modNorm);
  if (contract.target !== "rust") {
    const artNorm = normalizeQualifierSegments(
      contract.artifactPath,
      contract.target
    );
    if (artNorm !== undefined) add(artNorm);
  }

  const rawParts = Str.split("/")(contract.modulePath);
  const lastRawPart = rawParts[rawParts.length - 1] ?? "";
  const isRustModule =
    contract.target === "rust" || RUST_FILE_EXT_RE.test(lastRawPart);
  const isJsTsModule =
    !isRustModule &&
    (contract.target === "ts" || JS_TS_FILE_EXT_RE.test(lastRawPart));
  let collapseStems: ReadonlySet<string> | undefined = undefined;
  if (isRustModule) collapseStems = RUST_COLLAPSE_STEMS;
  else if (isJsTsModule) collapseStems = JS_TS_COLLAPSE_STEMS;
  const noExtParts = Arr.map(rawParts, (seg, i) =>
    i === rawParts.length - 1 ? stripCodeExt(seg) : seg
  );
  const srcIdx = noExtParts.lastIndexOf("src");
  const crateOrPkg = srcIdx > 0 ? noExtParts[srcIdx - 1] : undefined;
  const afterSrc = srcIdx >= 0 ? noExtParts.slice(srcIdx + 1) : noExtParts;
  const subMods: Array<string> = [...afterSrc];
  if (
    collapseStems !== undefined &&
    subMods.length > 0 &&
    collapseStems.has(subMods[subMods.length - 1] ?? "")
  )
    subMods.pop();
  const lastPart = noExtParts[noExtParts.length - 1];
  const fileStem =
    lastPart !== undefined &&
    (collapseStems === undefined || !collapseStems.has(lastPart))
      ? lastPart
      : undefined;

  const artParts = Str.split("/")(contract.artifactPath);
  const artLast = artParts[artParts.length - 1];
  const artStem = artLast !== undefined ? stripCodeExt(artLast) : undefined;

  if (contract.target === "rust") {
    if (crateOrPkg !== undefined)
      add(Arr.map([crateOrPkg, ...subMods], (s) => normalizeSeg(s, "rust")));
    else if (subMods.length > 0)
      add(Arr.map(subMods, (s) => normalizeSeg(s, "rust")));
  } else if (contract.target === "wasm") {
    if (crateOrPkg !== undefined) {
      add(Arr.map([crateOrPkg, ...subMods], (s) => normalizeSeg(s, "wasm")));
      add([normalizeSeg(crateOrPkg, "wasm")]);
    } else if (subMods.length > 0) {
      add(Arr.map(subMods, (s) => normalizeSeg(s, "wasm")));
    }
    if (artStem !== undefined && artStem !== "")
      add([normalizeSeg(artStem, "wasm")]);
  } else if (contract.target === "ffi") {
    if (crateOrPkg !== undefined) {
      add(Arr.map([crateOrPkg, ...subMods], (s) => normalizeSeg(s, "ffi")));
      add([normalizeSeg(crateOrPkg, "ffi")]);
    }
    if (artStem !== undefined && artStem !== "") {
      add([normalizeSeg(artStem, "ffi")]);
      if (Str.startsWith("lib")(artStem) && artStem.length > 3)
        add([normalizeSeg(Str.slice(3)(artStem), "ffi")]);
    }
  } else {
    if (crateOrPkg !== undefined && subMods.length > 0)
      add([crateOrPkg, ...subMods]);
    if (subMods.length > 0) add(subMods);
    if (fileStem !== undefined) add([fileStem]);
  }

  return allowed;
};

const hasForbiddenKeyDeep = (value: unknown, depth = 0): string | undefined => {
  if (depth > 64 || value === null || typeof value !== "object")
    return undefined;
  if (Arr.isArray(value)) {
    for (const item of value) {
      const hit = hasForbiddenKeyDeep(item, depth + 1);
      if (hit !== undefined) return hit;
    }
    return undefined;
  }
  if (!Predicate.isObject(value)) return undefined;
  for (const [key, child] of Rec.toEntries(value)) {
    if (FORBIDDEN_KEYS.has(key)) return key;
    const hit = hasForbiddenKeyDeep(child, depth + 1);
    if (hit !== undefined) return hit;
  }
  return undefined;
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

const checkInventoryStubAndAlias = (
  seamName: string,
  record: ProductionEntrypointRecord,
  findings: Array<RealEntrypointFinding>
): void => {
  const push = (
    code: RealEntrypointViolationCode,
    actualCallee: string | null,
    message: string
  ) =>
    findings.push({
      seam: seamName,
      target: record.target,
      symbol: record.symbol || "<symbol>",
      artifactPath: record.artifactPath || "<artifact>",
      actualCallee,
      code,
      message,
    });

  if (record.isTestOnly === true)
    push(
      "synthetic-implementation",
      record.resolvedOriginSymbol ?? record.symbol,
      `Production inventory entry ${record.symbol} is marked test-only`
    );

  if (isTestOnlyPath(record.artifactPath) || isTestOnlyPath(record.modulePath))
    push(
      "synthetic-implementation",
      record.resolvedOriginPath ?? record.modulePath,
      `Production entrypoint ${record.symbol} points to a test-only or synthetic path`
    );

  if (record.implementationMarker !== undefined) {
    const marker = detectStubMarker(record.implementationMarker);
    if (marker !== undefined)
      push(
        "stubbed-callee",
        record.implementationMarker,
        `Production entrypoint ${record.symbol} carries stub marker "${marker}"`
      );
  }

  const directMarker =
    detectStubMarker(record.symbol) ??
    detectStubMarker(record.modulePath) ??
    detectStubMarker(record.artifactPath);
  if (directMarker !== undefined)
    push(
      "stubbed-callee",
      record.symbol,
      `Production entrypoint ${record.symbol} matches stub/placeholder marker "${directMarker}"`
    );

  if (record.resolvedOriginPath !== undefined) {
    const originPathMarker = detectStubMarker(record.resolvedOriginPath);
    if (
      originPathMarker !== undefined ||
      isTestOnlyPath(record.resolvedOriginPath)
    )
      push(
        "aliased-stub",
        record.resolvedOriginPath,
        `Entrypoint ${record.symbol} re-exports from stub or test-only origin ${record.resolvedOriginPath}`
      );
  }

  if (record.resolvedOriginSymbol !== undefined) {
    const originSymMarker = detectStubMarker(record.resolvedOriginSymbol);
    if (originSymMarker !== undefined)
      push(
        "aliased-stub",
        record.resolvedOriginSymbol,
        `Entrypoint ${record.symbol} aliases stub symbol ${record.resolvedOriginSymbol} ("${originSymMarker}")`
      );
  }

  for (const hop of record.exportChain ?? []) {
    const hopMarker = detectStubMarker(hop);
    if (hopMarker !== undefined || isTestOnlyPath(hop)) {
      push(
        "aliased-stub",
        hop,
        `Entrypoint ${record.symbol} export chain routes through stub or test-only hop ${canonicalJson(hop)}`
      );
      break;
    }
  }
};

const checkTrace = (
  contract: SeamEntrypointContract,
  inventoryRecord: ProductionEntrypointRecord | undefined,
  trace: SeamExecutionTrace,
  findings: Array<RealEntrypointFinding>
): boolean => {
  const push = (
    code: RealEntrypointViolationCode,
    message: string,
    actualCallee: string | null = trace.actualCallee
  ) =>
    findings.push({
      seam: contract.seam,
      target: contract.target,
      symbol: contract.symbol,
      artifactPath: trace.artifactPath || contract.artifactPath || "<artifact>",
      actualCallee,
      code,
      message,
    });

  let clean = true;

  if (trace.status === "skipped") {
    clean = false;
    push(
      "target-skipped",
      `Required ${contract.target} entrypoint ${contract.symbol} was skipped`
    );
  } else if (trace.status === "stubbed") {
    clean = false;
    push(
      "stubbed-callee",
      `Seam ${contract.seam} reported stubbed execution for ${contract.symbol}`
    );
  } else if (trace.status !== "executed") {
    clean = false;
    push(
      "trace-not-executed",
      `Seam ${contract.seam} execution status is ${trace.status}, not executed`
    );
  }

  const requiredVectors = contract.minVectors ?? 1;
  if (trace.executedVectors < requiredVectors) {
    clean = false;
    push(
      "zero-executed-vectors",
      `Seam ${contract.seam} executed ${String(trace.executedVectors)} vectors for ${contract.symbol} (minimum ${String(requiredVectors)})`
    );
  }

  if (trace.errorMarker !== undefined) {
    const errMarker = detectStubMarker(trace.errorMarker);
    if (errMarker !== undefined) {
      clean = false;
      push(
        "stubbed-callee",
        `Seam ${contract.seam} errorMarker "${trace.errorMarker}" indicates stubbed builder ("${errMarker}")`,
        trace.errorMarker
      );
    }
  }

  if (!isValidDigest(trace.artifactDigest)) {
    clean = false;
    push(
      "missing-artifact-digest",
      `Execution trace for ${contract.symbol} is missing a valid sha256 artifactDigest`
    );
  } else {
    if (
      isValidDigest(contract.expectedArtifactDigest) &&
      trace.artifactDigest !== contract.expectedArtifactDigest
    ) {
      clean = false;
      push(
        "artifact-digest-mismatch",
        `Execution trace artifactDigest ${trace.artifactDigest} does not match declared ${contract.expectedArtifactDigest}`
      );
    }
    if (
      inventoryRecord !== undefined &&
      isValidDigest(inventoryRecord.artifactDigest) &&
      trace.artifactDigest !== inventoryRecord.artifactDigest
    ) {
      clean = false;
      push(
        "artifact-digest-mismatch",
        `Execution trace artifactDigest ${trace.artifactDigest} does not match inventory ${inventoryRecord.artifactDigest}`
      );
    }
  }

  if (trace.artifactPath !== contract.artifactPath) {
    clean = false;
    push(
      "artifact-path-mismatch",
      `Execution trace artifactPath ${canonicalJson(trace.artifactPath)} does not match declared ${canonicalJson(contract.artifactPath)}`
    );
  }

  if (isTestOnlyPath(trace.artifactPath)) {
    clean = false;
    push(
      "synthetic-implementation",
      `Execution trace artifactPath ${canonicalJson(trace.artifactPath)} points to a synthetic or test-only artifact`
    );
  }

  if (
    trace.actualModulePath === undefined ||
    trace.actualModulePath !== contract.modulePath
  ) {
    clean = false;
    push(
      "module-path-mismatch",
      `Execution trace modulePath ${canonicalJson(trace.actualModulePath ?? null)} does not match declared ${canonicalJson(contract.modulePath)}`
    );
  }

  if (
    trace.actualModulePath !== undefined &&
    isTestOnlyPath(trace.actualModulePath)
  ) {
    clean = false;
    push(
      "synthetic-implementation",
      `Execution trace actualModulePath ${canonicalJson(trace.actualModulePath)} is test-only`
    );
  }

  if (trace.shadowedByLocalHelper === true) {
    clean = false;
    push(
      "shadowed-entrypoint",
      `Production entrypoint ${contract.symbol} was shadowed by a local helper`
    );
  }

  if (trace.actualCallee === null || Str.trim(trace.actualCallee) === "") {
    clean = false;
    push(
      "shadowed-entrypoint",
      `Execution trace for ${contract.symbol} recorded no actualCallee`
    );
  } else {
    const calleeMarker = detectStubMarker(trace.actualCallee);
    if (calleeMarker !== undefined) {
      clean = false;
      push(
        "stubbed-callee",
        `Actual callee ${canonicalJson(trace.actualCallee)} invokes stub/placeholder marker "${calleeMarker}"`
      );
    }
    if (isTestOnlyPath(trace.actualCallee)) {
      clean = false;
      push(
        "synthetic-implementation",
        `Actual callee ${canonicalJson(trace.actualCallee)} points to a test-only implementation`
      );
    }
    const { qualifier, leaf } = splitCallee(trace.actualCallee);
    if (leaf !== contract.symbol) {
      clean = false;
      push(
        "shadowed-entrypoint",
        `Actual callee ${canonicalJson(trace.actualCallee)} does not invoke declared symbol ${canonicalJson(contract.symbol)}`
      );
    } else if (qualifier === "") {
      if (contract.target !== "ffi") {
        clean = false;
        push(
          "module-path-mismatch",
          `Actual callee ${canonicalJson(trace.actualCallee)} omits required ${contract.target} module/crate qualifier for ${canonicalJson(contract.modulePath)}`
        );
      }
    } else {
      const qualTokens = splitIdentifierTokens(qualifier);
      const shadowTok = Arr.findFirst(qualTokens, (t) =>
        SHADOW_QUALIFIER_TOKENS.has(t)
      );
      if (shadowTok._tag === "Some") {
        clean = false;
        push(
          "shadowed-entrypoint",
          `Actual callee ${canonicalJson(trace.actualCallee)} routes through local/helper qualifier "${shadowTok.value}"`
        );
      } else {
        const qualSegs = normalizeQualifierSegments(qualifier, contract.target);
        const allowed = allowedCalleeQualifiers(contract);
        if (
          qualSegs === undefined ||
          qualSegs.length === 0 ||
          !allowed.has(Arr.join(qualSegs, "::"))
        ) {
          clean = false;
          push(
            "module-path-mismatch",
            `Actual callee ${canonicalJson(trace.actualCallee)} qualifier ${canonicalJson(qualifier)} does not match declared module/crate for ${canonicalJson(contract.modulePath)}`
          );
        }
      }
    }
  }

  for (const hop of trace.calleeChain ?? []) {
    const hopMarker = detectStubMarker(hop);
    if (hopMarker !== undefined) {
      clean = false;
      push(
        "aliased-stub",
        `Execution calleeChain routes through stubbed/aliased hop ${canonicalJson(hop)} ("${hopMarker}")`,
        hop
      );
      break;
    }
    if (isTestOnlyPath(hop)) {
      clean = false;
      push(
        "synthetic-implementation",
        `Execution calleeChain routes through test-only hop ${canonicalJson(hop)}`,
        hop
      );
      break;
    }
    const { qualifier: hopQual } = splitCallee(hop);
    if (hopQual !== "") {
      const hopShadow = Arr.findFirst(splitIdentifierTokens(hopQual), (t) =>
        SHADOW_QUALIFIER_TOKENS.has(t)
      );
      if (hopShadow._tag === "Some") {
        clean = false;
        push(
          "shadowed-entrypoint",
          `Execution calleeChain hop ${canonicalJson(hop)} routes through local/helper qualifier "${hopShadow.value}"`,
          hop
        );
        break;
      }
    }
  }

  return clean;
};

export const evaluateRealEntrypointAudit = (
  raw: RealEntrypointAuditInput
): RealEntrypointAuditVerdict => {
  const forbidden = hasForbiddenKeyDeep(raw);
  if (forbidden !== undefined)
    return refuse(`Disallowed prototype key in input: ${forbidden}`);
  const decoded = S.decodeResult(RealEntrypointAuditInput)(raw, strict);
  if (Result.isFailure(decoded)) return refuse(decoded.failure.message);
  const input = decoded.success;
  const findings: Array<RealEntrypointFinding> = [];

  if (input.seams.length === 0)
    findings.push({
      seam: "<seams>",
      target: "<input>",
      symbol: "<seams>",
      artifactPath: "<seams>",
      actualCallee: null,
      code: "empty-seams",
      message: "Declared seam contract list is empty",
    });

  if (input.inventory.length === 0)
    findings.push({
      seam: "<inventory>",
      target: "<input>",
      symbol: "<inventory>",
      artifactPath: "<inventory>",
      actualCallee: null,
      code: "empty-inventory",
      message: "Production entrypoint inventory is empty",
    });

  if (input.traces.length === 0)
    findings.push({
      seam: "<traces>",
      target: "<input>",
      symbol: "<traces>",
      artifactPath: "<traces>",
      actualCallee: null,
      code: "empty-traces",
      message: "Execution/conformance traces list is empty",
    });

  const seamsByKey = new Map<string, SeamEntrypointContract>();
  const sortedSeams = kit.sortBy(input.seams, (s) =>
    canonicalJson([
      s.seam,
      s.target,
      s.symbol,
      s.modulePath,
      s.artifactPath,
      s.expectedArtifactDigest,
      s.minVectors ?? null,
    ])
  );
  for (const s of sortedSeams) {
    const sName = Str.trim(s.seam) === "" ? "<seam>" : s.seam;
    const sym = Str.trim(s.symbol) === "" ? "<symbol>" : s.symbol;
    const art = Str.trim(s.artifactPath) === "" ? "<artifact>" : s.artifactPath;
    if (
      Str.trim(s.seam) === "" ||
      Str.trim(s.symbol) === "" ||
      !isNormalizedPath(s.modulePath) ||
      !isNormalizedPath(s.artifactPath)
    ) {
      findings.push({
        seam: sName,
        target: s.target,
        symbol: sym,
        artifactPath: art,
        actualCallee: null,
        code: "malformed-declaration",
        message: `Malformed seam declaration for ${sName}/${sym}`,
      });
      continue;
    }
    const key = seamKey(s.seam, s.target, s.symbol);
    if (seamsByKey.has(key)) {
      findings.push({
        seam: s.seam,
        target: s.target,
        symbol: s.symbol,
        artifactPath: s.artifactPath,
        actualCallee: null,
        code: "duplicate-declaration",
        message: `Duplicate seam contract declaration for (${s.seam}, ${s.target}, ${s.symbol})`,
      });
      continue;
    }
    seamsByKey.set(key, s);
  }

  const inventoryByExact = new Map<string, ProductionEntrypointRecord>();
  const inventoryByTargetSymbol = new Map<
    string,
    Array<ProductionEntrypointRecord>
  >();
  const duplicateInventoryRecords: Array<ProductionEntrypointRecord> = [];
  const sortedInventory = kit.sortBy(input.inventory, (r) =>
    canonicalJson([
      r.target,
      r.symbol,
      r.artifactPath,
      r.modulePath,
      r.artifactDigest,
      r.resolvedOriginPath ?? null,
      r.resolvedOriginSymbol ?? null,
      r.exportChain === undefined ? null : [...r.exportChain],
      r.implementationMarker ?? null,
      r.isTestOnly ?? null,
    ])
  );
  for (const r of sortedInventory) {
    const sym = Str.trim(r.symbol) === "" ? "<symbol>" : r.symbol;
    const art = Str.trim(r.artifactPath) === "" ? "<artifact>" : r.artifactPath;
    if (
      Str.trim(r.symbol) === "" ||
      !isNormalizedPath(r.modulePath) ||
      !isNormalizedPath(r.artifactPath)
    ) {
      findings.push({
        seam: "<inventory>",
        target: r.target,
        symbol: sym,
        artifactPath: art,
        actualCallee: null,
        code: "malformed-declaration",
        message: `Malformed production inventory record for ${sym}`,
      });
      continue;
    }
    const exKey = inventoryKey(r.target, r.symbol, r.artifactPath);
    if (inventoryByExact.has(exKey)) {
      findings.push({
        seam: "<inventory>",
        target: r.target,
        symbol: r.symbol,
        artifactPath: r.artifactPath,
        actualCallee: null,
        code: "duplicate-declaration",
        message: `Duplicate production inventory entry for (${r.target}, ${r.symbol}, ${r.artifactPath})`,
      });
      duplicateInventoryRecords.push(r);
      continue;
    }
    inventoryByExact.set(exKey, r);
    const tsKey = canonicalJson([r.target, r.symbol]);
    const list = inventoryByTargetSymbol.get(tsKey) ?? [];
    list.push(r);
    inventoryByTargetSymbol.set(tsKey, list);
  }

  const tracesBySeamKey = new Map<string, Array<SeamExecutionTrace>>();
  const sortedTraces = kit.sortBy(input.traces, (t) =>
    canonicalJson([
      t.seam,
      t.target,
      t.symbol,
      t.artifactPath,
      t.artifactDigest,
      t.actualCallee,
      t.actualModulePath ?? null,
      t.calleeChain === undefined ? null : [...t.calleeChain],
      t.status,
      t.executedVectors,
      t.errorMarker ?? null,
      t.shadowedByLocalHelper ?? null,
    ])
  );
  for (const t of sortedTraces) {
    const k = seamKey(t.seam, t.target, t.symbol);
    if (!seamsByKey.has(k)) {
      const calleeMarker =
        t.actualCallee === null ? undefined : detectStubMarker(t.actualCallee);
      findings.push({
        seam: Str.trim(t.seam) === "" ? "<trace>" : t.seam,
        target: t.target,
        symbol: Str.trim(t.symbol) === "" ? "<symbol>" : t.symbol,
        artifactPath:
          Str.trim(t.artifactPath) === "" ? "<artifact>" : t.artifactPath,
        actualCallee: t.actualCallee,
        code:
          t.status === "stubbed" || calleeMarker !== undefined
            ? "stubbed-callee"
            : "undeclared-seam-trace",
        message: `Execution trace references undeclared seam (${t.seam}, ${t.target}, ${t.symbol})`,
      });
      continue;
    }
    const list = tracesBySeamKey.get(k) ?? [];
    list.push(t);
    tracesBySeamKey.set(k, list);
  }

  const auditedSeams: Array<string> = [];
  const exercisedSymbols: Array<string> = [];
  const matchedInventoryKeys = new Set<string>();
  let totalExecutedVectors = 0;

  for (const [, contract] of seamsByKey) {
    auditedSeams.push(contract.seam);

    const seamStubMarker =
      detectStubMarker(contract.symbol) ??
      detectStubMarker(contract.modulePath) ??
      detectStubMarker(contract.artifactPath);
    if (seamStubMarker !== undefined)
      findings.push({
        seam: contract.seam,
        target: contract.target,
        symbol: contract.symbol,
        artifactPath: contract.artifactPath,
        actualCallee: contract.symbol,
        code: "stubbed-callee",
        message: `Declared seam ${contract.seam} binds to stub/placeholder marker "${seamStubMarker}"`,
      });

    if (
      isTestOnlyPath(contract.artifactPath) ||
      isTestOnlyPath(contract.modulePath)
    )
      findings.push({
        seam: contract.seam,
        target: contract.target,
        symbol: contract.symbol,
        artifactPath: contract.artifactPath,
        actualCallee: contract.modulePath,
        code: "synthetic-implementation",
        message: `Declared seam ${contract.seam} points to a synthetic/test-only path`,
      });

    if (!isValidDigest(contract.expectedArtifactDigest))
      findings.push({
        seam: contract.seam,
        target: contract.target,
        symbol: contract.symbol,
        artifactPath: contract.artifactPath,
        actualCallee: null,
        code: "missing-artifact-digest",
        message: `Declared seam ${contract.seam} is missing a valid sha256 expectedArtifactDigest`,
      });

    const exactInv = inventoryByExact.get(
      inventoryKey(contract.target, contract.symbol, contract.artifactPath)
    );
    const fallbackInv =
      exactInv ??
      inventoryByTargetSymbol.get(
        canonicalJson([contract.target, contract.symbol])
      )?.[0];

    if (fallbackInv === undefined) {
      findings.push({
        seam: contract.seam,
        target: contract.target,
        symbol: contract.symbol,
        artifactPath: contract.artifactPath,
        actualCallee: null,
        code: "missing-entrypoint",
        message: `Declared production entrypoint ${contract.symbol} (${contract.target}) is absent from production inventory`,
      });
    } else {
      matchedInventoryKeys.add(
        inventoryKey(
          fallbackInv.target,
          fallbackInv.symbol,
          fallbackInv.artifactPath
        )
      );
      checkInventoryStubAndAlias(contract.seam, fallbackInv, findings);
      if (fallbackInv.artifactPath !== contract.artifactPath)
        findings.push({
          seam: contract.seam,
          target: contract.target,
          symbol: contract.symbol,
          artifactPath: fallbackInv.artifactPath,
          actualCallee: fallbackInv.symbol,
          code: "artifact-path-mismatch",
          message: `Inventory artifactPath ${canonicalJson(fallbackInv.artifactPath)} does not match declared ${canonicalJson(contract.artifactPath)}`,
        });
      if (fallbackInv.modulePath !== contract.modulePath)
        findings.push({
          seam: contract.seam,
          target: contract.target,
          symbol: contract.symbol,
          artifactPath: fallbackInv.artifactPath,
          actualCallee: fallbackInv.modulePath,
          code: "module-path-mismatch",
          message: `Inventory modulePath ${canonicalJson(fallbackInv.modulePath)} does not match declared ${canonicalJson(contract.modulePath)}`,
        });
      if (!isValidDigest(fallbackInv.artifactDigest))
        findings.push({
          seam: contract.seam,
          target: contract.target,
          symbol: contract.symbol,
          artifactPath: fallbackInv.artifactPath,
          actualCallee: fallbackInv.symbol,
          code: "missing-artifact-digest",
          message: `Production inventory entry ${contract.symbol} is missing a valid sha256 artifactDigest`,
        });
      else if (
        isValidDigest(contract.expectedArtifactDigest) &&
        fallbackInv.artifactDigest !== contract.expectedArtifactDigest
      )
        findings.push({
          seam: contract.seam,
          target: contract.target,
          symbol: contract.symbol,
          artifactPath: fallbackInv.artifactPath,
          actualCallee: fallbackInv.symbol,
          code: "artifact-digest-mismatch",
          message: `Inventory artifactDigest ${fallbackInv.artifactDigest} does not match declared ${contract.expectedArtifactDigest}`,
        });
    }

    const traces =
      tracesBySeamKey.get(
        seamKey(contract.seam, contract.target, contract.symbol)
      ) ?? [];
    if (traces.length === 0) {
      findings.push({
        seam: contract.seam,
        target: contract.target,
        symbol: contract.symbol,
        artifactPath: contract.artifactPath,
        actualCallee: null,
        code: "unexercised-entrypoint",
        message: `Declared ${contract.target} production entrypoint ${contract.symbol} was not exercised by any trace`,
      });
      continue;
    }

    let anyClean = false;
    for (const trace of traces) {
      const ok = checkTrace(contract, fallbackInv, trace, findings);
      if (ok) {
        anyClean = true;
        totalExecutedVectors += trace.executedVectors;
      }
    }
    if (anyClean && fallbackInv !== undefined)
      exercisedSymbols.push(`${contract.target}:${contract.symbol}`);
  }

  for (const [exKey, record] of inventoryByExact) {
    if (matchedInventoryKeys.has(exKey)) continue;
    checkInventoryStubAndAlias("<inventory>", record, findings);
    if (!isValidDigest(record.artifactDigest))
      findings.push({
        seam: "<inventory>",
        target: record.target,
        symbol: record.symbol,
        artifactPath: record.artifactPath,
        actualCallee: record.symbol,
        code: "missing-artifact-digest",
        message: `Production inventory entry ${record.symbol} is missing a valid sha256 artifactDigest`,
      });
    findings.push({
      seam: "<inventory>",
      target: record.target,
      symbol: record.symbol,
      artifactPath: record.artifactPath,
      actualCallee: null,
      code: "unexercised-entrypoint",
      message: `Declared ${record.target} production inventory entrypoint ${record.symbol} is not covered by any seam contract or execution trace`,
    });
  }

  for (const dup of duplicateInventoryRecords) {
    checkInventoryStubAndAlias("<inventory>", dup, findings);
    if (!isValidDigest(dup.artifactDigest))
      findings.push({
        seam: "<inventory>",
        target: dup.target,
        symbol: dup.symbol,
        artifactPath: dup.artifactPath,
        actualCallee: dup.symbol,
        code: "missing-artifact-digest",
        message: `Duplicate production inventory entry ${dup.symbol} is missing a valid sha256 artifactDigest`,
      });
  }

  return buildVerdict({
    auditedSeams,
    exercisedSymbols,
    totalExecutedVectors,
    findings,
  });
};

export const evaluateRealEntrypointAuditJson = (
  raw: string
): RealEntrypointAuditVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return refuse(parsed.failure.message);
  const forbidden = hasForbiddenKeyDeep(parsed.success);
  if (forbidden !== undefined)
    return refuse(`Disallowed prototype key in input JSON: ${forbidden}`);
  const decoded = S.decodeUnknownResult(RealEntrypointAuditInput)(
    parsed.success,
    strict
  );
  return Result.isFailure(decoded)
    ? refuse(`Invalid real-entrypoint-audit input: ${decoded.failure.message}`)
    : evaluateRealEntrypointAudit(decoded.success);
};
