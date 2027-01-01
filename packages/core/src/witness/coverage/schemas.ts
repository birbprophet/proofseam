import * as A from "effect/Array";
import * as Ord from "effect/Order";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../../contract/index.ts";

export const COVERAGE_SCHEMA_VERSION = "proofseam-coverage/1" as const;

export const COVERAGE_SKIP_DIRS: ReadonlySet<string> = new Set([
  ".git",
  ".lake",
  "node_modules",
  "target",
]);

const FORBIDDEN_KEYS: ReadonlySet<string> = new Set([
  "__proto__",
  "constructor",
  "prototype",
]);

type AstVal =
  | undefined
  | null
  | boolean
  | number
  | string
  | bigint
  | RegExp
  | ReadonlyArray<AstVal>
  | { readonly [key: string]: AstVal };
export type AstRec = Record<string, AstVal>;

const isRec = (v: unknown): v is AstRec =>
  typeof v === "object" && v !== null && !A.isArray(v);

const hasForbiddenKey = (value: unknown): string | undefined => {
  const seen = new Set<unknown>();
  const hits: Array<string> = [];
  const walk = (node: unknown, loc: string): void => {
    if (typeof node !== "object" || node === null) return;
    if (seen.has(node)) return;
    seen.add(node);
    if (A.isArray(node)) {
      for (let i = 0; i < node.length; i += 1) {
        walk(node[i], `${loc}[${String(i)}]`);
      }
      return;
    }
    if (!isRec(node)) return;
    for (const key of A.sort(Rec.keys(node), Ord.String)) {
      if (FORBIDDEN_KEYS.has(key)) hits.push(`"${key}" at ${loc}`);
      walk(Object.getOwnPropertyDescriptor(node, key)?.value, `${loc}.${key}`);
    }
  };
  walk(value, "$");
  if (hits.length === 0) return undefined;
  const sorted = A.sort(A.dedupe(hits), Ord.String);
  return `Forbidden prototype-pollution key(s): ${A.join(sorted, ", ")}`;
};

const NonBlank = C.WellFormedString.check(
  S.makeFilter((s: string) => {
    if (Str.includes("\0")(s)) return "value must not contain NUL character";
    return Str.trim(s) !== "" || "value must not be blank";
  })
);

const isValidTextField = (v: unknown): v is string =>
  typeof v === "string" && Str.trim(v) !== "" && !Str.includes("\0")(v);

const isConfinedPath = (p: string): boolean =>
  !Str.startsWith("/")(p) &&
  !Str.includes("\\")(p) &&
  !Str.includes("\0")(p) &&
  !/^[A-Za-z]:/u.test(p) &&
  !A.contains(Str.split("/")(p), "..");

const ConfinedFilePath = NonBlank.check(
  S.makeFilter((p: string) => {
    if (!isConfinedPath(p)) return "path escapes repository root";
    if (/[*?]/u.test(p)) return "path must not contain glob wildcards";
    const segs = Str.split("/")(p);
    if (A.some(segs, (s) => s === "" || s === "."))
      return "path contains empty or dot segment";
    return true;
  })
);

const BoundaryName = NonBlank.check(
  S.makeFilter((name: string) => {
    if (FORBIDDEN_KEYS.has(name)) return `boundary name "${name}" is forbidden`;
    return (
      /^[A-Za-z][A-Za-z0-9_-]*$/u.test(name) ||
      "boundary name must match /^[A-Za-z][A-Za-z0-9_-]*$/"
    );
  })
);

const SeamKind = NonBlank.check(S.isPattern(/^[a-z][a-z0-9_-]*$/u));

const SymbolPattern = NonBlank.check(
  S.makeFilter((pat: string) => {
    if (/[\r\n\0]/u.test(pat)) return "symbol pattern must be single-line";
    return true;
  })
);

export const CoverageExportKind = S.Literals([
  "ts_function",
  "ts_const",
  "ts_class",
  "ts_default",
  "ts_reexport",
  "ts_type",
  "rust_pub_fn",
  "rust_pub_const",
  "rust_pub_static",
  "rust_pub_struct",
  "rust_pub_enum",
  "rust_pub_trait",
  "rust_pub_type",
  "rust_pub_use",
  "rust_wasm_bindgen",
  "rust_no_mangle",
]);
export type CoverageExportKind = typeof CoverageExportKind.Type;

export const DEFAULT_COVERAGE_EXPORT_KINDS: ReadonlyArray<CoverageExportKind> =
  [
    "ts_function",
    "ts_const",
    "ts_class",
    "ts_default",
    "ts_reexport",
    "rust_pub_fn",
    "rust_pub_const",
    "rust_pub_static",
    "rust_pub_struct",
    "rust_pub_enum",
    "rust_pub_trait",
    "rust_pub_use",
    "rust_wasm_bindgen",
    "rust_no_mangle",
  ];

export const CoverageSeamMatch = S.Literals(["file-or-symbol", "symbol-only"]);
export type CoverageSeamMatch = typeof CoverageSeamMatch.Type;

export const CoverageBoundaryRule = S.Struct({
  include: C.SourceGlobs,
  exclude: S.optionalKey(C.SourceGlobs),
  symbolPatterns: S.optionalKey(S.NonEmptyArray(SymbolPattern)),
  exportKinds: S.optionalKey(S.NonEmptyArray(CoverageExportKind)),
  minSeams: S.optionalKey(S.Int.check(S.isGreaterThanOrEqualTo(1))),
  requiredSeamKinds: S.optionalKey(S.NonEmptyArray(SeamKind)),
  allowEmptyFiles: S.optionalKey(S.Boolean),
  allowEmptySymbols: S.optionalKey(S.Boolean),
  seamMatch: S.optionalKey(CoverageSeamMatch),
});
export type CoverageBoundaryRule = typeof CoverageBoundaryRule.Type;

export const CoverageSeamDeclaration = S.Struct({
  id: NonBlank,
  kind: S.optionalKey(SeamKind),
  boundary: S.optionalKey(BoundaryName),
  file: ConfinedFilePath,
  symbol: S.optionalKey(NonBlank),
});
export type CoverageSeamDeclaration = typeof CoverageSeamDeclaration.Type;

export const CoverageConfig = S.Struct({
  boundaries: S.Record(BoundaryName, CoverageBoundaryRule).check(
    S.makeFilter(
      (b) => Rec.keys(b).length > 0 || "boundaries must not be empty"
    )
  ),
  seams: S.optionalKey(S.Array(CoverageSeamDeclaration)),
  specsPath: S.optionalKey(ConfinedFilePath),
  seamManifestPath: S.optionalKey(ConfinedFilePath),
});
export type CoverageConfig = typeof CoverageConfig.Type;

export const CoverageDiscoveredExport = S.Struct({
  file: S.String,
  symbol: S.String,
  kind: CoverageExportKind,
  line: S.Int.check(S.isGreaterThanOrEqualTo(1)),
  attributes: S.Array(S.String),
});
export type CoverageDiscoveredExport = typeof CoverageDiscoveredExport.Type;

export const CoverageSeamRef = S.Struct({
  id: S.String,
  kind: S.String,
  boundary: S.optionalKey(S.String),
  file: S.String,
  symbol: S.optionalKey(S.String),
});
export type CoverageSeamRef = typeof CoverageSeamRef.Type;

export const CoverageBoundaryResult = S.Struct({
  boundary: S.String,
  file: S.String,
  symbol: S.String,
  kind: CoverageExportKind,
  line: S.Int.check(S.isGreaterThanOrEqualTo(1)),
  seamCount: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  minSeams: S.Int.check(S.isGreaterThanOrEqualTo(1)),
  matchedSeams: S.Array(S.String),
  matchedSeamKinds: S.Array(S.String),
  missingSeamKinds: S.Array(S.String),
  status: S.Literals(["covered", "uncovered"]),
});
export type CoverageBoundaryResult = typeof CoverageBoundaryResult.Type;

export const CoverageGroupSummary = S.Struct({
  boundary: S.String,
  matchedFiles: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  totalBoundaries: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  coveredBoundaries: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  uncoveredBoundaries: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  minSeams: S.Int.check(S.isGreaterThanOrEqualTo(1)),
  ok: S.Boolean,
});
export type CoverageGroupSummary = typeof CoverageGroupSummary.Type;

export const CoverageIssueCode = S.Literals([
  "empty-glob",
  "empty-boundary",
  "parse-error",
  "uncovered-boundary",
  "missing-seam-kind",
]);
export type CoverageIssueCode = typeof CoverageIssueCode.Type;

export const CoverageIssue = S.Struct({
  code: CoverageIssueCode,
  boundary: S.String,
  message: S.String,
  file: S.optionalKey(S.String),
  symbol: S.optionalKey(S.String),
  line: S.optionalKey(S.Int.check(S.isGreaterThanOrEqualTo(1))),
});
export type CoverageIssue = typeof CoverageIssue.Type;

export const CoverageReport = S.Struct({
  tool: S.Literal("proofseam"),
  command: S.Literal("coverage"),
  schemaVersion: S.Literal(COVERAGE_SCHEMA_VERSION),
  ok: S.Boolean,
  config: S.NullOr(S.String),
  specs: S.NullOr(S.String),
  seamManifest: S.NullOr(S.String),
  scannedFiles: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  totalBoundaries: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  coveredBoundaries: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  uncoveredBoundaries: S.Int.check(S.isGreaterThanOrEqualTo(0)),
  groups: S.Array(CoverageGroupSummary),
  boundaries: S.Array(CoverageBoundaryResult),
  blindSpots: S.Array(CoverageBoundaryResult),
  issues: S.Array(CoverageIssue),
  verdictDigest: C.Sha256Digest,
});
export type CoverageReport = typeof CoverageReport.Type;

const matchSymbolSequence = (
  pattern: ReadonlyArray<string>,
  items: ReadonlyArray<string>
): boolean => {
  let [p, i, star, mark] = [0, 0, -1, 0];
  while (i < items.length) {
    const tok = pattern[p];
    if (tok === "*") {
      star = p;
      mark = i;
      p += 1;
    } else if (tok !== undefined && (tok === "?" || tok === items[i])) {
      p += 1;
      i += 1;
    } else if (star >= 0) {
      mark += 1;
      p = star + 1;
      i = mark;
    } else return false;
  }
  return A.every(pattern.slice(p), (tok) => tok === "*");
};

const matchesSymbolPattern = (input: {
  readonly pattern: string;
  readonly symbol: string;
}): boolean =>
  matchSymbolSequence(Array.from(input.pattern), Array.from(input.symbol));

const matchesAnySymbolPattern = (
  patterns: ReadonlyArray<string> | undefined,
  symbol: string
): boolean =>
  patterns === undefined ||
  A.some(patterns, (pattern) => matchesSymbolPattern({ pattern, symbol }));

const normalizeRepoFile = (file: string): string => {
  let out = Str.replaceAll("\\", "/")(file);
  while (Str.startsWith("./")(out)) out = Str.slice(2)(out);
  return out;
};

const isTsCoverageFile = (file: string): boolean =>
  /\.[cm]?[jt]sx?$/iu.test(file);

const isRustCoverageFile = (file: string): boolean =>
  /\.rs$/iu.test(file);

export interface LocatedExport {
  readonly export: CoverageDiscoveredExport;
  readonly col: number;
}

const byLocatedExport = Ord.combine(
  Ord.mapInput(Ord.String, (e: LocatedExport) => e.export.file),
  Ord.combine(
    Ord.mapInput(Ord.Number, (e: LocatedExport) => e.export.line),
    Ord.combine(
      Ord.mapInput(Ord.Number, (e: LocatedExport) => e.col),
      Ord.combine(
        Ord.mapInput(Ord.String, (e: LocatedExport) => e.export.symbol),
        Ord.mapInput(Ord.String, (e: LocatedExport) => e.export.kind)
      )
    )
  )
);

const byResult = Ord.combine(
  Ord.mapInput(Ord.String, (e: CoverageBoundaryResult) => e.boundary),
  Ord.combine(
    Ord.mapInput(Ord.String, (e: CoverageBoundaryResult) => e.file),
    Ord.combine(
      Ord.mapInput(Ord.Number, (e: CoverageBoundaryResult) => e.line),
      Ord.combine(
        Ord.mapInput(Ord.String, (e: CoverageBoundaryResult) => e.symbol),
        Ord.mapInput(Ord.String, (e: CoverageBoundaryResult) => e.kind)
      )
    )
  )
);

const byIssue = Ord.combine(
  Ord.mapInput(Ord.String, (e: CoverageIssue) => e.boundary),
  Ord.combine(
    Ord.mapInput(Ord.String, (e: CoverageIssue) => e.code),
    Ord.combine(
      Ord.mapInput(Ord.String, (e: CoverageIssue) => e.file ?? ""),
      Ord.combine(
        Ord.mapInput(Ord.Number, (e: CoverageIssue) => e.line ?? 0),
        Ord.combine(
          Ord.mapInput(Ord.String, (e: CoverageIssue) => e.symbol ?? ""),
          Ord.mapInput(Ord.String, (e: CoverageIssue) => e.message)
        )
      )
    )
  )
);

const dedupeExports = (
  items: ReadonlyArray<LocatedExport>
): ReadonlyArray<CoverageDiscoveredExport> => {
  const seen = new Set<string>();
  const out: Array<CoverageDiscoveredExport> = [];
  for (const item of A.sort(items, byLocatedExport)) {
    const exp = item.export;
    const key = `${exp.file}\0${String(exp.line)}\0${String(item.col)}\0${exp.symbol}\0${exp.kind}`;
    if (seen.has(key)) continue;
    seen.add(key);
    out.push(exp);
  }
  return out;
};

export interface EvaluateCoverageInput {
  readonly config: CoverageConfig;
  readonly configPath: string | null;
  readonly specsPath: string | null;
  readonly seamManifestPath: string | null;
  readonly files: ReadonlyMap<string, string>;
  readonly seams: ReadonlyArray<CoverageSeamRef>;
}

export const coverageSchemaOps = {
  byIssue,
  byLocatedExport,
  byResult,
  dedupeExports,
  hasForbiddenKey,
  isConfinedPath,
  isRec,
  isRustCoverageFile,
  isTsCoverageFile,
  isValidTextField,
  matchesAnySymbolPattern,
  matchesSymbolPattern,
  normalizeRepoFile,
};
