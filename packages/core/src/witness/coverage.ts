import { parse, type ParserOptions, type ParserPlugin } from "@babel/parser";
import * as A from "effect/Array";
import * as Num from "effect/Number";
import * as O from "effect/Option";
import * as Ord from "effect/Order";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";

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
type AstRec = Record<string, AstVal>;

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

export const decodeCoverageConfigUnknown = (
  raw: unknown
): R.Result<CoverageConfig, string> => {
  const polluted = hasForbiddenKey(raw);
  if (polluted !== undefined) return R.fail(polluted);
  const decoded = S.decodeUnknownResult(CoverageConfig)(raw, {
    onExcessProperty: "error",
  });
  if (R.isFailure(decoded)) return R.fail(decoded.failure.message);
  return R.succeed(decoded.success);
};

export const decodeCoverageConfigJson = (
  raw: string
): R.Result<CoverageConfig, string> =>
  R.flatMap(
    R.mapError(C.parseStrictJson(raw), (e) => e.message),
    decodeCoverageConfigUnknown
  );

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

export const matchesSymbolPattern = (input: {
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

export const isTsCoverageFile = (file: string): boolean =>
  /\.[cm]?[jt]sx?$/iu.test(file);

export const isRustCoverageFile = (file: string): boolean =>
  /\.rs$/iu.test(file);

interface LocatedExport {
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

const lineOf = (node: unknown): number => {
  if (!isRec(node)) return 1;
  const loc = node["loc"];
  if (!isRec(loc)) return 1;
  const start = loc["start"];
  if (!isRec(start)) return 1;
  const line = start["line"];
  return typeof line === "number" && Number.isInteger(line) && line >= 1
    ? line
    : 1;
};

const colOf = (node: unknown): number => {
  if (!isRec(node)) return 1;
  const loc = node["loc"];
  if (!isRec(loc)) return 1;
  const start = loc["start"];
  if (!isRec(start)) return 1;
  const column = start["column"];
  return typeof column === "number" && Number.isInteger(column) && column >= 0
    ? column + 1
    : 1;
};

const strField = (node: unknown, key: string): string | null => {
  if (!isRec(node)) return null;
  const val = node[key];
  return typeof val === "string" ? val : null;
};

const collectPatternBindings = (
  pattern: unknown,
  out: Array<{
    readonly name: string;
    readonly line: number;
    readonly col: number;
  }>
): void => {
  if (!isRec(pattern)) return;
  const type = strField(pattern, "type");
  if (type === "Identifier") {
    const name = strField(pattern, "name");
    if (name !== null)
      out.push({ name, line: lineOf(pattern), col: colOf(pattern) });
    return;
  }
  if (type === "AssignmentPattern") {
    collectPatternBindings(pattern["left"], out);
    return;
  }
  if (type === "RestElement") {
    collectPatternBindings(pattern["argument"], out);
    return;
  }
  if (type === "ArrayPattern") {
    const elems = pattern["elements"];
    if (A.isArray(elems)) {
      for (const el of elems) collectPatternBindings(el, out);
    }
    return;
  }
  if (type === "ObjectPattern") {
    const props = pattern["properties"];
    if (A.isArray(props)) {
      for (const prop of props) {
        if (!isRec(prop)) continue;
        const pType = strField(prop, "type");
        if (pType === "RestElement") {
          collectPatternBindings(prop["argument"], out);
        } else if (pType === "ObjectProperty") {
          collectPatternBindings(prop["value"], out);
        }
      }
    }
  }
};

const tsOptionsFor = (
  filename: string,
  decorators: ParserPlugin
): ParserOptions => {
  const lower = Str.toLowerCase(filename);
  const isTs = /\.[cm]?tsx?$/u.test(lower);
  const isJsx = Str.endsWith(".jsx")(lower) || Str.endsWith(".tsx")(lower);
  const isDts = /\.d\.[cm]?ts$/u.test(lower);
  const isCjs = Str.endsWith(".cjs")(lower) || Str.endsWith(".cts")(lower);
  const plugins: Array<ParserPlugin> = [decorators];
  if (isJsx) plugins.push("jsx");
  if (isTs) plugins.push(isDts ? ["typescript", { dts: true }] : "typescript");
  return {
    sourceType: isCjs ? "script" : "unambiguous",
    allowReturnOutsideFunction: false,
    allowAwaitOutsideFunction: false,
    errorRecovery: false,
    plugins,
  };
};

const parseBabelProgram = (
  filename: string,
  source: string
): R.Result<AstRec, string> => {
  const tryParse = (decorators: ParserPlugin) =>
    R.try({
      try: (): unknown => parse(source, tsOptionsFor(filename, decorators)),
      catch: (e) => (e instanceof Error ? e.message : String(e)),
    });
  const first = tryParse("decorators-legacy");
  if (R.isSuccess(first) && isRec(first.success))
    return R.succeed(first.success);
  const second = tryParse("decorators");
  if (R.isSuccess(second) && isRec(second.success))
    return R.succeed(second.success);
  return R.fail(
    `Parse error in ${filename}: ${R.isFailure(first) ? first.failure : "unexpected AST root"}`
  );
};

const exportNameOf = (node: unknown): string | null => {
  if (!isRec(node)) return null;
  const type = strField(node, "type");
  if (type === "Identifier") return strField(node, "name");
  if (type === "StringLiteral") return strField(node, "value");
  return null;
};

export const extractTsExports = (input: {
  readonly file: string;
  readonly source: string;
}): R.Result<ReadonlyArray<CoverageDiscoveredExport>, string> => {
  const file = normalizeRepoFile(input.file);
  const parsed = parseBabelProgram(file, input.source);
  if (R.isFailure(parsed)) return R.fail(parsed.failure);
  const program = parsed.success["program"];
  if (!isRec(program) || !A.isArray(program["body"]))
    return R.fail(`Parse error in ${file}: missing program body`);
  const found: Array<LocatedExport> = [];
  const push = (
    symbol: string,
    kind: CoverageExportKind,
    line: number,
    col: number
  ): void => {
    found.push({
      export: { file, symbol, kind, line, attributes: [] },
      col,
    });
  };
  const localTypeNames = new Set<string>();
  const localValueNames = new Set<string>();
  const recordDeclBindings = (decl: AstRec, isAmbientOrType: boolean): void => {
    const dType = strField(decl, "type");
    const target = (ambient: boolean) =>
      ambient ? localTypeNames : localValueNames;
    if (
      dType === "TSInterfaceDeclaration" ||
      dType === "TSTypeAliasDeclaration" ||
      dType === "TSDeclareFunction"
    ) {
      const name = exportNameOf(decl["id"]);
      if (name !== null) localTypeNames.add(name);
    } else if (
      dType === "FunctionDeclaration" ||
      dType === "ClassDeclaration" ||
      dType === "TSEnumDeclaration" ||
      dType === "TSModuleDeclaration"
    ) {
      const name = exportNameOf(decl["id"]);
      if (name !== null) target(isAmbientOrType).add(name);
    } else if (dType === "VariableDeclaration") {
      const decls = decl["declarations"];
      if (A.isArray(decls)) {
        const bindings: Array<{
          readonly name: string;
          readonly line: number;
          readonly col: number;
        }> = [];
        for (const d of decls) {
          if (isRec(d)) collectPatternBindings(d["id"], bindings);
        }
        for (const b of bindings) target(isAmbientOrType).add(b.name);
      }
    } else if (dType === "TSImportEqualsDeclaration") {
      const name = exportNameOf(decl["id"]);
      const isType = isAmbientOrType || strField(decl, "importKind") === "type";
      if (name !== null) target(isType).add(name);
    }
  };
  for (const stmt of program["body"]) {
    if (!isRec(stmt)) continue;
    const type = strField(stmt, "type");
    if (type === "ImportDeclaration") {
      const importIsType = strField(stmt, "importKind") === "type";
      const specs = stmt["specifiers"];
      if (A.isArray(specs)) {
        for (const spec of specs) {
          if (!isRec(spec)) continue;
          const name = exportNameOf(spec["local"]);
          if (name === null) continue;
          const specIsType =
            importIsType || strField(spec, "importKind") === "type";
          (specIsType ? localTypeNames : localValueNames).add(name);
        }
      }
    } else if (type === "ExportNamedDeclaration") {
      const decl = stmt["declaration"];
      if (isRec(decl)) {
        recordDeclBindings(
          decl,
          strField(stmt, "exportKind") === "type" || decl["declare"] === true
        );
      }
    } else {
      recordDeclBindings(stmt, stmt["declare"] === true);
    }
  }
  for (const stmt of program["body"]) {
    if (!isRec(stmt)) continue;
    const type = strField(stmt, "type");
    if (type === "ExportNamedDeclaration") {
      const exportKind = strField(stmt, "exportKind");
      const hasSource = stmt["source"] !== null && stmt["source"] !== undefined;
      const decl = stmt["declaration"];
      if (isRec(decl)) {
        const dType = strField(decl, "type");
        const dLine = lineOf(decl);
        const dCol = colOf(decl);
        const isDeclType = exportKind === "type" || decl["declare"] === true;
        if (dType === "FunctionDeclaration" || dType === "TSDeclareFunction") {
          const name = exportNameOf(decl["id"]);
          if (name !== null)
            push(name, isDeclType ? "ts_type" : "ts_function", dLine, dCol);
        } else if (dType === "ClassDeclaration") {
          const name = exportNameOf(decl["id"]);
          if (name !== null)
            push(name, isDeclType ? "ts_type" : "ts_class", dLine, dCol);
        } else if (dType === "VariableDeclaration") {
          const decls = decl["declarations"];
          if (A.isArray(decls)) {
            const bindings: Array<{
              readonly name: string;
              readonly line: number;
              readonly col: number;
            }> = [];
            for (const d of decls) {
              if (isRec(d)) collectPatternBindings(d["id"], bindings);
            }
            for (const b of bindings)
              push(b.name, isDeclType ? "ts_type" : "ts_const", b.line, b.col);
          }
        } else if (
          dType === "TSTypeAliasDeclaration" ||
          dType === "TSInterfaceDeclaration"
        ) {
          const name = exportNameOf(decl["id"]);
          if (name !== null) push(name, "ts_type", dLine, dCol);
        } else if (
          dType === "TSEnumDeclaration" ||
          dType === "TSModuleDeclaration"
        ) {
          const name = exportNameOf(decl["id"]);
          if (name !== null)
            push(name, isDeclType ? "ts_type" : "ts_const", dLine, dCol);
        } else if (dType === "TSImportEqualsDeclaration") {
          const name = exportNameOf(decl["id"]);
          const isImportType =
            isDeclType || strField(decl, "importKind") === "type";
          if (name !== null)
            push(name, isImportType ? "ts_type" : "ts_reexport", dLine, dCol);
        }
      }
      const specifiers = stmt["specifiers"];
      if (A.isArray(specifiers)) {
        for (const spec of specifiers) {
          if (!isRec(spec)) continue;
          const sType = strField(spec, "type");
          const specKind = strField(spec, "exportKind");
          const isType = exportKind === "type" || specKind === "type";
          if (sType === "ExportSpecifier") {
            const name = exportNameOf(spec["exported"]);
            const localName = exportNameOf(spec["local"]);
            const isLocalTypeOnly =
              !hasSource &&
              localName !== null &&
              localTypeNames.has(localName) &&
              !localValueNames.has(localName);
            if (name !== null)
              push(
                name,
                isType || isLocalTypeOnly ? "ts_type" : "ts_reexport",
                lineOf(spec),
                colOf(spec)
              );
          } else if (sType === "ExportNamespaceSpecifier") {
            const name = exportNameOf(spec["exported"]);
            if (name !== null)
              push(
                name,
                isType ? "ts_type" : "ts_reexport",
                lineOf(spec),
                colOf(spec)
              );
          } else if (sType === "ExportDefaultSpecifier") {
            const name = exportNameOf(spec["exported"]);
            if (name !== null)
              push(
                name,
                isType ? "ts_type" : "ts_default",
                lineOf(spec),
                colOf(spec)
              );
          }
        }
      }
    } else if (type === "ExportDefaultDeclaration") {
      const decl = stmt["declaration"];
      const dType = isRec(decl) ? strField(decl, "type") : null;
      const identName =
        dType === "Identifier" && isRec(decl) ? strField(decl, "name") : null;
      const name =
        identName ?? exportNameOf(isRec(decl) ? decl["id"] : null) ?? "default";
      const isTypeDefault =
        dType === "TSInterfaceDeclaration" ||
        (identName !== null &&
          localTypeNames.has(identName) &&
          !localValueNames.has(identName));
      push(
        name,
        isTypeDefault ? "ts_type" : "ts_default",
        lineOf(stmt),
        colOf(stmt)
      );
    } else if (type === "ExportAllDeclaration") {
      const isType = strField(stmt, "exportKind") === "type";
      const name = exportNameOf(stmt["exported"]) ?? "*";
      push(name, isType ? "ts_type" : "ts_reexport", lineOf(stmt), colOf(stmt));
    }
  }
  return R.succeed(dedupeExports(found));
};

type RustToken =
  | {
      readonly kind: "ident";
      readonly value: string;
      readonly line: number;
      readonly col: number;
      readonly raw: boolean;
    }
  | {
      readonly kind: "string";
      readonly value: string;
      readonly line: number;
      readonly col: number;
    }
  | {
      readonly kind: "punct";
      readonly value: string;
      readonly line: number;
      readonly col: number;
    }
  | {
      readonly kind: "lifetime";
      readonly value: string;
      readonly line: number;
      readonly col: number;
    }
  | {
      readonly kind: "number";
      readonly value: string;
      readonly line: number;
      readonly col: number;
    };

const isUpper = Num.between({ minimum: 0x41, maximum: 0x5a });
const isLower = Num.between({ minimum: 0x61, maximum: 0x7a });
const isDigit = Num.between({ minimum: 0x30, maximum: 0x39 });

const RUST_IDENT_START_RE = /^[\p{XID_Start}_]$/u;
const RUST_IDENT_CONT_RE = /^\p{XID_Continue}$/u;

const codePointAt = (source: string, index: number): number =>
  O.getOrElse(Str.codePointAt(index)(source), () => -1);

const codePointWidth = (cp: number): number => (cp > 0xffff ? 2 : 1);

const isRustIdentStart = (cp: number): boolean => {
  if (cp < 0) return false;
  if (cp < 0x80) return isUpper(cp) || isLower(cp) || cp === 0x5f;
  return RUST_IDENT_START_RE.test(String.fromCodePoint(cp));
};

const isRustIdentCont = (cp: number): boolean => {
  if (cp < 0) return false;
  if (cp < 0x80)
    return isUpper(cp) || isLower(cp) || isDigit(cp) || cp === 0x5f;
  return RUST_IDENT_CONT_RE.test(String.fromCodePoint(cp));
};

const expectedOpenDelimiter = (close: string): string | undefined => {
  if (close === ")") return "(";
  if (close === "]") return "[";
  if (close === "}") return "{";
  return undefined;
};

const checkBalancedDelimiters = (
  file: string,
  tokens: ReadonlyArray<RustToken>
): R.Result<void, string> => {
  const stack: Array<{ readonly open: string; readonly line: number }> = [];
  for (const tok of tokens) {
    if (tok.kind !== "punct") continue;
    if (tok.value === "(" || tok.value === "[" || tok.value === "{") {
      stack.push({ open: tok.value, line: tok.line });
      continue;
    }
    const expected = expectedOpenDelimiter(tok.value);
    if (expected === undefined) continue;
    const top = stack.pop();
    if (top === undefined || top.open !== expected)
      return R.fail(
        `Lex error in ${file}:${String(tok.line)}: unmatched delimiter "${tok.value}"`
      );
  }
  const unclosed = stack.pop();
  if (unclosed !== undefined)
    return R.fail(
      `Lex error in ${file}:${String(unclosed.line)}: unclosed delimiter "${unclosed.open}"`
    );
  return R.succeed(undefined);
};

const lexRust = (
  file: string,
  source: string
): R.Result<ReadonlyArray<RustToken>, string> => {
  const tokens: Array<RustToken> = [];
  const len = source.length;
  let pos = 0;
  let line = 1;
  let col = 1;

  const advance = (): number => {
    const cp = codePointAt(source, pos);
    pos += codePointWidth(cp);
    if (cp === 0x0a) {
      line += 1;
      col = 1;
    } else {
      col += 1;
    }
    return cp;
  };

  const peek = (offset = 0): number =>
    pos + offset < len ? codePointAt(source, pos + offset) : -1;

  const skipLineComment = (): void => {
    advance();
    advance();
    while (pos < len) {
      const ch = advance();
      if (ch === 0x0a) break;
    }
  };

  const skipBlockComment = (): R.Result<void, string> => {
    const startLine = line;
    advance();
    advance();
    let depth = 1;
    while (pos < len && depth > 0) {
      const ch = peek(0);
      const nx = peek(1);
      if (ch === 0x2f && nx === 0x2a) {
        advance();
        advance();
        depth += 1;
      } else if (ch === 0x2a && nx === 0x2f) {
        advance();
        advance();
        depth -= 1;
      } else {
        advance();
      }
    }
    if (depth !== 0)
      return R.fail(
        `Lex error in ${file}:${String(startLine)}: unterminated block comment`
      );
    return R.succeed(undefined);
  };

  const readNormalString = (startLine: number): R.Result<string, string> => {
    advance();
    let out = "";
    while (pos < len) {
      const ch = advance();
      if (ch === 0x5c) {
        if (pos >= len)
          return R.fail(
            `Lex error in ${file}:${String(startLine)}: unterminated string escape`
          );
        const esc = advance();
        out += String.fromCodePoint(esc);
        continue;
      }
      if (ch === 0x22) return R.succeed(out);
      out += String.fromCodePoint(ch);
    }
    return R.fail(
      `Lex error in ${file}:${String(startLine)}: unterminated string literal`
    );
  };

  const tryRawString = (): R.Result<RustToken | null, string> => {
    const startPos = pos;
    const startLine = line;
    const startCol = col;
    const c0 = peek(0);
    let offset = 0;
    if (c0 === 0x62 || c0 === 0x63) offset = 1;
    if (peek(offset) !== 0x72) return R.succeed(null);
    offset += 1;
    let hashes = 0;
    while (peek(offset) === 0x23) {
      hashes += 1;
      offset += 1;
    }
    if (peek(offset) !== 0x22) return R.succeed(null);
    while (pos < startPos + offset + 1) advance();
    const contentStart = pos;
    while (pos < len) {
      const ch = advance();
      if (ch === 0x22) {
        let matched = 0;
        while (matched < hashes && peek(matched) === 0x23) matched += 1;
        if (matched === hashes) {
          const value = Str.slice(contentStart, pos - 1)(source);
          for (let h = 0; h < hashes; h += 1) advance();
          return R.succeed({
            kind: "string",
            value,
            line: startLine,
            col: startCol,
          });
        }
      }
    }
    return R.fail(
      `Lex error in ${file}:${String(startLine)}: unterminated raw string literal`
    );
  };

  const readCharOrLifetime = (): R.Result<RustToken, string> => {
    const startLine = line;
    const startCol = col;
    advance();
    if (pos >= len)
      return R.fail(
        `Lex error in ${file}:${String(startLine)}: unterminated character or lifetime literal`
      );
    const first = peek(0);
    if (first === 0x5c) {
      advance();
      if (pos >= len)
        return R.fail(
          `Lex error in ${file}:${String(startLine)}: unterminated char escape`
        );
      const esc = advance();
      if (esc === 0x78) {
        for (let i = 0; i < 2 && pos < len && peek(0) !== 0x27; i += 1)
          advance();
      } else if (esc === 0x75 && peek(0) === 0x7b) {
        while (pos < len && peek(0) !== 0x7d) advance();
        if (pos < len) advance();
      }
      if (peek(0) !== 0x27)
        return R.fail(
          `Lex error in ${file}:${String(startLine)}: unterminated char literal`
        );
      advance();
      return R.succeed({
        kind: "string",
        value: "",
        line: startLine,
        col: startCol,
      });
    }
    if (isRustIdentStart(first)) {
      const identStart = pos;
      const firstEnd = identStart + codePointWidth(first);
      advance();
      while (pos < len && isRustIdentCont(peek(0))) advance();
      if (pos === firstEnd && peek(0) === 0x27) {
        const value = Str.slice(identStart, pos)(source);
        advance();
        return R.succeed({
          kind: "string",
          value,
          line: startLine,
          col: startCol,
        });
      }
      const value = Str.slice(identStart, pos)(source);
      return R.succeed({
        kind: "lifetime",
        value,
        line: startLine,
        col: startCol,
      });
    }
    const ch = advance();
    if (peek(0) !== 0x27)
      return R.fail(
        `Lex error in ${file}:${String(startLine)}: unterminated char literal`
      );
    advance();
    return R.succeed({
      kind: "string",
      value: String.fromCodePoint(ch),
      line: startLine,
      col: startCol,
    });
  };

  while (pos < len) {
    const ch = peek(0);
    if (ch === 0x20 || ch === 0x09 || ch === 0x0d || ch === 0x0a) {
      advance();
      continue;
    }
    if (ch === 0x2f && peek(1) === 0x2f) {
      skipLineComment();
      continue;
    }
    if (ch === 0x2f && peek(1) === 0x2a) {
      const res = skipBlockComment();
      if (R.isFailure(res)) return R.fail(res.failure);
      continue;
    }
    const rawStr = tryRawString();
    if (R.isFailure(rawStr)) return R.fail(rawStr.failure);
    if (rawStr.success !== null) {
      tokens.push(rawStr.success);
      continue;
    }
    if (ch === 0x22) {
      const startLine = line;
      const startCol = col;
      const strRes = readNormalString(startLine);
      if (R.isFailure(strRes)) return R.fail(strRes.failure);
      tokens.push({
        kind: "string",
        value: strRes.success,
        line: startLine,
        col: startCol,
      });
      continue;
    }
    if ((ch === 0x62 || ch === 0x63) && peek(1) === 0x22) {
      const startLine = line;
      const startCol = col;
      advance();
      const strRes = readNormalString(startLine);
      if (R.isFailure(strRes)) return R.fail(strRes.failure);
      tokens.push({
        kind: "string",
        value: strRes.success,
        line: startLine,
        col: startCol,
      });
      continue;
    }
    if (ch === 0x62 && peek(1) === 0x27) {
      advance();
      const chRes = readCharOrLifetime();
      if (R.isFailure(chRes)) return R.fail(chRes.failure);
      tokens.push(chRes.success);
      continue;
    }
    if (ch === 0x27) {
      const chRes = readCharOrLifetime();
      if (R.isFailure(chRes)) return R.fail(chRes.failure);
      tokens.push(chRes.success);
      continue;
    }
    if (ch === 0x72 && peek(1) === 0x23 && isRustIdentStart(peek(2))) {
      const startLine = line;
      const startCol = col;
      advance();
      advance();
      const start = pos;
      while (pos < len && isRustIdentCont(peek(0))) advance();
      tokens.push({
        kind: "ident",
        value: Str.slice(start, pos)(source),
        line: startLine,
        col: startCol,
        raw: true,
      });
      continue;
    }
    if (isRustIdentStart(ch)) {
      const startLine = line;
      const startCol = col;
      const start = pos;
      while (pos < len && isRustIdentCont(peek(0))) advance();
      tokens.push({
        kind: "ident",
        value: Str.slice(start, pos)(source),
        line: startLine,
        col: startCol,
        raw: false,
      });
      continue;
    }
    if (ch === 0x3a && peek(1) === 0x3a) {
      tokens.push({ kind: "punct", value: "::", line, col });
      advance();
      advance();
      continue;
    }
    const nextCh = peek(1);
    if (
      (ch === 0x2d && nextCh === 0x3e) ||
      (ch === 0x3d && nextCh === 0x3e) ||
      (ch === 0x3c && nextCh === 0x3d) ||
      (ch === 0x3e && nextCh === 0x3d) ||
      (ch === 0x3d && nextCh === 0x3d) ||
      (ch === 0x21 && nextCh === 0x3d) ||
      (ch === 0x26 && nextCh === 0x26) ||
      (ch === 0x7c && nextCh === 0x7c)
    ) {
      tokens.push({
        kind: "punct",
        value: String.fromCodePoint(ch, nextCh),
        line,
        col,
      });
      advance();
      advance();
      continue;
    }
    if (isDigit(ch)) {
      const startLine = line;
      const startCol = col;
      const start = pos;
      while (pos < len) {
        const cur = peek(0);
        if (isDigit(cur) || isUpper(cur) || isLower(cur) || cur === 0x5f) {
          advance();
        } else {
          break;
        }
      }
      tokens.push({
        kind: "number",
        value: Str.slice(start, pos)(source),
        line: startLine,
        col: startCol,
      });
      continue;
    }
    if (
      ch === 0x23 ||
      ch === 0x21 ||
      ch === 0x28 ||
      ch === 0x29 ||
      ch === 0x5b ||
      ch === 0x5d ||
      ch === 0x7b ||
      ch === 0x7d ||
      ch === 0x3b ||
      ch === 0x3a ||
      ch === 0x2c ||
      ch === 0x3d ||
      ch === 0x2a ||
      ch === 0x3c ||
      ch === 0x3e ||
      ch === 0x2b ||
      ch === 0x2d ||
      ch === 0x2f ||
      ch === 0x25 ||
      ch === 0x26 ||
      ch === 0x7c ||
      ch === 0x5e ||
      ch === 0x7e ||
      ch === 0x2e ||
      ch === 0x3f ||
      ch === 0x40
    ) {
      tokens.push({
        kind: "punct",
        value: String.fromCodePoint(ch),
        line,
        col,
      });
      advance();
      continue;
    }
    advance();
  }
  const balanced = checkBalancedDelimiters(file, tokens);
  if (R.isFailure(balanced)) return R.fail(balanced.failure);
  return R.succeed(tokens);
};

const isPunct = (tok: RustToken | undefined, val: string): boolean =>
  tok !== undefined && tok.kind === "punct" && tok.value === val;

const isIdent = (tok: RustToken | undefined, val?: string): boolean =>
  tok !== undefined &&
  tok.kind === "ident" &&
  !tok.raw &&
  (val === undefined || tok.value === val);

const skipBalanced = (
  tokens: ReadonlyArray<RustToken>,
  start: number,
  open: string,
  close: string
): number => {
  let depth = 0;
  let i = start;
  while (i < tokens.length) {
    if (isPunct(tokens[i], open)) depth += 1;
    else if (isPunct(tokens[i], close)) {
      depth -= 1;
      if (depth === 0) return i + 1;
    }
    i += 1;
  }
  return -1;
};

interface RustAttrSummary {
  readonly wasmBindgen: boolean;
  readonly noMangle: boolean;
  readonly cfgTest: boolean;
}

const isCfgTestTokens = (inner: ReadonlyArray<RustToken>): boolean => {
  if (inner.length === 0) return false;
  if (!isIdent(inner[0], "cfg")) return false;
  if (!isPunct(inner[1], "(")) return false;
  if (inner.length === 4 && isIdent(inner[2], "test") && isPunct(inner[3], ")"))
    return true;
  if (isIdent(inner[2], "all") && isPunct(inner[3], "(")) {
    let depth = 0;
    for (let i = 3; i < inner.length; i += 1) {
      if (isPunct(inner[i], "(")) depth += 1;
      else if (isPunct(inner[i], ")")) {
        depth -= 1;
        if (depth === 0) break;
      } else if (depth === 1 && isIdent(inner[i], "test")) {
        return true;
      }
    }
  }
  return false;
};

const isWasmBindgenAttr = (inner: ReadonlyArray<RustToken>): boolean =>
  isIdent(inner[0], "wasm_bindgen");

const isNoMangleAttr = (inner: ReadonlyArray<RustToken>): boolean =>
  isIdent(inner[0], "no_mangle") ||
  (isIdent(inner[0], "unsafe") &&
    isPunct(inner[1], "(") &&
    isIdent(inner[2], "no_mangle") &&
    isPunct(inner[3], ")"));

interface RustUseTarget {
  readonly name: string;
  readonly line: number;
  readonly col: number;
}

const parseUseTargets = (
  tokens: ReadonlyArray<RustToken>,
  start: number
): ReadonlyArray<RustUseTarget> => {
  const out: Array<RustUseTarget> = [];
  const walkGroup = (
    idx: number,
    end: number,
    parent: string | undefined
  ): void => {
    let i = idx;
    while (i < end) {
      if (isPunct(tokens[i], ",")) {
        i += 1;
        continue;
      }
      let j = i;
      let depth = 0;
      while (j < end) {
        if (isPunct(tokens[j], "{")) depth += 1;
        else if (isPunct(tokens[j], "}")) depth -= 1;
        else if (isPunct(tokens[j], ",") && depth === 0) break;
        j += 1;
      }
      walkItem(i, j, parent);
      i = j + 1;
    }
  };
  const walkItem = (
    idx: number,
    end: number,
    parent: string | undefined
  ): void => {
    let i = idx;
    let lastSegment = parent;
    while (i < end) {
      const tok = tokens[i];
      if (tok?.kind === "ident" && !isIdent(tok, "as")) {
        lastSegment = tok.value;
      }
      if (isPunct(tok, "{")) {
        const closeIdx = skipBalanced(tokens, i, "{", "}");
        if (closeIdx > i && closeIdx - 1 <= end) {
          walkGroup(i + 1, closeIdx - 1, lastSegment);
        }
        return;
      }
      if (isIdent(tok, "as") && i + 1 < end) {
        const alias = tokens[i + 1];
        if (alias?.kind === "ident" && alias.value !== "_")
          out.push({ name: alias.value, line: alias.line, col: alias.col });
        return;
      }
      i += 1;
    }
    const last = tokens[end - 1];
    if (last === undefined) return;
    if (last.kind === "ident") {
      if (last.value === "self" && !last.raw) {
        if (
          parent !== undefined &&
          parent !== "self" &&
          parent !== "super" &&
          parent !== "crate"
        ) {
          out.push({ name: parent, line: last.line, col: last.col });
        }
      } else {
        out.push({ name: last.value, line: last.line, col: last.col });
      }
    } else if (isPunct(last, "*")) {
      out.push({ name: "*", line: last.line, col: last.col });
    }
  };
  let end = start;
  while (end < tokens.length && !isPunct(tokens[end], ";")) end += 1;
  walkItem(start, end, undefined);
  return out;
};

const stepHeaderDelim = (
  stack: Array<string>,
  tok: RustToken | undefined
): void => {
  const top = stack[stack.length - 1];
  if (isPunct(tok, "{")) stack.push("{");
  else if (isPunct(tok, "}")) {
    if (top === "{") stack.pop();
  } else if (isPunct(tok, "(")) stack.push("(");
  else if (isPunct(tok, ")")) {
    if (top === "(") stack.pop();
  } else if (isPunct(tok, "[")) stack.push("[");
  else if (isPunct(tok, "]")) {
    if (top === "[") stack.pop();
  } else if (isPunct(tok, "<") && top !== "{") {
    stack.push("<");
  } else if (isPunct(tok, ">") && top === "<") {
    stack.pop();
  }
};

const findImplBodyOpen = (
  tokens: ReadonlyArray<RustToken>,
  start: number
): number => {
  const delimStack: Array<string> = [];
  for (let k = start; k < tokens.length; k += 1) {
    const tok = tokens[k];
    if (delimStack.length === 0) {
      if (isPunct(tok, "{")) return k;
      if (isPunct(tok, ";")) return -1;
    }
    stepHeaderDelim(delimStack, tok);
  }
  return -1;
};

const skipLeadingImplGenerics = (
  tokens: ReadonlyArray<RustToken>,
  start: number,
  end: number
): number => {
  let idx = start;
  if (isPunct(tokens[idx], "<")) {
    const delimStack: Array<string> = [];
    while (idx < end) {
      stepHeaderDelim(delimStack, tokens[idx]);
      idx += 1;
      if (delimStack.length === 0) break;
    }
  }
  return idx;
};

const tokenText = (tok: RustToken): string => {
  if (tok.kind === "lifetime") return `'${tok.value}`;
  if (tok.kind === "ident") return tok.raw ? `r#${tok.value}` : tok.value;
  if (tok.kind === "string") return `"${tok.value}"`;
  return tok.value;
};

const isWordLikeToken = (tok: RustToken): boolean =>
  tok.kind === "ident" ||
  tok.kind === "number" ||
  tok.kind === "lifetime" ||
  tok.kind === "string";

const needsTokenSpace = (prev: RustToken, cur: RustToken): boolean =>
  isWordLikeToken(prev) && isWordLikeToken(cur);

const formatRustTokens = (
  tokens: ReadonlyArray<RustToken>,
  start: number,
  end: number
): string => {
  let out = "";
  let prev: RustToken | undefined;
  for (let idx = start; idx < end; idx += 1) {
    const tok = tokens[idx];
    if (tok === undefined) continue;
    if (prev !== undefined && needsTokenSpace(prev, tok)) out += " ";
    out += tokenText(tok);
    prev = tok;
  }
  return out;
};

const resolveImplPath = (
  modParts: ReadonlyArray<string>,
  rawPath: string
): string => {
  if (Str.startsWith("crate::")(rawPath)) return Str.slice(7)(rawPath);
  const mods = [...modParts];
  let rest = rawPath;
  while (Str.startsWith("super::")(rest) || Str.startsWith("self::")(rest)) {
    if (Str.startsWith("super::")(rest)) {
      rest = Str.slice(7)(rest);
      if (mods.length > 0) mods.pop();
    } else {
      rest = Str.slice(6)(rest);
    }
  }
  return mods.length === 0 ? rest : `${A.join(mods, "::")}::${rest}`;
};

const extractImplTarget = (
  tokens: ReadonlyArray<RustToken>,
  start: number,
  end: number,
  modParts: ReadonlyArray<string>
): string | null => {
  const delimStack: Array<string> = [];
  let forIdx = -1;
  let headerEnd = end;
  for (let idx = start; idx < end; idx += 1) {
    const tok = tokens[idx];
    if (delimStack.length === 0) {
      if (forIdx < 0 && isIdent(tok, "for")) {
        forIdx = idx;
        continue;
      }
      if (isIdent(tok, "where")) {
        headerEnd = idx;
        break;
      }
    }
    stepHeaderDelim(delimStack, tok);
  }
  if (forIdx >= 0) {
    const traitStart = skipLeadingImplGenerics(tokens, start, forIdx);
    const traitText = formatRustTokens(tokens, traitStart, forIdx);
    const targetText = formatRustTokens(tokens, forIdx + 1, headerEnd);
    if (targetText.length === 0) return null;
    const resolvedTarget = resolveImplPath(modParts, targetText);
    if (traitText.length === 0) return resolvedTarget;
    const resolvedTrait =
      Str.startsWith("crate::")(traitText) ||
      Str.startsWith("super::")(traitText) ||
      Str.startsWith("self::")(traitText)
        ? resolveImplPath(modParts, traitText)
        : traitText;
    return `<${resolvedTarget} as ${resolvedTrait}>`;
  }
  const targetStart = skipLeadingImplGenerics(tokens, start, headerEnd);
  const targetText = formatRustTokens(tokens, targetStart, headerEnd);
  if (targetText.length === 0) return null;
  return resolveImplPath(modParts, targetText);
};

type RustBlockFrame =
  | {
      readonly kind: "mod";
      readonly name: string | null;
      readonly visible: boolean;
    }
  | {
      readonly kind: "impl" | "wasm_impl";
      readonly target: string | null;
      readonly visible: boolean;
    }
  | {
      readonly kind: "skip";
      readonly visible: false;
    };

const currentModParts = (
  stack: ReadonlyArray<RustBlockFrame>
): ReadonlyArray<string> => {
  const parts: Array<string> = [];
  for (const frame of stack) {
    if (frame.kind === "mod" && frame.name !== null) parts.push(frame.name);
  }
  return parts;
};

const qualifyRustSymbol = (
  stack: ReadonlyArray<RustBlockFrame>,
  leaf: string
): string => {
  for (let i = stack.length - 1; i >= 0; i -= 1) {
    const frame = stack[i];
    if (frame?.kind === "impl" || frame?.kind === "wasm_impl") {
      return frame.target !== null ? `${frame.target}::${leaf}` : leaf;
    }
  }
  const parts = currentModParts(stack);
  return parts.length === 0 ? leaf : `${A.join(parts, "::")}::${leaf}`;
};

export const extractRustExports = (input: {
  readonly file: string;
  readonly source: string;
}): R.Result<ReadonlyArray<CoverageDiscoveredExport>, string> => {
  const file = normalizeRepoFile(input.file);
  const lexed = lexRust(file, input.source);
  if (R.isFailure(lexed)) return R.fail(lexed.failure);
  const tokens = lexed.success;
  const found: Array<LocatedExport> = [];
  const stack: Array<RustBlockFrame> = [
    { kind: "mod", name: null, visible: true },
  ];
  let attrs: RustAttrSummary = {
    wasmBindgen: false,
    noMangle: false,
    cfgTest: false,
  };
  const resetAttrs = (): void => {
    attrs = { wasmBindgen: false, noMangle: false, cfgTest: false };
  };
  const currentFrame = (): RustBlockFrame =>
    stack[stack.length - 1] ?? { kind: "mod", name: null, visible: true };
  const inScannable = (): boolean => currentFrame().kind !== "skip";
  const record = (
    leaf: string,
    baseKind: CoverageExportKind,
    line: number,
    col: number,
    curAttrs: RustAttrSummary,
    effectiveExternalPub: boolean,
    isExternalPub: boolean
  ): void => {
    const tagList: Array<string> = [];
    const inWasmImpl = currentFrame().kind === "wasm_impl" && isExternalPub;
    if (curAttrs.wasmBindgen || inWasmImpl) tagList.push("wasm_bindgen");
    if (curAttrs.noMangle) tagList.push("no_mangle");
    let kind: CoverageExportKind = baseKind;
    if (!effectiveExternalPub) {
      if (tagList.includes("wasm_bindgen")) kind = "rust_wasm_bindgen";
      else if (tagList.includes("no_mangle")) kind = "rust_no_mangle";
    }
    found.push({
      export: {
        file,
        symbol: qualifyRustSymbol(stack, leaf),
        kind,
        line,
        attributes: tagList,
      },
      col,
    });
  };

  let i = 0;
  let atStmtStart = true;

  while (i < tokens.length) {
    const tok = tokens[i];
    if (tok === undefined) break;

    if (isPunct(tok, "}")) {
      if (stack.length > 1) stack.pop();
      resetAttrs();
      atStmtStart = true;
      i += 1;
      continue;
    }

    if (isPunct(tok, ";")) {
      resetAttrs();
      atStmtStart = true;
      i += 1;
      continue;
    }

    if (isPunct(tok, "{")) {
      stack.push({ kind: "skip", visible: false });
      resetAttrs();
      atStmtStart = true;
      i += 1;
      continue;
    }

    if (!inScannable()) {
      i += 1;
      continue;
    }

    if (atStmtStart && isPunct(tok, "#")) {
      const isInner = isPunct(tokens[i + 1], "!");
      const bracketIdx = isInner ? i + 2 : i + 1;
      if (isPunct(tokens[bracketIdx], "[")) {
        const end = skipBalanced(tokens, bracketIdx, "[", "]");
        if (end < 0)
          return R.fail(
            `Lex error in ${file}:${String(tok.line)}: unterminated attribute`
          );
        const inner = tokens.slice(bracketIdx + 1, end - 1);
        if (!isInner) {
          attrs = {
            wasmBindgen: attrs.wasmBindgen || isWasmBindgenAttr(inner),
            noMangle: attrs.noMangle || isNoMangleAttr(inner),
            cfgTest: attrs.cfgTest || isCfgTestTokens(inner),
          };
        }
        i = end;
        continue;
      }
    }

    if (!atStmtStart) {
      i += 1;
      continue;
    }

    const curAttrs = attrs;
    let j = i;
    let isExternalPub = false;
    let isRestrictedPub = false;

    if (isIdent(tokens[j], "pub")) {
      if (isPunct(tokens[j + 1], "(")) {
        const end = skipBalanced(tokens, j + 1, "(", ")");
        if (end < 0)
          return R.fail(
            `Lex error in ${file}:${String(tokens[j]?.line ?? 1)}: unterminated pub(...) modifier`
          );
        isRestrictedPub = true;
        j = end;
      } else {
        isExternalPub = true;
        j += 1;
      }
    }

    while (j < tokens.length) {
      if (
        isIdent(tokens[j], "async") ||
        isIdent(tokens[j], "unsafe") ||
        isIdent(tokens[j], "default")
      ) {
        j += 1;
        continue;
      }
      if (
        isIdent(tokens[j], "const") &&
        (isIdent(tokens[j + 1], "fn") ||
          isIdent(tokens[j + 1], "unsafe") ||
          isIdent(tokens[j + 1], "extern"))
      ) {
        j += 1;
        continue;
      }
      if (isIdent(tokens[j], "extern")) {
        j += 1;
        if (tokens[j]?.kind === "string") j += 1;
        continue;
      }
      break;
    }

    const kw = tokens[j];
    const parentVisible = currentFrame().visible;
    const effectiveExternalPub = isExternalPub && parentVisible;
    const inWasmImpl = currentFrame().kind === "wasm_impl" && isExternalPub;
    const shouldExport =
      (effectiveExternalPub ||
        curAttrs.wasmBindgen ||
        curAttrs.noMangle ||
        inWasmImpl) &&
      !curAttrs.cfgTest;

    if (isIdent(kw, "mod")) {
      const nameTok = tokens[j + 1];
      let k = j + 2;
      while (
        k < tokens.length &&
        !isPunct(tokens[k], "{") &&
        !isPunct(tokens[k], ";")
      )
        k += 1;
      if (isPunct(tokens[k], "{")) {
        const modName = nameTok?.kind === "ident" ? nameTok.value : null;
        if (curAttrs.cfgTest) {
          stack.push({ kind: "skip", visible: false });
        } else {
          stack.push({
            kind: "mod",
            name: modName,
            visible: parentVisible && isExternalPub,
          });
        }
        resetAttrs();
        atStmtStart = true;
        i = k + 1;
        continue;
      }
      if (nameTok !== undefined) {
        resetAttrs();
        atStmtStart = true;
        i = isPunct(tokens[k], ";") ? k + 1 : k;
        continue;
      }
    }

    if (isIdent(kw, "impl")) {
      const k = findImplBodyOpen(tokens, j + 1);
      if (k >= 0) {
        if (curAttrs.cfgTest) {
          stack.push({ kind: "skip", visible: false });
        } else {
          stack.push({
            kind: curAttrs.wasmBindgen ? "wasm_impl" : "impl",
            target: extractImplTarget(tokens, j + 1, k, currentModParts(stack)),
            visible: true,
          });
        }
        resetAttrs();
        atStmtStart = true;
        i = k + 1;
        continue;
      }
    }

    if (isIdent(kw, "fn")) {
      const nameTok = tokens[j + 1];
      if (shouldExport && nameTok?.kind === "ident") {
        record(
          nameTok.value,
          "rust_pub_fn",
          nameTok.line,
          nameTok.col,
          curAttrs,
          effectiveExternalPub,
          isExternalPub
        );
      }
      resetAttrs();
      atStmtStart = false;
      i = j + 1;
      continue;
    }

    if (isIdent(kw, "const")) {
      const nameTok = tokens[j + 1];
      if (shouldExport && nameTok?.kind === "ident" && nameTok.value !== "_") {
        record(
          nameTok.value,
          "rust_pub_const",
          nameTok.line,
          nameTok.col,
          curAttrs,
          effectiveExternalPub,
          isExternalPub
        );
      }
      resetAttrs();
      atStmtStart = false;
      i = j + 1;
      continue;
    }

    if (isIdent(kw, "static")) {
      const next = tokens[j + 1];
      const nameTok = isIdent(next, "mut") ? tokens[j + 2] : next;
      if (shouldExport && nameTok?.kind === "ident" && nameTok.value !== "_") {
        record(
          nameTok.value,
          "rust_pub_static",
          nameTok.line,
          nameTok.col,
          curAttrs,
          effectiveExternalPub,
          isExternalPub
        );
      }
      resetAttrs();
      atStmtStart = false;
      i = j + 1;
      continue;
    }

    if (
      isIdent(kw, "struct") ||
      isIdent(kw, "enum") ||
      isIdent(kw, "trait") ||
      isIdent(kw, "type")
    ) {
      const nameTok = tokens[j + 1];
      if (
        shouldExport &&
        nameTok?.kind === "ident" &&
        currentFrame().kind === "mod"
      ) {
        let baseKind: CoverageExportKind = "rust_pub_type";
        if (isIdent(kw, "struct")) baseKind = "rust_pub_struct";
        else if (isIdent(kw, "enum")) baseKind = "rust_pub_enum";
        else if (isIdent(kw, "trait")) baseKind = "rust_pub_trait";
        record(
          nameTok.value,
          baseKind,
          nameTok.line,
          nameTok.col,
          curAttrs,
          effectiveExternalPub,
          isExternalPub
        );
      }
      resetAttrs();
      atStmtStart = false;
      i = j + 1;
      continue;
    }

    if (isIdent(kw, "use")) {
      if (
        effectiveExternalPub &&
        !isRestrictedPub &&
        !curAttrs.cfgTest &&
        currentFrame().kind === "mod"
      ) {
        const targets = parseUseTargets(tokens, j + 1);
        for (const t of targets) {
          record(t.name, "rust_pub_use", t.line, t.col, curAttrs, true, true);
        }
      }
      resetAttrs();
      atStmtStart = false;
      i = j + 1;
      continue;
    }

    resetAttrs();
    atStmtStart = false;
    i += 1;
  }
  return R.succeed(dedupeExports(found));
};

export const extractExportsForFile = (input: {
  readonly file: string;
  readonly source: string;
}): R.Result<ReadonlyArray<CoverageDiscoveredExport>, string> => {
  if (isTsCoverageFile(input.file)) return extractTsExports(input);
  if (isRustCoverageFile(input.file)) return extractRustExports(input);
  return R.fail(`Unsupported boundary source file type: ${input.file}`);
};

const matchesExportKinds = (
  allowed: ReadonlySet<CoverageExportKind>,
  exp: CoverageDiscoveredExport
): boolean =>
  allowed.has(exp.kind) ||
  (allowed.has("rust_wasm_bindgen") &&
    exp.attributes.includes("wasm_bindgen")) ||
  (allowed.has("rust_no_mangle") && exp.attributes.includes("no_mangle"));

export const extractSeamsFromSpecsJson = (
  raw: string
): R.Result<ReadonlyArray<CoverageSeamRef>, string> => {
  const parsed = C.parseStrictJson(raw);
  if (R.isFailure(parsed))
    return R.fail(`Invalid specs.json: ${parsed.failure.message}`);
  const polluted = hasForbiddenKey(parsed.success);
  if (polluted !== undefined) return R.fail(`Invalid specs.json: ${polluted}`);
  const root = parsed.success;
  if (!isRec(root)) return R.fail("Invalid specs.json: expected JSON object");
  const out: Array<CoverageSeamRef> = [];
  const readSection = (
    sectionName: "mbt" | "specs",
    kind: "mbt" | "formal-spec"
  ): R.Result<void, string> => {
    const section = root[sectionName];
    if (section === undefined) return R.succeed(undefined);
    if (!isRec(section))
      return R.fail(`Invalid specs.json: ${sectionName} must be an object`);
    for (const [key, entry] of Rec.toEntries(section)) {
      if (!isValidTextField(key))
        return R.fail(
          `Invalid specs.json: ${sectionName} key must be non-blank without NUL`
        );
      if (!isRec(entry))
        return R.fail(
          `Invalid specs.json: ${sectionName} entry "${key}" must be an object`
        );
      const covers = entry["covers"];
      if (!A.isArray(covers))
        return R.fail(
          `Invalid specs.json: ${sectionName} entry "${key}" must declare covers array`
        );
      for (let idx = 0; idx < covers.length; idx += 1) {
        const file = covers[idx];
        if (!isValidTextField(file) || !isConfinedPath(file))
          return R.fail(
            `Invalid specs.json: ${sectionName} entry "${key}" covers[${String(idx)}] must be a valid confined path`
          );
        out.push({
          id: key,
          kind,
          file: normalizeRepoFile(file),
        });
      }
    }
    return R.succeed(undefined);
  };
  const mbtRes = readSection("mbt", "mbt");
  if (R.isFailure(mbtRes)) return R.fail(mbtRes.failure);
  const specsRes = readSection("specs", "formal-spec");
  if (R.isFailure(specsRes)) return R.fail(specsRes.failure);
  return R.succeed(out);
};

export const extractSeamsFromManifestJson = (
  raw: string
): R.Result<ReadonlyArray<CoverageSeamRef>, string> => {
  const parsed = C.parseStrictJson(raw);
  if (R.isFailure(parsed))
    return R.fail(`Invalid seam manifest: ${parsed.failure.message}`);
  const polluted = hasForbiddenKey(parsed.success);
  if (polluted !== undefined)
    return R.fail(`Invalid seam manifest: ${polluted}`);
  const root = parsed.success;
  if (!isRec(root))
    return R.fail("Invalid seam manifest: expected JSON object");
  if (root["manifest"] !== undefined && !isRec(root["manifest"]))
    return R.fail("Invalid seam manifest: manifest must be an object");
  const manifestObj = isRec(root["manifest"]) ? root["manifest"] : root;
  const seams = manifestObj["seams"];
  if (!A.isArray(seams))
    return R.fail("Invalid seam manifest: expected seams array");
  const out: Array<CoverageSeamRef> = [];
  for (let idx = 0; idx < seams.length; idx += 1) {
    const entry = seams[idx];
    if (!isRec(entry))
      return R.fail(
        `Invalid seam manifest: seams[${String(idx)}] must be an object`
      );
    const id = entry["id"];
    if (!isValidTextField(id))
      return R.fail(
        `Invalid seam manifest: seams[${String(idx)}].id must be non-blank without NUL`
      );
    const entrypoints = entry["entrypoints"];
    if (entrypoints !== undefined) {
      if (!A.isArray(entrypoints))
        return R.fail(
          `Invalid seam manifest: seams[${String(idx)}].entrypoints must be an array`
        );
      for (let epIdx = 0; epIdx < entrypoints.length; epIdx += 1) {
        const ep = entrypoints[epIdx];
        if (!isRec(ep))
          return R.fail(
            `Invalid seam manifest: seams[${String(idx)}].entrypoints[${String(epIdx)}] must be an object`
          );
        const file = ep["file"];
        const symbol = ep["symbol"];
        if (!isValidTextField(file) || !isConfinedPath(file))
          return R.fail(
            `Invalid seam manifest: seams[${String(idx)}].entrypoints[${String(epIdx)}].file must be a valid confined path`
          );
        if (!isValidTextField(symbol))
          return R.fail(
            `Invalid seam manifest: seams[${String(idx)}].entrypoints[${String(epIdx)}].symbol must be non-blank without NUL`
          );
        out.push({
          id,
          kind: "seam-manifest",
          file: normalizeRepoFile(file),
          symbol,
        });
      }
    }
    const parity = entry["parity"];
    if (parity !== undefined) {
      if (!A.isArray(parity))
        return R.fail(
          `Invalid seam manifest: seams[${String(idx)}].parity must be an array`
        );
      for (let pIdx = 0; pIdx < parity.length; pIdx += 1) {
        const p = parity[pIdx];
        if (!isRec(p))
          return R.fail(
            `Invalid seam manifest: seams[${String(idx)}].parity[${String(pIdx)}] must be an object`
          );
        const stream = p["stream"];
        const rustFile = p["rustFile"];
        const tsFile = p["tsFile"];
        if (!isValidTextField(stream))
          return R.fail(
            `Invalid seam manifest: seams[${String(idx)}].parity[${String(pIdx)}].stream must be non-blank without NUL`
          );
        if (!isValidTextField(rustFile) || !isConfinedPath(rustFile))
          return R.fail(
            `Invalid seam manifest: seams[${String(idx)}].parity[${String(pIdx)}].rustFile must be a valid confined path`
          );
        if (!isValidTextField(tsFile) || !isConfinedPath(tsFile))
          return R.fail(
            `Invalid seam manifest: seams[${String(idx)}].parity[${String(pIdx)}].tsFile must be a valid confined path`
          );
        out.push({
          id,
          kind: "seam-manifest",
          file: normalizeRepoFile(rustFile),
        });
        out.push({
          id,
          kind: "seam-manifest",
          file: normalizeRepoFile(tsFile),
        });
      }
    }
  }
  return R.succeed(out);
};

const seamsFromConfig = (
  config: CoverageConfig
): ReadonlyArray<CoverageSeamRef> =>
  A.map(config.seams ?? [], (s) => ({
    id: s.id,
    kind: s.kind ?? "explicit",
    ...(s.boundary === undefined ? {} : { boundary: s.boundary }),
    file: normalizeRepoFile(s.file),
    ...(s.symbol === undefined ? {} : { symbol: s.symbol }),
  }));

export interface EvaluateCoverageInput {
  readonly config: CoverageConfig;
  readonly configPath: string | null;
  readonly specsPath: string | null;
  readonly seamManifestPath: string | null;
  readonly files: ReadonlyMap<string, string>;
  readonly seams: ReadonlyArray<CoverageSeamRef>;
}

const encReportBody = S.encodeSync(
  S.fromJsonString(
    S.Struct({
      schemaVersion: S.Literal(COVERAGE_SCHEMA_VERSION),
      ok: S.Boolean,
      config: S.NullOr(S.String),
      specs: S.NullOr(S.String),
      seamManifest: S.NullOr(S.String),
      scannedFiles: S.Int,
      totalBoundaries: S.Int,
      coveredBoundaries: S.Int,
      uncoveredBoundaries: S.Int,
      groups: S.Array(CoverageGroupSummary),
      boundaries: S.Array(CoverageBoundaryResult),
      blindSpots: S.Array(CoverageBoundaryResult),
      issues: S.Array(CoverageIssue),
    })
  )
);

export const computeCoverageVerdictDigest = (
  body: Omit<CoverageReport, "tool" | "command" | "verdictDigest">
): C.Sha256Digest => C.sha256Digest(encReportBody(body));

export const evaluateCoverage = (
  input: EvaluateCoverageInput
): CoverageReport => {
  const { config } = input;
  const allFiles = A.sort([...input.files.keys()], Ord.String);
  const allSeams = [...seamsFromConfig(config), ...input.seams];
  const parsedCache = new Map<
    string,
    R.Result<ReadonlyArray<CoverageDiscoveredExport>, string>
  >();
  const exportsFor = (file: string) => {
    const hit = parsedCache.get(file);
    if (hit !== undefined) return hit;
    const source = input.files.get(file) ?? "";
    const next = extractExportsForFile({ file, source });
    parsedCache.set(file, next);
    return next;
  };
  const boundaryNames = A.sort(Rec.keys(config.boundaries), Ord.String);
  const scannedSet = new Set<string>();
  const results: Array<CoverageBoundaryResult> = [];
  const groups: Array<CoverageGroupSummary> = [];
  const issues: Array<CoverageIssue> = [];

  for (const boundary of boundaryNames) {
    const rule = config.boundaries[boundary];
    if (rule === undefined) continue;
    const minSeams = rule.minSeams ?? 1;
    const requiredKinds = A.sort(
      A.dedupe(rule.requiredSeamKinds ?? []),
      Ord.String
    );
    const allowedKinds = new Set<CoverageExportKind>(
      rule.exportKinds ?? DEFAULT_COVERAGE_EXPORT_KINDS
    );
    const seamMatch = rule.seamMatch ?? "file-or-symbol";
    const includeHitFiles = new Set<string>();
    const excludeGlobs = rule.exclude ?? [];
    let groupHasIssue = false;

    for (const glob of rule.include) {
      let matched = 0;
      for (const file of allFiles) {
        if (!C.matchesSourceGlob({ glob, file })) continue;
        if (
          A.some(excludeGlobs, (ex) => C.matchesSourceGlob({ glob: ex, file }))
        )
          continue;
        includeHitFiles.add(file);
        matched += 1;
      }
      if (matched === 0 && rule.allowEmptyFiles !== true) {
        groupHasIssue = true;
        issues.push({
          code: "empty-glob",
          boundary,
          message: `Include glob "${glob}" matched 0 files in boundary "${boundary}"`,
        });
      }
    }

    const matchedFiles = A.sort([...includeHitFiles], Ord.String);
    let groupTotal = 0;
    let groupCovered = 0;

    for (const file of matchedFiles) {
      scannedSet.add(file);
      const exRes = exportsFor(file);
      if (R.isFailure(exRes)) {
        groupHasIssue = true;
        issues.push({
          code: "parse-error",
          boundary,
          file,
          message: exRes.failure,
        });
        continue;
      }
      const matchedExports = A.filter(
        exRes.success,
        (exp) =>
          matchesExportKinds(allowedKinds, exp) &&
          matchesAnySymbolPattern(rule.symbolPatterns, exp.symbol)
      );
      for (const exp of matchedExports) {
        groupTotal += 1;
        const seamKeys = new Set<string>();
        const seamKinds = new Set<string>();
        for (const s of allSeams) {
          if (s.boundary !== undefined && s.boundary !== boundary) continue;
          if (s.file !== exp.file) continue;
          if (s.symbol !== undefined) {
            if (s.symbol !== exp.symbol) continue;
          } else if (seamMatch === "symbol-only") {
            continue;
          }
          seamKeys.add(`${s.kind}:${s.id}`);
          seamKinds.add(s.kind);
        }
        const matchedSeams = A.sort([...seamKeys], Ord.String);
        const matchedSeamKinds = A.sort([...seamKinds], Ord.String);
        const missingSeamKinds = A.filter(
          requiredKinds,
          (k) => !seamKinds.has(k)
        );
        const seamCount = matchedSeams.length;
        const covered = seamCount >= minSeams && missingSeamKinds.length === 0;
        if (covered) groupCovered += 1;
        else {
          groupHasIssue = true;
          if (seamCount < minSeams) {
            issues.push({
              code: "uncovered-boundary",
              boundary,
              file: exp.file,
              symbol: exp.symbol,
              line: exp.line,
              message: `Boundary ${boundary} ${exp.file}:${String(exp.line)} ${exp.symbol} has ${String(seamCount)} seam(s), requires at least ${String(minSeams)}`,
            });
          }
          if (missingSeamKinds.length > 0) {
            issues.push({
              code: "missing-seam-kind",
              boundary,
              file: exp.file,
              symbol: exp.symbol,
              line: exp.line,
              message: `Boundary ${boundary} ${exp.file}:${String(exp.line)} ${exp.symbol} is missing required seam kind(s): ${A.join(missingSeamKinds, ", ")}`,
            });
          }
        }
        results.push({
          boundary,
          file: exp.file,
          symbol: exp.symbol,
          kind: exp.kind,
          line: exp.line,
          seamCount,
          minSeams,
          matchedSeams,
          matchedSeamKinds,
          missingSeamKinds,
          status: covered ? "covered" : "uncovered",
        });
      }
    }

    if (groupTotal === 0 && rule.allowEmptySymbols !== true) {
      groupHasIssue = true;
      issues.push({
        code: "empty-boundary",
        boundary,
        message: `Boundary "${boundary}" matched 0 exported symbols`,
      });
    }

    groups.push({
      boundary,
      matchedFiles: matchedFiles.length,
      totalBoundaries: groupTotal,
      coveredBoundaries: groupCovered,
      uncoveredBoundaries: groupTotal - groupCovered,
      minSeams,
      ok: !groupHasIssue && groupCovered === groupTotal,
    });
  }

  const sortedResults = A.sort(results, byResult);
  const blindSpots = A.filter(sortedResults, (r) => r.status === "uncovered");
  const sortedIssues = A.sort(issues, byIssue);
  const totalBoundaries = sortedResults.length;
  const coveredBoundaries = totalBoundaries - blindSpots.length;
  const uncoveredBoundaries = blindSpots.length;
  const ok = sortedIssues.length === 0 && uncoveredBoundaries === 0;
  const body = {
    schemaVersion: COVERAGE_SCHEMA_VERSION,
    ok,
    config: input.configPath,
    specs: input.specsPath,
    seamManifest: input.seamManifestPath,
    scannedFiles: scannedSet.size,
    totalBoundaries,
    coveredBoundaries,
    uncoveredBoundaries,
    groups,
    boundaries: sortedResults,
    blindSpots,
    issues: sortedIssues,
  };
  return {
    tool: "proofseam",
    command: "coverage",
    ...body,
    verdictDigest: computeCoverageVerdictDigest(body),
  };
};

export const renderCoverageReport = (report: CoverageReport): string => {
  const head = `proofseam coverage: ${report.ok ? "PASS" : "FAIL"} | boundaries ${String(report.coveredBoundaries)}/${String(report.totalBoundaries)} covered | blind spots ${String(report.uncoveredBoundaries)} | ${report.verdictDigest}`;
  const lines: Array<string> = [head];
  for (const g of report.groups) {
    lines.push(
      `  ${g.boundary}: ${g.ok ? "PASS" : "FAIL"} (${String(g.coveredBoundaries)}/${String(g.totalBoundaries)} covered across ${String(g.matchedFiles)} file(s), minSeams=${String(g.minSeams)})`
    );
  }
  for (const spot of report.blindSpots) {
    const missing =
      spot.missingSeamKinds.length === 0
        ? ""
        : ` [missing kinds: ${A.join(spot.missingSeamKinds, ", ")}]`;
    lines.push(
      `  BLIND_SPOT [${spot.boundary}] ${spot.file}:${String(spot.line)} ${spot.symbol} (${spot.kind}): ${String(spot.seamCount)}/${String(spot.minSeams)} seam(s)${missing}`
    );
  }
  for (const issue of report.issues) {
    if (
      issue.code === "uncovered-boundary" ||
      issue.code === "missing-seam-kind"
    )
      continue;
    const loc =
      issue.file === undefined
        ? ""
        : ` ${issue.file}${issue.line === undefined ? "" : `:${String(issue.line)}`}`;
    lines.push(
      `  ${Str.toUpperCase(issue.code)} [${issue.boundary}]${loc}: ${issue.message}`
    );
  }
  return A.join(lines, "\n");
};
