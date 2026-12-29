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

const isRec = (v: unknown): v is Record<string, unknown> =>
  typeof v === "object" && v !== null && !A.isArray(v);

const hasForbiddenKey = (value: unknown): string | undefined => {
  const seen = new Set<unknown>();
  const walk = (node: unknown, loc: string): string | undefined => {
    if (typeof node !== "object" || node === null) return undefined;
    if (seen.has(node)) return undefined;
    seen.add(node);
    if (A.isArray(node)) {
      for (let i = 0; i < node.length; i += 1) {
        const hit = walk(node[i], `${loc}[${String(i)}]`);
        if (hit !== undefined) return hit;
      }
      return undefined;
    }
    if (!isRec(node)) return undefined;
    const keys = Rec.keys(node);
    for (const key of keys) {
      if (FORBIDDEN_KEYS.has(key))
        return `Forbidden prototype-pollution key "${key}" at ${loc}`;
      const hit = walk(
        Object.getOwnPropertyDescriptor(node, key)?.value,
        `${loc}.${key}`
      );
      if (hit !== undefined) return hit;
    }
    return undefined;
  };
  return walk(value, "$");
};

const NonBlank = C.WellFormedString.check(
  S.makeFilter((s: string) => Str.trim(s) !== "" || "value must not be blank")
);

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

const byExport = Ord.combine(
  Ord.mapInput(Ord.String, (e: CoverageDiscoveredExport) => e.file),
  Ord.combine(
    Ord.mapInput(Ord.Number, (e: CoverageDiscoveredExport) => e.line),
    Ord.combine(
      Ord.mapInput(Ord.String, (e: CoverageDiscoveredExport) => e.symbol),
      Ord.mapInput(Ord.String, (e: CoverageDiscoveredExport) => e.kind)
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
  items: ReadonlyArray<CoverageDiscoveredExport>
): ReadonlyArray<CoverageDiscoveredExport> => {
  const seen = new Set<string>();
  const out: Array<CoverageDiscoveredExport> = [];
  for (const item of A.sort(items, byExport)) {
    const key = `${item.file}\0${String(item.line)}\0${item.symbol}\0${item.kind}`;
    if (seen.has(key)) continue;
    seen.add(key);
    out.push(item);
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

const strField = (node: unknown, key: string): string | null => {
  if (!isRec(node)) return null;
  const val = node[key];
  return typeof val === "string" ? val : null;
};

const collectPatternBindings = (
  pattern: unknown,
  out: Array<{ readonly name: string; readonly line: number }>
): void => {
  if (!isRec(pattern)) return;
  const type = strField(pattern, "type");
  if (type === "Identifier") {
    const name = strField(pattern, "name");
    if (name !== null) out.push({ name, line: lineOf(pattern) });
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
): R.Result<Record<string, unknown>, string> => {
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
  const found: Array<CoverageDiscoveredExport> = [];
  const push = (
    symbol: string,
    kind: CoverageExportKind,
    line: number
  ): void => {
    found.push({ file, symbol, kind, line, attributes: [] });
  };
  for (const stmt of program["body"]) {
    if (!isRec(stmt)) continue;
    const type = strField(stmt, "type");
    if (type === "ExportNamedDeclaration") {
      const exportKind = strField(stmt, "exportKind");
      const decl = stmt["declaration"];
      if (isRec(decl)) {
        const dType = strField(decl, "type");
        const dLine = lineOf(decl);
        if (dType === "FunctionDeclaration" || dType === "TSDeclareFunction") {
          const name = exportNameOf(decl["id"]);
          if (name !== null)
            push(
              name,
              exportKind === "type" ? "ts_type" : "ts_function",
              dLine
            );
        } else if (dType === "ClassDeclaration") {
          const name = exportNameOf(decl["id"]);
          if (name !== null)
            push(name, exportKind === "type" ? "ts_type" : "ts_class", dLine);
        } else if (dType === "VariableDeclaration") {
          const decls = decl["declarations"];
          if (A.isArray(decls)) {
            const bindings: Array<{
              readonly name: string;
              readonly line: number;
            }> = [];
            for (const d of decls) {
              if (isRec(d)) collectPatternBindings(d["id"], bindings);
            }
            for (const b of bindings)
              push(
                b.name,
                exportKind === "type" ? "ts_type" : "ts_const",
                b.line
              );
          }
        } else if (
          dType === "TSTypeAliasDeclaration" ||
          dType === "TSInterfaceDeclaration"
        ) {
          const name = exportNameOf(decl["id"]);
          if (name !== null) push(name, "ts_type", dLine);
        } else if (dType === "TSEnumDeclaration") {
          const name = exportNameOf(decl["id"]);
          if (name !== null) push(name, "ts_const", dLine);
        } else if (dType === "TSModuleDeclaration") {
          const name = exportNameOf(decl["id"]);
          if (name !== null) push(name, "ts_const", dLine);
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
            if (name !== null)
              push(name, isType ? "ts_type" : "ts_reexport", lineOf(spec));
          } else if (sType === "ExportNamespaceSpecifier") {
            const name = exportNameOf(spec["exported"]);
            if (name !== null)
              push(name, isType ? "ts_type" : "ts_reexport", lineOf(spec));
          } else if (sType === "ExportDefaultSpecifier") {
            const name = exportNameOf(spec["exported"]);
            if (name !== null)
              push(name, isType ? "ts_type" : "ts_default", lineOf(spec));
          }
        }
      }
    } else if (type === "ExportDefaultDeclaration") {
      const decl = stmt["declaration"];
      const dType = isRec(decl) ? strField(decl, "type") : null;
      if (dType === "TSInterfaceDeclaration") {
        const name = exportNameOf(isRec(decl) ? decl["id"] : null) ?? "default";
        push(name, "ts_type", lineOf(stmt));
      } else {
        const name = exportNameOf(isRec(decl) ? decl["id"] : null) ?? "default";
        push(name, "ts_default", lineOf(stmt));
      }
    } else if (type === "ExportAllDeclaration") {
      const isType = strField(stmt, "exportKind") === "type";
      const name = exportNameOf(stmt["exported"]) ?? "*";
      push(name, isType ? "ts_type" : "ts_reexport", lineOf(stmt));
    }
  }
  return R.succeed(dedupeExports(found));
};

type RustToken =
  | {
      readonly kind: "ident";
      readonly value: string;
      readonly line: number;
      readonly raw: boolean;
    }
  | { readonly kind: "string"; readonly value: string; readonly line: number }
  | { readonly kind: "punct"; readonly value: string; readonly line: number }
  | {
      readonly kind: "lifetime";
      readonly value: string;
      readonly line: number;
    };

const isUpper = Num.between({ minimum: 0x41, maximum: 0x5a });
const isLower = Num.between({ minimum: 0x61, maximum: 0x7a });
const isDigit = Num.between({ minimum: 0x30, maximum: 0x39 });

const isRustIdentStart = (ch: number): boolean =>
  isUpper(ch) || isLower(ch) || ch === 0x5f;

const isRustIdentCont = (ch: number): boolean =>
  isRustIdentStart(ch) || isDigit(ch);

const charCodeAt = (source: string, index: number): number =>
  O.getOrElse(Str.charCodeAt(index)(source), () => -1);

const lexRust = (
  file: string,
  source: string
): R.Result<ReadonlyArray<RustToken>, string> => {
  const tokens: Array<RustToken> = [];
  const len = source.length;
  let pos = 0;
  let line = 1;

  const advance = (): number => {
    const ch = charCodeAt(source, pos);
    pos += 1;
    if (ch === 0x0a) line += 1;
    return ch;
  };

  const peek = (offset = 0): number =>
    pos + offset < len ? charCodeAt(source, pos + offset) : -1;

  const skipLineComment = (): void => {
    pos += 2;
    while (pos < len) {
      const ch = advance();
      if (ch === 0x0a) break;
    }
  };

  const skipBlockComment = (): R.Result<void, string> => {
    const startLine = line;
    pos += 2;
    let depth = 1;
    while (pos < len && depth > 0) {
      const ch = peek(0);
      const nx = peek(1);
      if (ch === 0x2f && nx === 0x2a) {
        pos += 2;
        depth += 1;
      } else if (ch === 0x2a && nx === 0x2f) {
        pos += 2;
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
        out += String.fromCharCode(esc);
        continue;
      }
      if (ch === 0x22) return R.succeed(out);
      out += String.fromCharCode(ch);
    }
    return R.fail(
      `Lex error in ${file}:${String(startLine)}: unterminated string literal`
    );
  };

  const tryRawString = (): R.Result<RustToken | null, string> => {
    const startPos = pos;
    const startLine = line;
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
    pos = startPos + offset + 1;
    const contentStart = pos;
    while (pos < len) {
      const ch = advance();
      if (ch === 0x22) {
        let matched = 0;
        while (matched < hashes && peek(matched) === 0x23) matched += 1;
        if (matched === hashes) {
          const value = Str.slice(contentStart, pos - 1)(source);
          pos += hashes;
          return R.succeed({ kind: "string", value, line: startLine });
        }
      }
    }
    return R.fail(
      `Lex error in ${file}:${String(startLine)}: unterminated raw string literal`
    );
  };

  const readCharOrLifetime = (): R.Result<RustToken, string> => {
    const startLine = line;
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
      return R.succeed({ kind: "string", value: "", line: startLine });
    }
    if (isRustIdentStart(first)) {
      let end = pos + 1;
      while (end < len && isRustIdentCont(charCodeAt(source, end))) end += 1;
      if (end < len && charCodeAt(source, end) === 0x27 && end === pos + 1) {
        const value = Str.slice(pos, end)(source);
        pos = end + 1;
        return R.succeed({ kind: "string", value, line: startLine });
      }
      const value = Str.slice(pos, end)(source);
      pos = end;
      return R.succeed({ kind: "lifetime", value, line: startLine });
    }
    const ch = advance();
    if (peek(0) !== 0x27)
      return R.fail(
        `Lex error in ${file}:${String(startLine)}: unterminated char literal`
      );
    advance();
    return R.succeed({
      kind: "string",
      value: String.fromCharCode(ch),
      line: startLine,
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
      const strRes = readNormalString(startLine);
      if (R.isFailure(strRes)) return R.fail(strRes.failure);
      tokens.push({ kind: "string", value: strRes.success, line: startLine });
      continue;
    }
    if ((ch === 0x62 || ch === 0x63) && peek(1) === 0x22) {
      const startLine = line;
      advance();
      const strRes = readNormalString(startLine);
      if (R.isFailure(strRes)) return R.fail(strRes.failure);
      tokens.push({ kind: "string", value: strRes.success, line: startLine });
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
      pos += 2;
      const start = pos;
      while (pos < len && isRustIdentCont(peek(0))) pos += 1;
      tokens.push({
        kind: "ident",
        value: Str.slice(start, pos)(source),
        line: startLine,
        raw: true,
      });
      continue;
    }
    if (isRustIdentStart(ch)) {
      const startLine = line;
      const start = pos;
      while (pos < len && isRustIdentCont(peek(0))) pos += 1;
      tokens.push({
        kind: "ident",
        value: Str.slice(start, pos)(source),
        line: startLine,
        raw: false,
      });
      continue;
    }
    if (ch === 0x3a && peek(1) === 0x3a) {
      tokens.push({ kind: "punct", value: "::", line });
      pos += 2;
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
      ch === 0x2a
    ) {
      tokens.push({ kind: "punct", value: String.fromCharCode(ch), line });
      pos += 1;
      continue;
    }
    advance();
  }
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

const parseUseTargets = (
  tokens: ReadonlyArray<RustToken>,
  start: number
): ReadonlyArray<{ readonly name: string; readonly line: number }> => {
  const out: Array<{ readonly name: string; readonly line: number }> = [];
  const walkGroup = (idx: number, end: number): void => {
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
      walkItem(i, j);
      i = j + 1;
    }
  };
  const walkItem = (idx: number, end: number): void => {
    let i = idx;
    while (i < end) {
      const tok = tokens[i];
      if (isPunct(tok, "{")) {
        const closeIdx = skipBalanced(tokens, i, "{", "}");
        if (closeIdx > i && closeIdx - 1 <= end) {
          walkGroup(i + 1, closeIdx - 1);
        }
        return;
      }
      if (isIdent(tok, "as") && i + 1 < end) {
        const alias = tokens[i + 1];
        if (alias?.kind === "ident" && alias.value !== "_")
          out.push({ name: alias.value, line: alias.line });
        return;
      }
      i += 1;
    }
    const last = tokens[end - 1];
    if (last === undefined) return;
    if (last.kind === "ident" && last.value !== "self")
      out.push({ name: last.value, line: last.line });
    else if (isPunct(last, "*")) out.push({ name: "*", line: last.line });
  };
  let end = start;
  while (end < tokens.length && !isPunct(tokens[end], ";")) end += 1;
  walkItem(start, end);
  return out;
};

type RustBlockKind = "mod" | "impl" | "wasm_impl" | "skip";

export const extractRustExports = (input: {
  readonly file: string;
  readonly source: string;
}): R.Result<ReadonlyArray<CoverageDiscoveredExport>, string> => {
  const file = normalizeRepoFile(input.file);
  const lexed = lexRust(file, input.source);
  if (R.isFailure(lexed)) return R.fail(lexed.failure);
  const tokens = lexed.success;
  const found: Array<CoverageDiscoveredExport> = [];
  const stack: Array<RustBlockKind> = ["mod"];
  let attrs: RustAttrSummary = {
    wasmBindgen: false,
    noMangle: false,
    cfgTest: false,
  };
  const resetAttrs = (): void => {
    attrs = { wasmBindgen: false, noMangle: false, cfgTest: false };
  };
  const currentBlock = (): RustBlockKind => stack[stack.length - 1] ?? "mod";
  const inScannable = (): boolean => currentBlock() !== "skip";
  const record = (
    symbol: string,
    baseKind: CoverageExportKind,
    line: number,
    curAttrs: RustAttrSummary,
    isExternalPub: boolean
  ): void => {
    const tagList: Array<string> = [];
    if (curAttrs.wasmBindgen || currentBlock() === "wasm_impl")
      tagList.push("wasm_bindgen");
    if (curAttrs.noMangle) tagList.push("no_mangle");
    let kind: CoverageExportKind = baseKind;
    if (!isExternalPub) {
      if (tagList.includes("wasm_bindgen")) kind = "rust_wasm_bindgen";
      else if (tagList.includes("no_mangle")) kind = "rust_no_mangle";
    }
    found.push({ file, symbol, kind, line, attributes: tagList });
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
      stack.push("skip");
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
    const shouldExport =
      (isExternalPub || curAttrs.wasmBindgen || curAttrs.noMangle) &&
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
        stack.push(curAttrs.cfgTest ? "skip" : "mod");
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
      let k = j + 1;
      while (
        k < tokens.length &&
        !isPunct(tokens[k], "{") &&
        !isPunct(tokens[k], ";")
      )
        k += 1;
      if (isPunct(tokens[k], "{")) {
        let nextKind: RustBlockKind = "impl";
        if (curAttrs.cfgTest) nextKind = "skip";
        else if (curAttrs.wasmBindgen) nextKind = "wasm_impl";
        stack.push(nextKind);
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
          curAttrs,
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
          curAttrs,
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
          curAttrs,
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
        currentBlock() === "mod"
      ) {
        let baseKind: CoverageExportKind = "rust_pub_type";
        if (isIdent(kw, "struct")) baseKind = "rust_pub_struct";
        else if (isIdent(kw, "enum")) baseKind = "rust_pub_enum";
        else if (isIdent(kw, "trait")) baseKind = "rust_pub_trait";
        record(nameTok.value, baseKind, nameTok.line, curAttrs, isExternalPub);
      }
      resetAttrs();
      atStmtStart = false;
      i = j + 1;
      continue;
    }

    if (isIdent(kw, "use")) {
      if (
        isExternalPub &&
        !isRestrictedPub &&
        !curAttrs.cfgTest &&
        currentBlock() === "mod"
      ) {
        const targets = parseUseTargets(tokens, j + 1);
        for (const t of targets) {
          record(t.name, "rust_pub_use", t.line, curAttrs, true);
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
  const mbt = root["mbt"];
  if (mbt !== undefined) {
    if (!isRec(mbt)) return R.fail("Invalid specs.json: mbt must be an object");
    for (const [suite, entry] of Rec.toEntries(mbt)) {
      if (!isRec(entry)) continue;
      const covers = entry["covers"];
      if (!A.isArray(covers)) continue;
      for (const file of covers) {
        if (typeof file === "string" && Str.trim(file) !== "") {
          out.push({
            id: suite,
            kind: "mbt",
            file: normalizeRepoFile(file),
          });
        }
      }
    }
  }
  const specs = root["specs"];
  if (specs !== undefined) {
    if (!isRec(specs))
      return R.fail("Invalid specs.json: specs must be an object");
    for (const [specFile, entry] of Rec.toEntries(specs)) {
      if (!isRec(entry)) continue;
      const covers = entry["covers"];
      if (!A.isArray(covers)) continue;
      for (const file of covers) {
        if (typeof file === "string" && Str.trim(file) !== "") {
          out.push({
            id: specFile,
            kind: "formal-spec",
            file: normalizeRepoFile(file),
          });
        }
      }
    }
  }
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
  const manifestObj = isRec(root["manifest"]) ? root["manifest"] : root;
  const seams = manifestObj["seams"];
  if (!A.isArray(seams))
    return R.fail("Invalid seam manifest: expected seams array");
  const out: Array<CoverageSeamRef> = [];
  for (const entry of seams) {
    if (!isRec(entry)) continue;
    const id = typeof entry["id"] === "string" ? entry["id"] : "";
    if (id === "") continue;
    const entrypoints = entry["entrypoints"];
    if (A.isArray(entrypoints)) {
      for (const ep of entrypoints) {
        if (!isRec(ep)) continue;
        const file = typeof ep["file"] === "string" ? ep["file"] : "";
        const symbol = typeof ep["symbol"] === "string" ? ep["symbol"] : "";
        if (file !== "" && symbol !== "") {
          out.push({
            id,
            kind: "seam-manifest",
            file: normalizeRepoFile(file),
            symbol,
          });
        }
      }
    }
    const parity = entry["parity"];
    if (A.isArray(parity)) {
      for (const p of parity) {
        if (!isRec(p)) continue;
        const stream = typeof p["stream"] === "string" ? p["stream"] : "";
        const rustFile = typeof p["rustFile"] === "string" ? p["rustFile"] : "";
        const tsFile = typeof p["tsFile"] === "string" ? p["tsFile"] : "";
        const seamId = stream === "" ? id : `${id}:${stream}`;
        if (rustFile !== "")
          out.push({
            id: seamId,
            kind: "seam-manifest",
            file: normalizeRepoFile(rustFile),
          });
        if (tsFile !== "")
          out.push({
            id: seamId,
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
    let groupHasIssue = false;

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
