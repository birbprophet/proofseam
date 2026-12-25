import { existsSync, readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { parse, type ParserOptions, type ParserPlugin } from "@babel/parser";
import * as A from "effect/Array";
import * as Option from "effect/Option";
import * as R from "effect/Result";
import * as Str from "effect/String";
import {
  Language,
  type Node as RustNode,
  Parser,
  type Tree,
} from "web-tree-sitter";

import * as C from "../contract/index.ts";
import {
  auditSyntax,
  JS_GRAMMAR,
  JS_TYPE_ONLY,
  jsChildren,
  isRustAttribute,
  jsKind,
  jsTypeExpressions,
  type JsNode as AstNode,
  RUST_GRAMMAR,
  RUST_NESTED_TYPES,
  rustChildren,
  rustGenericRole,
  rustRole,
  visitJsPattern,
} from "./ast-walker.ts";
import {
  type Binding,
  type BindingKind,
  collectRustNames,
  isLiveStateCall,
  isTrustedRoot,
  isTrustedTsModule,
  meetAll,
  meetProvenance,
  type LoaderRole,
  type Provenance,
  rustPathSegments,
  ScopeStack,
  unrawRust,
} from "./zero-magic-provenance.ts";

interface EmbeddedFile extends Blob {
  readonly name?: string;
}

declare const Bun:
  | {
      readonly embeddedFiles?: ReadonlyArray<EmbeddedFile>;
    }
  | undefined;

const embeddedAsset = (file: string): EmbeddedFile | undefined => {
  const files = typeof Bun !== "undefined" ? Bun.embeddedFiles : undefined;
  if (files === undefined) return undefined;
  for (const f of files) {
    if (
      f.name === file ||
      (f.name !== undefined && Str.endsWith(`/${file}`)(f.name))
    )
      return f;
  }
  return undefined;
};

const loadWasm = async (pkg: string, file: string): Promise<Uint8Array> => {
  const embedded = embeddedAsset(file);
  if (embedded !== undefined)
    return new Uint8Array(await embedded.arrayBuffer());
  for (let cur = dirname(fileURLToPath(import.meta.url)); ;) {
    const p = join(cur, "node_modules", pkg, file);
    if (existsSync(p)) return readFileSync(p);
    const par = dirname(cur);
    if (par === cur) throw new Error(`Missing WASM asset ${pkg}/${file}`);
    cur = par;
  }
};

export type LoadWasmAsset = (pkg: string, file: string) => Promise<Uint8Array>;
export type RustAnalyzerStatus =
  | { readonly ready: true }
  | { readonly ready: false; readonly message: string };

let rustParser: Parser | undefined;
let rustPending: Promise<RustAnalyzerStatus> | undefined;
let rustRefusal = "Rust analyzer has not been prepared";

const isParserRuntimeReady = (): boolean => {
  try {
    new Parser().delete();
    return true;
  } catch {
    return false;
  }
};

const startRustParser = async (
  load: LoadWasmAsset
): Promise<RustAnalyzerStatus> => {
  try {
    const grammar = await load("tree-sitter-rust", "tree-sitter-rust.wasm");
    if (!isParserRuntimeReady())
      await Parser.init({
        wasmBinary: await load("web-tree-sitter", "web-tree-sitter.wasm"),
      });
    const parser = new Parser();
    parser.setLanguage(await Language.load(grammar));
    rustParser = parser;
    return { ready: true };
  } catch (error) {
    rustRefusal = error instanceof Error ? error.message : String(error);
    return { ready: false, message: rustRefusal };
  }
};

export const prepareRustAnalyzer = (
  load: LoadWasmAsset = loadWasm
): Promise<RustAnalyzerStatus> => {
  if (rustParser !== undefined) return Promise.resolve({ ready: true });
  rustPending ??= startRustParser(load).finally(() => {
    rustPending = undefined;
  });
  return rustPending;
};

const withRustTree = <T>(
  parser: Parser,
  src: string,
  fn: (tree: Tree) => T
): T => {
  const tree = parser.parse(src);
  if (!tree) throw new Error("Failed to parse Rust source");
  try {
    return fn(tree);
  } finally {
    tree.delete();
  }
};

type ExprClass =
  | { readonly kind: "trivial"; readonly identity: C.TrivialMathIdentity }
  | {
      readonly kind: "magic";
      readonly code:
        | "hardcoded-magic-constant"
        | "obfuscated-constant-expression"
        | "aliased-magic-constant"
        | "untrusted-config-source";
    }
  | { readonly kind: "constant-container" }
  | { readonly kind: "dynamic" };

const isRec = (v: unknown): v is AstNode =>
  typeof v === "object" && v !== null && !A.isArray(v);
const strProp = (v: unknown, k: string): string | undefined => {
  if (!isRec(v)) return undefined;
  const x = v[k];
  return typeof x === "string" ? x : undefined;
};
const numProp = (v: unknown, k: string): number | undefined => {
  if (!isRec(v)) return undefined;
  const x = v[k];
  return typeof x === "number" ? x : undefined;
};
const listProp = (v: unknown, k: string): ReadonlyArray<unknown> => {
  if (!isRec(v)) return [];
  const x = v[k];
  return A.isArray(x) ? x : [];
};

const lineStarts = (src: string): ReadonlyArray<number> => {
  const starts: Array<number> = [0];
  for (let i = 0; i < src.length; i += 1) {
    if (src[i] === "\n") starts.push(i + 1);
  }
  return starts;
};

const posAt = (
  starts: ReadonlyArray<number>,
  offset: number
): { readonly line: number; readonly column: number } => {
  const clamped = Math.max(0, offset);
  let lo = 0;
  let hi = starts.length - 1;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if ((starts[mid] ?? 0) <= clamped) lo = mid;
    else hi = mid - 1;
  }
  const lineStart = starts[lo] ?? 0;
  return { line: lo + 1, column: clamped - lineStart + 1 };
};

const makeSpanFromOffsets = (
  starts: ReadonlyArray<number>,
  rawStart: number,
  rawEnd: number
): C.ZeroMagicConstantSpan => {
  const start = Math.max(0, rawStart);
  const end = Math.max(start, rawEnd);
  const s = posAt(starts, start);
  const e = posAt(starts, end);
  return {
    start,
    end,
    line: s.line,
    column: s.column,
    endLine: e.line,
    endColumn: e.column,
  };
};

const clipExpr = (text: string): string => {
  const normalized = Str.trim(Str.replace(/\s+/gu, " ")(text));
  if (normalized === "") return "<expression>";
  return normalized.length <= 120
    ? normalized
    : `${Str.slice(0, 117)(normalized)}...`;
};

const inferCategory = (
  contextName: string | undefined,
  exprText: string
): C.ZeroMagicConstantCategory => {
  const ctx = Str.toLowerCase(contextName ?? "");
  if (
    Str.includes("fee")(ctx) ||
    Str.includes("bps")(ctx) ||
    Str.includes("basis")(ctx) ||
    Str.includes("commission")(ctx) ||
    Str.includes("spread")(ctx)
  )
    return "fee-or-bps";
  if (
    Str.includes("rent")(ctx) ||
    Str.includes("lamport")(ctx) ||
    Str.includes("exempt")(ctx)
  )
    return "rent-or-lamports";
  if (
    Str.includes("decimal")(ctx) ||
    Str.includes("scale")(ctx) ||
    Str.includes("precision")(ctx) ||
    Str.includes("wad")(ctx) ||
    Str.includes("ray")(ctx) ||
    Str.includes("pow")(ctx)
  )
    return "decimals-or-scale";
  if (
    Str.includes("reserve")(ctx) ||
    Str.includes("mult")(ctx) ||
    Str.includes("factor")(ctx) ||
    Str.includes("ratio")(ctx) ||
    Str.includes("haircut")(ctx) ||
    Str.includes("ltv")(ctx) ||
    Str.includes("margin")(ctx)
  )
    return "reserve-or-multiplier";
  if (
    Str.includes("util")(ctx) ||
    Str.includes("thresh")(ctx) ||
    Str.includes("kink")(ctx) ||
    Str.includes("slope")(ctx) ||
    Str.includes("trigger")(ctx)
  )
    return "utilization-or-threshold";
  if (
    Str.includes("cap")(ctx) ||
    Str.includes("limit")(ctx) ||
    Str.includes("max")(ctx) ||
    Str.includes("min")(ctx) ||
    Str.includes("floor")(ctx) ||
    Str.includes("ceil")(ctx) ||
    Str.includes("quota")(ctx) ||
    Str.includes("bound")(ctx)
  )
    return "cap-or-limit";
  const compact = Str.replaceAll("_", "")(Str.trim(exprText));
  if (
    compact === "10000" ||
    compact === "10000n" ||
    compact === "10000u64" ||
    compact === "10000u128"
  )
    return "fee-or-bps";
  if (
    compact === "2039280" ||
    compact === "2039280n" ||
    compact === "2039280u64" ||
    compact === "890880" ||
    compact === "890880n" ||
    compact === "890880u64"
  )
    return "rent-or-lamports";
  if (
    /^10+(?:n|[ui](?:8|16|32|64|128|size)|f(?:32|64))?$/u.test(compact) ||
    /^1[eE]\+?\d+(?:f(?:32|64))?$/u.test(compact) ||
    Str.includes("**")(compact) ||
    Str.includes(".pow(")(compact) ||
    Str.includes("::pow(")(compact) ||
    Str.includes("Math.pow(")(compact)
  )
    return "decimals-or-scale";
  return "general-numeric";
};

const HEX_BIN_OCT_RE = /^0[xXbBoO]/u;
const SCI_RE = /[eE][+-]?\d/u;
const LEADING_ZERO_INT_RE = /^0[0-9_]+(?:n|[ui](?:8|16|32|64|128|size))?$/u;
const OBFUSCATED_TRIVIAL_FLOAT_RE =
  /^(?:0|1|2)\.0(?:0+|_0+)(?:_?(?:f32|f64))?$/u;
const TS_TRIVIAL_RE = /^(0|1|2)(?:n|\.0)?$/u;
const RUST_TRIVIAL_INT_RE =
  /^(0|1|2)(?:_?(?:u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize))?$/u;
const RUST_TRIVIAL_FLOAT_RE = /^(0|1|2)\.0(?:_?(?:f32|f64))?$/u;
const TS_BASE10_RE = /^10n?$/u;
const RUST_BASE10_RE =
  /^10(?:_?(?:u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize|f32|f64))?(?:\.0(?:_?(?:f32|f64))?)?$/u;

const classifyNumericRaw = (
  raw: string,
  lang: "ts" | "rust",
  allowedTrivial: ReadonlySet<C.TrivialMathIdentity>
):
  | { readonly kind: "trivial"; readonly identity: C.TrivialMathIdentity }
  | {
      readonly kind: "magic";
      readonly code:
        | "hardcoded-magic-constant"
        | "obfuscated-constant-expression";
    } => {
  const trimmed = Str.trim(raw);
  if (
    HEX_BIN_OCT_RE.test(trimmed) ||
    SCI_RE.test(trimmed) ||
    LEADING_ZERO_INT_RE.test(trimmed) ||
    OBFUSCATED_TRIVIAL_FLOAT_RE.test(trimmed)
  )
    return { kind: "magic", code: "obfuscated-constant-expression" };
  const match =
    lang === "ts"
      ? TS_TRIVIAL_RE.exec(trimmed)
      : (RUST_TRIVIAL_INT_RE.exec(trimmed) ??
        RUST_TRIVIAL_FLOAT_RE.exec(trimmed));
  if (match !== null) {
    const digit = match[1];
    if (digit === "0" || digit === "1" || digit === "2") {
      return allowedTrivial.has(digit)
        ? { kind: "trivial", identity: digit }
        : { kind: "magic", code: "hardcoded-magic-constant" };
    }
  }
  return { kind: "magic", code: "hardcoded-magic-constant" };
};

const isCanonicalOne = (raw: string, lang: "ts" | "rust"): boolean => {
  const trimmed = Str.trim(raw);
  if (lang === "ts")
    return trimmed === "1" || trimmed === "1n" || trimmed === "1.0";
  return (
    /^1(?:_?(?:u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize))?$/u.test(
      trimmed
    ) || /^1\.0(?:_?(?:f32|f64))?$/u.test(trimmed)
  );
};

const isCanonicalZero = (raw: string, lang: "ts" | "rust"): boolean => {
  const trimmed = Str.trim(raw);
  if (lang === "ts")
    return trimmed === "0" || trimmed === "0n" || trimmed === "0.0";
  return (
    /^0(?:_?(?:u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize))?$/u.test(
      trimmed
    ) || /^0\.0(?:_?(?:f32|f64))?$/u.test(trimmed)
  );
};

const tsParserOptions = (
  filename: string,
  language: "typescript" | "javascript"
): ParserOptions => {
  const lower = Str.toLowerCase(filename);
  const isTs = language === "typescript";
  const isJsx = Str.endsWith(".jsx")(lower) || Str.endsWith(".tsx")(lower);
  const isDts = /\.d\.[cm]?ts$/u.test(lower);
  const isCjs = Str.endsWith(".cjs")(lower) || Str.endsWith(".cts")(lower);
  const plugins: Array<ParserPlugin> = ["estree", "decorators-legacy"];
  if (isJsx) plugins.push("jsx");
  if (isTs) plugins.push(isDts ? ["typescript", { dts: true }] : "typescript");
  return {
    sourceType: isCjs ? "commonjs" : "module",
    errorRecovery: true,
    createParenthesizedExpressions: true,
    attachComment: false,
    plugins,
  };
};

const TS_WRAPPERS = new Set([
  "ParenthesizedExpression",
  "TSAsExpression",
  "TSSatisfiesExpression",
  "TSNonNullExpression",
  "TSTypeAssertion",
  "TSInstantiationExpression",
]);

const TS_FOLD_OPS = new Set([
  "+",
  "-",
  "*",
  "/",
  "%",
  "**",
  "<<",
  ">>",
  ">>>",
  "|",
  "&",
  "^",
]);

const TS_COERCE_CALLEES = new Set([
  "Number",
  "BigInt",
  "parseInt",
  "parseFloat",
  "Number.parseInt",
  "Number.parseFloat",
]);

const unwrapTs = (node: unknown): unknown => {
  let cur = node;
  while (isRec(cur) && TS_WRAPPERS.has(strProp(cur, "type") ?? ""))
    cur = cur["expression"];
  return cur;
};

const tsStaticString = (node: unknown): string | undefined => {
  const cur = unwrapTs(node);
  if (!isRec(cur)) return undefined;
  if (cur["type"] === "Literal" && typeof cur["value"] === "string")
    return cur["value"];
  if (
    cur["type"] === "TemplateLiteral" &&
    listProp(cur, "expressions").length === 0
  ) {
    const q = listProp(cur, "quasis")[0];
    return isRec(q) && isRec(q["value"])
      ? strProp(q["value"], "cooked")
      : undefined;
  }
  return undefined;
};

const tsNumericRaw = (node: unknown, source: string): string | undefined => {
  if (!isRec(node)) return undefined;
  const t = strProp(node, "type");
  if (
    t === "Literal" &&
    (typeof node["value"] === "number" || typeof node["bigint"] === "string")
  ) {
    const raw = strProp(node, "raw");
    if (raw !== undefined) return raw;
    const s = numProp(node, "start") ?? 0;
    const e = numProp(node, "end") ?? s;
    return Str.slice(s, e)(source);
  }
  if (t === "NumericLiteral" || t === "BigIntLiteral") {
    const extra = isRec(node["extra"])
      ? strProp(node["extra"], "raw")
      : undefined;
    if (extra !== undefined) return extra;
    const s = numProp(node, "start") ?? 0;
    const e = numProp(node, "end") ?? s;
    return Str.slice(s, e)(source);
  }
  return undefined;
};

const tsPropertyName = (node: unknown): string | undefined => {
  if (!isRec(node) || node["type"] !== "MemberExpression") return undefined;
  return node["computed"] === true
    ? tsStaticString(node["property"])
    : strProp(node["property"], "name");
};

const NODE_MODULE = new Set(["module", "node:module"]);
const NODE_MODULE_SELF = new Set(["Module", "default", "module.exports"]);
const LOADER_HOSTS = new Set([
  "global",
  "globalThis",
  "module",
  "self",
  "window",
]);

const tsPatternKey = (prop: AstNode): string | undefined =>
  tsStaticString(prop["key"]) ??
  (prop["computed"] === true ? undefined : strProp(prop["key"], "name"));

const loaderNameRole = (name: string | undefined): LoaderRole | undefined => {
  if (name === "createRequire") return "factory";
  return name === "require" || name === "_load" ? "loader" : undefined;
};

const loaderMemberRole = (
  owner: LoaderRole | undefined,
  key: string | undefined
): LoaderRole | undefined =>
  owner !== undefined && NODE_MODULE_SELF.has(key ?? "")
    ? "namespace"
    : (loaderNameRole(key) ?? (owner === undefined ? undefined : "derived"));

const loaderModuleRole = (specifier: unknown): LoaderRole | undefined => {
  const name = tsStaticString(specifier);
  return name === undefined || NODE_MODULE.has(name) ? "namespace" : undefined;
};

const tsMemberChain = (node: unknown): ReadonlyArray<string> | undefined => {
  const cur = unwrapTs(node);
  if (!isRec(cur)) return undefined;
  if (cur["type"] === "Identifier") {
    const name = strProp(cur, "name");
    return name === undefined ? undefined : [name];
  }
  if (cur["type"] === "ChainExpression")
    return tsMemberChain(cur["expression"]);
  if (cur["type"] === "MemberExpression" && cur["computed"] !== true) {
    const obj = tsMemberChain(cur["object"]);
    const prop = isRec(cur["property"])
      ? strProp(cur["property"], "name")
      : undefined;
    return obj !== undefined && prop !== undefined ? [...obj, prop] : undefined;
  }
  return undefined;
};

const stripJsGlobal = (chain: ReadonlyArray<string>): ReadonlyArray<string> =>
  chain[0] === "globalThis" ||
  chain[0] === "window" ||
  chain[0] === "self" ||
  chain[0] === "global"
    ? chain.slice(1)
    : chain;

const tsRootIdent = (
  node: unknown,
  isGlobal: (name: string) => boolean = () => true
): string | undefined => {
  let cur = unwrapTs(node);
  while (isRec(cur)) {
    const t = strProp(cur, "type");
    if (t === "Identifier") return strProp(cur, "name");
    if (t === "MemberExpression") cur = unwrapTs(cur["object"]);
    else if (t === "ChainExpression") cur = unwrapTs(cur["expression"]);
    else if (t === "CallExpression") {
      const chain = tsMemberChain(cur["callee"]);
      const name = chain === undefined ? "" : A.join(stripJsGlobal(chain), ".");
      if (
        (name === "BigInt" || name === "Number") &&
        isGlobal(chain?.[0] ?? "") &&
        listProp(cur, "arguments").length === 1
      ) {
        cur = unwrapTs(listProp(cur, "arguments")[0]);
      } else return undefined;
    } else return undefined;
  }
  return undefined;
};

const tsPatternNames = (pat: unknown, out: Array<string>): void => {
  if (!isRec(pat)) return;
  const t = strProp(pat, "type");
  if (t === "Identifier") {
    const n = strProp(pat, "name");
    if (n !== undefined) out.push(n);
    return;
  }
  if (t === "AssignmentPattern") {
    tsPatternNames(pat["left"], out);
    return;
  }
  if (t === "RestElement") {
    tsPatternNames(pat["argument"], out);
    return;
  }
  if (t === "ArrayPattern") {
    for (const el of listProp(pat, "elements")) tsPatternNames(el, out);
    return;
  }
  if (t === "ObjectPattern") {
    for (const prop of listProp(pat, "properties")) {
      if (!isRec(prop)) continue;
      if (prop["type"] === "RestElement") tsPatternNames(prop["argument"], out);
      else tsPatternNames(prop["value"], out);
    }
    return;
  }
  if (t === "TSParameterProperty") tsPatternNames(pat["parameter"], out);
};

const enumMembers = (decl: AstNode): ReadonlyArray<unknown> =>
  isRec(decl["body"])
    ? listProp(decl["body"], "members")
    : listProp(decl, "members");

const TS_FUNCTIONS = new Set([
  "FunctionDeclaration",
  "FunctionExpression",
  "ArrowFunctionExpression",
  "ClassDeclaration",
  "ClassExpression",
]);

const TS_VALUE_GLOBALS = new Set([
  "Array",
  "BigInt",
  "Boolean",
  "JSON",
  "Map",
  "Math",
  "Number",
  "Object",
  "Set",
  "String",
  "parseFloat",
  "parseInt",
  "structuredClone",
]);

const PROMISE_METHODS = new Set(["catch", "finally", "then"]);

const TS_MUTATORS = new Set([
  "Object.assign",
  "Object.defineProperties",
  "Object.defineProperty",
  "Object.setPrototypeOf",
  "Reflect.defineProperty",
  "Reflect.set",
  "Reflect.setPrototypeOf",
]);

const tsMutatedNames = (root: unknown): ReadonlySet<string> => {
  const out: Array<string> = [];
  const target = (node: unknown): void => {
    tsPatternNames(node, out);
    const name = tsRootIdent(node);
    if (name !== undefined) out.push(name);
    if (isRec(node) && Str.endsWith("Pattern")(strProp(node, "type") ?? ""))
      for (const child of jsChildren(node)) target(child);
  };
  const visit = (node: AstNode): void => {
    const t = strProp(node, "type");
    if (t === "AssignmentExpression") target(node["left"]);
    else if (t === "UpdateExpression") target(node["argument"]);
    else if (t === "ForOfStatement" || t === "ForInStatement")
      target(node["left"]);
    else if (t === "VariableDeclaration" && node["kind"] === "var")
      for (const d of listProp(node, "declarations"))
        target(isRec(d) ? d["id"] : undefined);
    else if (t === "CallExpression") {
      const chain = tsMemberChain(node["callee"]);
      if (
        chain !== undefined &&
        TS_MUTATORS.has(A.join(stripJsGlobal(chain), "."))
      )
        target(listProp(node, "arguments")[0]);
    }
    for (const child of jsChildren(node)) visit(child);
  };
  if (isRec(root)) visit(root);
  return new Set(out);
};

const analyzeTsSource = (input: {
  readonly file: string;
  readonly source: string;
  readonly language: "typescript" | "javascript";
  readonly policy: C.ResolvedZeroMagicConstantPolicy;
}): ReadonlyArray<C.ZeroMagicConstantFinding> => {
  const { file, source, language, policy } = input;
  const starts = lineStarts(source);
  const parseOnce = (filename: string) => {
    try {
      const parsed = parse(source, tsParserOptions(filename, language));
      return { ok: true as const, parsed };
    } catch (error) {
      return { ok: false as const, error };
    }
  };
  let attempt = parseOnce(file);
  if (
    language === "javascript" &&
    /\.js$/iu.test(file) &&
    (!attempt.ok || attempt.parsed.errors.length > 0)
  ) {
    const jsxAttempt = parseOnce(`${file}x`);
    if (jsxAttempt.ok && jsxAttempt.parsed.errors.length === 0)
      attempt = jsxAttempt;
  }
  if (!attempt.ok) {
    const err = attempt.error;
    const pos = isRec(err) && typeof err["pos"] === "number" ? err["pos"] : 0;
    const span = makeSpanFromOffsets(
      starts,
      pos,
      Math.min(source.length, pos + 1)
    );
    const msg = err instanceof Error ? err.message : String(err);
    return [
      {
        code: "unparseable-source",
        file,
        span,
        line: span.line,
        column: span.column,
        expression: "<syntax-error>",
        category: "syntax-or-target",
        message: `Unparseable ${language} source: ${msg}`,
      },
    ];
  }
  if (attempt.parsed.errors.length > 0) {
    const first = attempt.parsed.errors[0];
    const pos =
      isRec(first) && typeof first["pos"] === "number" ? first["pos"] : 0;
    const span = makeSpanFromOffsets(
      starts,
      pos,
      Math.min(source.length, pos + 1)
    );
    const msg =
      first !== undefined && typeof first.message === "string"
        ? first.message
        : "syntax error";
    return [
      {
        code: "unparseable-source",
        file,
        span,
        line: span.line,
        column: span.column,
        expression: "<syntax-error>",
        category: "syntax-or-target",
        message: `Unparseable ${language} source: ${msg}`,
      },
    ];
  }

  const findings: Array<C.ZeroMagicConstantFinding> = [];
  const emitted = new Set<string>();
  const settled = new Set<unknown>();
  const scopes = new ScopeStack();
  const program = attempt.parsed.program;
  const mutated = tsMutatedNames(program);
  const isGlobal = (name: string): boolean => scopes.get(name) === undefined;

  const globalCallee = (callee: unknown): string => {
    const chain = tsMemberChain(callee);
    return chain === undefined || !isGlobal(chain[0] ?? "")
      ? ""
      : A.join(stripJsGlobal(chain), ".");
  };

  const moduleProvenance = (specifier: string | undefined): Provenance =>
    specifier !== undefined && isTrustedTsModule({ file, specifier, policy })
      ? "verified"
      : "unverified";

  const nameProvenance = (name: string): Provenance => {
    const prov =
      scopes.get(name)?.prov ?? (name === "undefined" ? "input" : "unverified");
    if (prov === "unset") return "unverified";
    return mutated.has(name) ? meetProvenance([prov, "input"]) : prov;
  };

  const loaderRole = (node: unknown): LoaderRole | undefined => {
    const cur = unwrapTs(node);
    if (!isRec(cur)) return undefined;
    const t = strProp(cur, "type");
    if (t === "ChainExpression") return loaderRole(cur["expression"]);
    if (t === "AwaitExpression") return loaderRole(cur["argument"]);
    if (t === "ImportExpression") return loaderModuleRole(cur["source"]);
    if (t === "Identifier") {
      const name = strProp(cur, "name") ?? "";
      const binding = scopes.get(name);
      return binding?.role ?? loaderNameRole(binding?.path?.at(-1) ?? name);
    }
    if (t === "MemberExpression") {
      const key = tsPropertyName(cur);
      const host = strProp(unwrapTs(cur["object"]), "name") ?? "";
      return key === undefined && LOADER_HOSTS.has(host) && isGlobal(host)
        ? "loader"
        : loaderMemberRole(loaderRole(cur["object"]), key);
    }
    if (t !== "CallExpression") return undefined;
    if (isRequireCallee(cur["callee"]))
      return loaderModuleRole(listProp(cur, "arguments")[0]);
    const callee = unwrapTs(cur["callee"]);
    const method = tsPropertyName(callee);
    if (method === "getBuiltinModule") return "namespace";
    const inner = isRec(callee) ? loaderRole(callee["object"]) : undefined;
    if (method === "bind") return inner;
    const isForwarded = method === "call" || method === "apply";
    return loaderRole(callee) === "factory" ||
      (isForwarded && inner === "factory")
      ? "loader"
      : undefined;
  };

  const isRequireCallee = (callee: unknown): boolean => {
    const cur = unwrapTs(callee);
    const method = tsPropertyName(cur);
    return (
      loaderRole(cur) === "loader" ||
      ((method === "call" || method === "apply") &&
        isRec(cur) &&
        loaderRole(cur["object"]) === "loader")
    );
  };

  const callProvenance = (node: AstNode): Provenance => {
    const callee = unwrapTs(node["callee"]);
    const args = listProp(node, "arguments");
    const chain = tsMemberChain(callee);
    if (isRequireCallee(callee)) {
      const loader = A.join(stripJsGlobal(chain ?? []), ".");
      return (loader === "require" || loader === "module.require") &&
        isGlobal(chain?.[0] ?? "")
        ? moduleProvenance(tsStaticString(args[0]))
        : "unverified";
    }
    if (chain === undefined)
      return isRec(callee) && callee["type"] === "MemberExpression"
        ? meetProvenance(["input", provenanceOf(callee["object"])])
        : meetProvenance(["input", provenanceOf(callee)]);
    const root = chain[0] ?? "";
    const binding = scopes.get(root);
    if (binding === undefined) {
      return TS_VALUE_GLOBALS.has(stripJsGlobal(chain)[0] ?? "") &&
        !A.some(args, (arg) => tsStaticString(arg) !== undefined)
        ? meetAll(A.map(args, provenanceOf))
        : "unverified";
    }
    const prov = nameProvenance(root);
    const path =
      binding.path === undefined && chain.length === 1
        ? []
        : [...(binding.path ?? [root]), ...chain.slice(1)];
    return prov === "verified" && isLiveStateCall({ path, policy })
      ? "verified"
      : meetProvenance(["input", prov]);
  };

  const provenanceOf = (node: unknown): Provenance => {
    const cur = unwrapTs(node);
    if (!isRec(cur)) return "input";
    const t = strProp(cur, "type") ?? "";
    if (t === "Identifier") return nameProvenance(strProp(cur, "name") ?? "");
    if (t === "MemberExpression") return provenanceOf(cur["object"]);
    if (t === "ChainExpression") return provenanceOf(cur["expression"]);
    if (t === "AwaitExpression" || t === "YieldExpression")
      return provenanceOf(cur["argument"]);
    if (t === "CallExpression" || t === "NewExpression")
      return callProvenance(cur);
    if (t === "ImportExpression")
      return moduleProvenance(tsStaticString(cur["source"]));
    if (t === "Literal" || t === "ThisExpression" || TS_FUNCTIONS.has(t))
      return "input";
    if (t === "ConditionalExpression")
      return meetAll([
        provenanceOf(cur["consequent"]),
        provenanceOf(cur["alternate"]),
      ]);
    if (t === "Property") return provenanceOf(cur["value"]);
    if (t === "AssignmentExpression") return provenanceOf(cur["right"]);
    if (t === "SequenceExpression")
      return provenanceOf(listProp(cur, "expressions").at(-1));
    if (t === "TaggedTemplateExpression" || t === "MetaProperty")
      return "unverified";
    return meetAll(A.map(jsChildren(cur), provenanceOf));
  };

  const isExternalRoot = (name: string): boolean =>
    scopes.get(name)?.external === true &&
    nameProvenance(name) === "unverified";

  const isUnverifiedRoot = (name: string): boolean =>
    isExternalRoot(name) ||
    (isTrustedRoot({ name, policy }) && nameProvenance(name) === "unverified");

  const isModuleLoad = (node: unknown): boolean => {
    const cur = unwrapTs(node);
    if (!isRec(cur)) return false;
    const t = strProp(cur, "type");
    if (t === "AwaitExpression") return isModuleLoad(cur["argument"]);
    if (t === "ChainExpression") return isModuleLoad(cur["expression"]);
    if (t === "MemberExpression") return isModuleLoad(cur["object"]);
    return (
      t === "ImportExpression" ||
      (t === "CallExpression" && isRequireCallee(cur["callee"]))
    );
  };

  const isExternalLoad = (node: unknown): boolean =>
    isModuleLoad(node) && provenanceOf(node) === "unverified";

  const patternProvenance = (
    pat: unknown,
    prov: Provenance
  ): ReadonlyArray<readonly [string, Provenance]> => {
    if (!isRec(pat)) return [];
    const t = strProp(pat, "type");
    if (t === "Identifier") return [[strProp(pat, "name") ?? "", prov]];
    if (t === "AssignmentPattern")
      return patternProvenance(
        pat["left"],
        meetProvenance([prov, provenanceOf(pat["right"])])
      );
    if (t === "RestElement") return patternProvenance(pat["argument"], prov);
    if (t === "TSParameterProperty")
      return patternProvenance(pat["parameter"], prov);
    if (t === "Property") return patternProvenance(pat["value"], prov);
    if (t === "ArrayPattern" || t === "ObjectPattern")
      return A.flatMap(
        listProp(pat, t === "ArrayPattern" ? "elements" : "properties"),
        (child) => patternProvenance(child, prov)
      );
    return [];
  };

  const patternRoles = (
    pat: unknown,
    role: LoaderRole | undefined
  ): ReadonlyArray<readonly [string, LoaderRole | undefined]> => {
    if (!isRec(pat)) return [];
    const t = strProp(pat, "type");
    if (t === "Identifier") return [[strProp(pat, "name") ?? "", role]];
    if (t === "AssignmentPattern") return patternRoles(pat["left"], role);
    if (t === "RestElement") return patternRoles(pat["argument"], role);
    if (t === "ArrayPattern")
      return A.flatMap(listProp(pat, "elements"), (element) =>
        patternRoles(element, loaderMemberRole(role, "0"))
      );
    return A.flatMap(listProp(pat, "properties"), (prop) => {
      if (!isRec(prop)) return [];
      if (prop["type"] === "RestElement") return patternRoles(prop, role);
      return patternRoles(
        prop["value"],
        loaderMemberRole(role, tsPatternKey(prop))
      );
    });
  };

  const bindPattern = (pat: unknown, init: unknown): boolean => {
    let changed = false;
    const external = isModuleLoad(init);
    const roles = new Map(patternRoles(pat, loaderRole(init)));
    for (const [name, prov] of patternProvenance(pat, provenanceOf(init)))
      changed =
        scopes.set(name, {
          kind: bindingKindForInit(name, init),
          prov,
          external,
          role: roles.get(name),
        }) || changed;
    return changed;
  };

  const declarePattern = (pat: unknown, prov: Provenance): void => {
    for (const [name, met] of patternProvenance(pat, prov))
      scopes.set(name, { kind: "dynamic", prov: met });
  };

  const spanOf = (node: AstNode): C.ZeroMagicConstantSpan => {
    const s = numProp(node, "start") ?? 0;
    const e = numProp(node, "end") ?? s;
    return makeSpanFromOffsets(starts, s, e);
  };

  const textOf = (node: AstNode): string => {
    const s = numProp(node, "start") ?? 0;
    const e = numProp(node, "end") ?? s;
    return clipExpr(Str.slice(s, e)(source));
  };

  const emit = (
    node: AstNode,
    code: C.ZeroMagicConstantViolationCode,
    contextName: string | undefined,
    message: string
  ): void => {
    settled.add(node);
    const span = spanOf(node);
    const expr = textOf(node);
    const key = `${String(span.start)}:${String(span.end)}:${code}`;
    if (emitted.has(key)) return;
    emitted.add(key);
    findings.push({
      code,
      file,
      span,
      line: span.line,
      column: span.column,
      expression: expr,
      category: inferCategory(contextName, expr),
      message,
    });
  };

  const isAllowedBase10LivePow = (
    baseNode: unknown,
    expNode: unknown
  ): boolean => {
    const baseRaw = tsNumericRaw(baseNode, source);
    if (baseRaw === undefined || !TS_BASE10_RE.test(Str.trim(baseRaw)))
      return false;
    const expClass = classifyExpr(expNode);
    if (expClass.kind !== "dynamic") return false;
    const root = tsRootIdent(expNode, isGlobal);
    return (
      root !== undefined &&
      isTrustedRoot({ name: root, policy }) &&
      nameProvenance(root) === "verified"
    );
  };

  const classifyExpr = (node: unknown): ExprClass => {
    if (!isRec(node)) return { kind: "dynamic" };
    const t = strProp(node, "type") ?? "";
    if (TS_WRAPPERS.has(t)) return classifyExpr(node["expression"]);
    if (t === "SequenceExpression") {
      const exprs = listProp(node, "expressions");
      const last = exprs[exprs.length - 1];
      return classifyExpr(last);
    }
    const rawNum = tsNumericRaw(node, source);
    if (rawNum !== undefined)
      return classifyNumericRaw(rawNum, "ts", policy.allowedTrivialIdentities);
    if (t === "UnaryExpression") {
      const op = strProp(node, "operator") ?? "";
      const arg = node["argument"];
      if (op === "-") {
        const directRaw = tsNumericRaw(arg, source);
        if (directRaw !== undefined) {
          if (
            HEX_BIN_OCT_RE.test(Str.trim(directRaw)) ||
            SCI_RE.test(Str.trim(directRaw)) ||
            LEADING_ZERO_INT_RE.test(Str.trim(directRaw)) ||
            isCanonicalZero(directRaw, "ts")
          )
            return { kind: "magic", code: "obfuscated-constant-expression" };
          if (isCanonicalOne(directRaw, "ts")) {
            return policy.allowedTrivialIdentities.has("-1")
              ? { kind: "trivial", identity: "-1" }
              : { kind: "magic", code: "hardcoded-magic-constant" };
          }
          return { kind: "magic", code: "hardcoded-magic-constant" };
        }
        const inner = classifyExpr(arg);
        if (inner.kind === "trivial" || inner.kind === "magic")
          return { kind: "magic", code: "obfuscated-constant-expression" };
        if (tsStaticString(arg) !== undefined)
          return { kind: "magic", code: "obfuscated-constant-expression" };
        return { kind: "dynamic" };
      }
      if (op === "+" || op === "~") {
        const inner = classifyExpr(arg);
        if (
          inner.kind === "trivial" ||
          inner.kind === "magic" ||
          tsStaticString(arg) !== undefined
        )
          return { kind: "magic", code: "obfuscated-constant-expression" };
        return { kind: "dynamic" };
      }
      return { kind: "dynamic" };
    }
    if (t === "BinaryExpression") {
      const op = strProp(node, "operator") ?? "";
      if (op === "**" && isAllowedBase10LivePow(node["left"], node["right"]))
        return { kind: "dynamic" };
      if (TS_FOLD_OPS.has(op)) {
        const l = classifyExpr(node["left"]);
        const r = classifyExpr(node["right"]);
        if (
          (l.kind === "trivial" || l.kind === "magic") &&
          (r.kind === "trivial" || r.kind === "magic")
        )
          return { kind: "magic", code: "obfuscated-constant-expression" };
      }
      return { kind: "dynamic" };
    }
    if (t === "CallExpression") {
      const calleeName = globalCallee(node["callee"]);
      const args = listProp(node, "arguments");
      if (
        calleeName === "Math.pow" &&
        args.length === 2 &&
        isAllowedBase10LivePow(args[0], args[1])
      )
        return { kind: "dynamic" };
      if (TS_COERCE_CALLEES.has(calleeName) && args.length >= 1) {
        const first = args[0];
        if (tsStaticString(first) !== undefined)
          return { kind: "magic", code: "obfuscated-constant-expression" };
        const fc = classifyExpr(first);
        if (fc.kind === "magic") {
          if (
            fc.code === "untrusted-config-source" ||
            fc.code === "aliased-magic-constant"
          )
            return fc;
          return { kind: "magic", code: "obfuscated-constant-expression" };
        }
        if (fc.kind === "trivial")
          return { kind: "trivial", identity: fc.identity };
      }
      if (Str.startsWith("Math.")(calleeName) && args.length > 0) {
        const allConst = A.every(args, (a) => {
          const c = classifyExpr(a);
          return c.kind === "trivial" || c.kind === "magic";
        });
        if (allConst)
          return { kind: "magic", code: "obfuscated-constant-expression" };
      }
      return { kind: "dynamic" };
    }
    if (t === "Identifier") {
      const name = strProp(node, "name") ?? "";
      const b = scopes.kind(name);
      if (b === "trivial") return { kind: "trivial", identity: "1" };
      if (b === "shadowed-config")
        return { kind: "magic", code: "untrusted-config-source" };
      if (b === "magic")
        return { kind: "magic", code: "aliased-magic-constant" };
      return { kind: "dynamic" };
    }
    if (t === "MemberExpression") {
      let propName: string | undefined;
      if (node["computed"] === true) {
        propName = tsStaticString(node["property"]);
      } else if (isRec(node["property"])) {
        propName = strProp(node["property"], "name");
      }
      if (propName === "length") {
        const obj = unwrapTs(node["object"]);
        if (
          tsStaticString(obj) !== undefined ||
          (isRec(obj) && obj["type"] === "ArrayExpression")
        )
          return { kind: "magic", code: "obfuscated-constant-expression" };
      }
      const root = tsRootIdent(node["object"]);
      if (root !== undefined) {
        const b = scopes.kind(root);
        if (b === "shadowed-config")
          return { kind: "magic", code: "untrusted-config-source" };
        if (b === "magic")
          return { kind: "magic", code: "aliased-magic-constant" };
      }
      const objCls = classifyExpr(node["object"]);
      if (objCls.kind === "constant-container")
        return { kind: "magic", code: "obfuscated-constant-expression" };
      return { kind: "dynamic" };
    }
    if (t === "ArrayExpression") {
      const hasMagic = A.some(listProp(node, "elements"), (el) => {
        const c = classifyExpr(el);
        return c.kind === "magic" || c.kind === "constant-container";
      });
      return hasMagic ? { kind: "constant-container" } : { kind: "dynamic" };
    }
    if (t === "ObjectExpression") {
      const hasMagic = A.some(listProp(node, "properties"), (prop) => {
        if (!isRec(prop)) return false;
        const val =
          prop["type"] === "SpreadElement" ? prop["argument"] : prop["value"];
        const c = classifyExpr(val);
        return c.kind === "magic" || c.kind === "constant-container";
      });
      return hasMagic ? { kind: "constant-container" } : { kind: "dynamic" };
    }
    if (t === "ConditionalExpression") {
      const c1 = classifyExpr(node["consequent"]);
      const c2 = classifyExpr(node["alternate"]);
      if (
        (c1.kind === "trivial" || c1.kind === "magic") &&
        (c2.kind === "trivial" || c2.kind === "magic") &&
        (c1.kind === "magic" || c2.kind === "magic")
      )
        return { kind: "magic", code: "obfuscated-constant-expression" };
      return { kind: "dynamic" };
    }
    return { kind: "dynamic" };
  };

  const bindingKindForInit = (name: string, init: unknown): BindingKind => {
    const cls = classifyExpr(init);
    if (cls.kind === "trivial") return "trivial";
    if (cls.kind === "magic" || cls.kind === "constant-container") {
      return isTrustedRoot({ name, policy }) ? "shadowed-config" : "magic";
    }
    return "dynamic";
  };

  const enumBinding = (decl: AstNode, name: string): Binding => {
    const hasMagicMember = A.some(enumMembers(decl), (m) => {
      const init = isRec(m) ? m["initializer"] : undefined;
      return (
        init !== null &&
        init !== undefined &&
        classifyExpr(init).kind !== "trivial"
      );
    });
    const magic = isTrustedRoot({ name, policy }) ? "shadowed-config" : "magic";
    return { kind: hasMagicMember ? magic : "dynamic", prov: "input" };
  };

  const prebindBlockDecls = (stmts: ReadonlyArray<unknown>): void => {
    const vars: Array<AstNode> = [];
    const enums: Array<AstNode> = [];
    for (const stmt of stmts) {
      if (!isRec(stmt)) continue;
      const decl = Str.startsWith("Export")(strProp(stmt, "type") ?? "")
        ? stmt["declaration"]
        : stmt;
      if (!isRec(decl)) continue;
      const t = strProp(decl, "type") ?? "";
      if (t === "VariableDeclaration") {
        for (const d of listProp(decl, "declarations")) {
          if (!isRec(d)) continue;
          declarePattern(d["id"], "unset");
          if (d["init"] !== null && d["init"] !== undefined) vars.push(d);
        }
        continue;
      }
      const name = strProp(decl["id"], "name");
      if (name === undefined) continue;
      if (t === "TSEnumDeclaration") enums.push(decl);
      else if (TS_FUNCTIONS.has(t) || t === "TSModuleDeclaration")
        scopes.set(name, { kind: "dynamic", prov: "input" });
      else if (t === "TSImportEqualsDeclaration") {
        const ref = decl["moduleReference"];
        scopes.set(name, {
          kind: "dynamic",
          prov: isRec(ref)
            ? moduleProvenance(tsStaticString(ref["expression"]))
            : "unverified",
          external: true,
          role: isRec(ref) ? loaderModuleRole(ref["expression"]) : undefined,
          path: [],
        });
      }
    }
    for (let pass = 0; pass < 16; pass += 1) {
      let changed = false;
      for (const d of vars)
        changed = bindPattern(d["id"], d["init"]) || changed;
      for (const d of enums) {
        const name = strProp(d["id"], "name") ?? "";
        changed = scopes.set(name, enumBinding(d, name)) || changed;
      }
      if (!changed) break;
    }
  };

  const bindImports = (stmts: ReadonlyArray<unknown>): void => {
    for (const stmt of stmts) {
      if (!isRec(stmt) || stmt["type"] !== "ImportDeclaration") continue;
      const prov = moduleProvenance(tsStaticString(stmt["source"]));
      const isNodeModule = NODE_MODULE.has(
        tsStaticString(stmt["source"]) ?? ""
      );
      for (const spec of listProp(stmt, "specifiers")) {
        if (!isRec(spec)) continue;
        const name = strProp(spec["local"], "name");
        if (name === undefined) continue;
        const imported =
          strProp(spec["imported"], "name") ?? tsStaticString(spec["imported"]);
        scopes.set(name, {
          kind: "dynamic",
          prov,
          external: true,
          role: isNodeModule
            ? loaderMemberRole("namespace", imported ?? "default")
            : undefined,
          path:
            spec["type"] === "ImportNamespaceSpecifier"
              ? []
              : [imported ?? "default"],
        });
      }
    }
  };

  const inspectPattern = (root: unknown, ctxName: string | undefined): void => {
    visitJsPattern({
      pattern: root,
      visitor: {
        decorator: (node) => {
          inspectExpr(node, ctxName);
        },
        initializer: (pat) => {
          const names: Array<string> = [];
          tsPatternNames(pat["left"], names);
          inspectExpr(pat["right"], names[0] ?? ctxName);
        },
        key: (pat) => {
          inspectKey(pat, ctxName);
        },
        target: (node) => {
          inspectExpr(node, ctxName);
        },
      },
    });
  };

  const inspectKey = (owner: AstNode, ctxName: string | undefined): void => {
    if (
      owner["computed"] === true ||
      tsNumericRaw(owner["key"], source) !== undefined
    )
      inspectExpr(owner["key"], ctxName);
  };

  const emitExternalLoad = (
    node: unknown,
    ctxName: string | undefined
  ): void => {
    if (isRec(node))
      emit(
        node,
        "untrusted-config-source",
        ctxName ?? textOf(node),
        `Value ${textOf(node)} is loaded from a module without governed provenance`
      );
  };

  const refuseOpaqueKeys = (
    pat: unknown,
    role: LoaderRole | undefined,
    ctxName: string | undefined
  ): void => {
    if (!isRec(pat) || role === undefined) return;
    const t = strProp(pat, "type");
    if (t === "AssignmentPattern") refuseOpaqueKeys(pat["left"], role, ctxName);
    if (t === "RestElement") {
      emitExternalLoad(pat, ctxName);
      return;
    }
    for (const element of listProp(pat, "elements"))
      refuseOpaqueKeys(element, loaderMemberRole(role, "0"), ctxName);
    for (const prop of listProp(pat, "properties")) {
      if (!isRec(prop)) continue;
      if (prop["type"] === "RestElement") {
        refuseOpaqueKeys(prop, role, ctxName);
        continue;
      }
      const key = tsPatternKey(prop);
      if (key === undefined) emitExternalLoad(prop, ctxName);
      refuseOpaqueKeys(prop["value"], loaderMemberRole(role, key), ctxName);
    }
  };

  const inspectLoad = (node: unknown, ctxName: string | undefined): void => {
    const cur = unwrapTs(node);
    if (!isRec(cur)) return;
    const t = strProp(cur, "type") ?? "";
    if (t === "Identifier") return;
    if (t === "AwaitExpression") inspectLoad(cur["argument"], ctxName);
    else if (t === "ChainExpression") inspectLoad(cur["expression"], ctxName);
    else if (t === "MemberExpression") {
      inspectLoad(cur["object"], ctxName);
      if (cur["computed"] === true) inspectExpr(cur["property"], ctxName);
      if (
        loaderRole(cur["object"]) !== undefined &&
        tsPropertyName(cur) === undefined
      )
        emitExternalLoad(cur, ctxName);
    } else if (t === "CallExpression") {
      inspectCallee(cur["callee"], ctxName);
      for (const arg of listProp(cur, "arguments")) inspectExpr(arg, ctxName);
    } else if (t === "ImportExpression") {
      inspectExpr(cur["source"], ctxName);
      inspectExpr(cur["options"], ctxName);
    } else inspectExpr(cur, ctxName);
  };

  const inspectCallee = (
    callee: unknown,
    ctxName: string | undefined
  ): void => {
    const inner = unwrapTs(callee);
    const method = tsPropertyName(inner);
    const isOpaqueKey =
      isRec(inner) && inner["computed"] === true && method === undefined;
    const settles =
      isOpaqueKey || (method !== undefined && PROMISE_METHODS.has(method));
    if (isRequireCallee(callee) || loaderRole(callee) !== undefined) {
      inspectLoad(callee, ctxName);
      return;
    }
    if (isExternalLoad(callee)) {
      if (settles) emitExternalLoad(callee, ctxName);
      inspectLoad(callee, ctxName);
      return;
    }
    const chain = tsMemberChain(callee) ?? [];
    const name = chain[0] ?? "";
    const callable =
      chain.length === 1
        ? isUnverifiedRoot(name)
        : !settles && isExternalRoot(name) && !isTrustedRoot({ name, policy });
    if (!callable) inspectExpr(callee, ctxName);
  };

  const inspectExpr = (node: unknown, ctxName: string | undefined): void => {
    if (!isRec(node)) return;
    const t = strProp(node, "type") ?? "";
    if (JS_TYPE_ONLY.has(t)) return;

    if (TS_WRAPPERS.has(t)) {
      const inner = node["expression"];
      const cls = classifyExpr(inner);
      if (t === "ParenthesizedExpression" && cls.kind === "magic") {
        inspectExpr(inner, ctxName);
        return;
      }
      inspectExpr(inner, ctxName);
      return;
    }

    const rawNum = tsNumericRaw(node, source);
    if (rawNum !== undefined) {
      settled.add(node);
      const cls = classifyNumericRaw(
        rawNum,
        "ts",
        policy.allowedTrivialIdentities
      );
      if (cls.kind === "magic") {
        emit(
          node,
          cls.code,
          ctxName,
          cls.code === "obfuscated-constant-expression"
            ? `Obfuscated numeric literal ${textOf(node)} in declared money/risk math path`
            : `Hardcoded numeric constant ${textOf(node)} in declared money/risk math path`
        );
      }
      return;
    }

    if (isExternalLoad(node) || loaderRole(node) !== undefined) {
      emitExternalLoad(node, ctxName);
      inspectLoad(node, ctxName);
      return;
    }

    if (t === "UnaryExpression") {
      const op = strProp(node, "operator") ?? "";
      const arg = node["argument"];
      if (op === "-") {
        const directRaw = tsNumericRaw(arg, source);
        if (directRaw !== undefined) {
          settled.add(arg);
          const cls = classifyExpr(node);
          if (cls.kind === "magic") {
            emit(
              node,
              cls.code,
              ctxName,
              cls.code === "obfuscated-constant-expression"
                ? `Obfuscated unary numeric constant ${textOf(node)} in declared money/risk math path`
                : `Hardcoded negative constant ${textOf(node)} in declared money/risk math path`
            );
          }
          return;
        }
        const cls = classifyExpr(node);
        if (cls.kind === "magic") {
          emit(
            node,
            cls.code,
            ctxName,
            `Obfuscated unary constant expression ${textOf(node)} in declared money/risk math path`
          );
          return;
        }
        inspectExpr(arg, ctxName);
        return;
      }
      if (op === "+" || op === "~") {
        const cls = classifyExpr(node);
        if (cls.kind === "magic") {
          emit(
            node,
            cls.code,
            ctxName,
            `Obfuscated unary constant expression ${textOf(node)} in declared money/risk math path`
          );
          return;
        }
        inspectExpr(arg, ctxName);
        return;
      }
      inspectExpr(arg, ctxName);
      return;
    }

    if (t === "BinaryExpression") {
      const op = strProp(node, "operator") ?? "";
      if (op === "**" && isAllowedBase10LivePow(node["left"], node["right"])) {
        inspectExpr(node["right"], ctxName);
        settled.add(node["left"]);
        return;
      }
      if (TS_FOLD_OPS.has(op)) {
        const l = classifyExpr(node["left"]);
        const r = classifyExpr(node["right"]);
        if (
          (l.kind === "trivial" || l.kind === "magic") &&
          (r.kind === "trivial" || r.kind === "magic")
        ) {
          emit(
            node,
            "obfuscated-constant-expression",
            ctxName,
            `Constant-folded expression ${textOf(node)} in declared money/risk math path`
          );
          if (
            l.kind === "magic" &&
            (l.code === "untrusted-config-source" ||
              l.code === "aliased-magic-constant")
          )
            inspectExpr(node["left"], ctxName);
          if (
            r.kind === "magic" &&
            (r.code === "untrusted-config-source" ||
              r.code === "aliased-magic-constant")
          )
            inspectExpr(node["right"], ctxName);
          return;
        }
      }
      inspectExpr(node["left"], ctxName);
      if (op === "instanceof") inspectCallee(node["right"], ctxName);
      else inspectExpr(node["right"], ctxName);
      return;
    }

    if (t === "CallExpression") {
      const calleeName = globalCallee(node["callee"]);
      const args = listProp(node, "arguments");
      if (
        calleeName === "Math.pow" &&
        args.length === 2 &&
        isAllowedBase10LivePow(args[0], args[1])
      ) {
        inspectExpr(args[1], ctxName);
        settled.add(args[0]);
        return;
      }
      if (TS_COERCE_CALLEES.has(calleeName) && args.length >= 1) {
        const first = args[0];
        if (tsStaticString(first) !== undefined) {
          emit(
            node,
            "obfuscated-constant-expression",
            ctxName,
            `String-coerced numeric constant ${textOf(node)} in declared money/risk math path`
          );
          return;
        }
        const fc = classifyExpr(first);
        if (fc.kind === "magic") {
          if (
            fc.code === "aliased-magic-constant" ||
            fc.code === "untrusted-config-source"
          ) {
            inspectExpr(first, ctxName);
            return;
          }
          emit(
            node,
            "obfuscated-constant-expression",
            ctxName,
            `Obfuscated constant coercion ${textOf(node)} in declared money/risk math path`
          );
          return;
        }
      }
      if (Str.startsWith("Math.")(calleeName) && args.length > 0) {
        const allConst = A.every(args, (a) => {
          const c = classifyExpr(a);
          return c.kind === "trivial" || c.kind === "magic";
        });
        if (allConst) {
          emit(
            node,
            "obfuscated-constant-expression",
            ctxName,
            `Constant-folded math call ${textOf(node)} in declared money/risk math path`
          );
          return;
        }
      }
      inspectCallee(node["callee"], ctxName);
      for (const a of args) inspectExpr(a, ctxName);
      return;
    }

    if (t === "Identifier") {
      const name = strProp(node, "name") ?? "";
      const b = scopes.kind(name);
      if (b === "shadowed-config") {
        emit(
          node,
          "untrusted-config-source",
          ctxName ?? name,
          `Locally shadowed config/state binding ${name} initialized from hardcoded constant`
        );
      } else if (b === "magic") {
        emit(
          node,
          "aliased-magic-constant",
          ctxName ?? name,
          `Aliased magic constant identifier ${name} used in declared money/risk math path`
        );
      } else if (isUnverifiedRoot(name)) {
        emit(
          node,
          "untrusted-config-source",
          ctxName ?? name,
          `Config/state binding ${name} has no governed import or live-state call provenance`
        );
      }
      return;
    }

    if (t === "MemberExpression") {
      let propName: string | undefined;
      if (node["computed"] === true) {
        propName = tsStaticString(node["property"]);
      } else if (isRec(node["property"])) {
        propName = strProp(node["property"], "name");
      }
      if (propName === "length") {
        const obj = unwrapTs(node["object"]);
        if (
          tsStaticString(obj) !== undefined ||
          (isRec(obj) && obj["type"] === "ArrayExpression")
        ) {
          emit(
            node,
            "obfuscated-constant-expression",
            ctxName,
            `Constant length expression ${textOf(node)} in declared money/risk math path`
          );
          return;
        }
      }
      const root = tsRootIdent(node["object"]);
      if (root !== undefined) {
        const b = scopes.kind(root);
        if (b === "shadowed-config") {
          emit(
            node,
            "untrusted-config-source",
            ctxName ?? textOf(node),
            `Property read ${textOf(node)} from locally shadowed config/state object`
          );
          if (node["computed"] === true) inspectExpr(node["property"], ctxName);
          return;
        }
        if (b === "magic") {
          emit(
            node,
            "aliased-magic-constant",
            ctxName ?? textOf(node),
            `Property read ${textOf(node)} from local magic-constant binding`
          );
          if (node["computed"] === true) inspectExpr(node["property"], ctxName);
          return;
        }
      }
      inspectExpr(node["object"], ctxName);
      if (node["computed"] === true) inspectExpr(node["property"], ctxName);
      return;
    }

    if (t === "AssignmentExpression") {
      const left = node["left"];
      const right = node["right"];
      const leftNames: Array<string> = [];
      tsPatternNames(left, leftNames);
      const nextCtx = leftNames[0] ?? ctxName;
      inspectExpr(right, nextCtx);
      for (const [name, prov] of patternProvenance(left, provenanceOf(right)))
        scopes.assign(name, { kind: bindingKindForInit(name, right), prov });
      inspectPattern(left, ctxName);
      return;
    }

    if (t === "ObjectPattern" || t === "ArrayPattern") {
      inspectPattern(node, ctxName);
      return;
    }

    if (t === "ClassExpression") {
      inspectStatement(node, ctxName);
      return;
    }

    if (t === "FunctionExpression" || t === "ArrowFunctionExpression") {
      const fnName = isRec(node["id"]) ? strProp(node["id"], "name") : ctxName;
      inspectFunction(node, fnName);
      return;
    }

    if (t === "ObjectExpression") {
      for (const prop of listProp(node, "properties")) {
        if (!isRec(prop)) continue;
        if (prop["type"] === "SpreadElement") {
          inspectExpr(prop["argument"], ctxName);
          continue;
        }
        const keyNode = prop["key"];
        const keyName =
          isRec(keyNode) && keyNode["type"] === "Identifier"
            ? strProp(keyNode, "name")
            : undefined;
        inspectKey(prop, ctxName);
        inspectExpr(prop["value"], keyName ?? ctxName);
      }
      return;
    }

    if (t === "ArrayExpression") {
      for (const el of listProp(node, "elements")) inspectExpr(el, ctxName);
      return;
    }

    if (t === "NewExpression") {
      inspectCallee(node["callee"], ctxName);
      for (const a of listProp(node, "arguments")) inspectExpr(a, ctxName);
      return;
    }

    if (t === "TemplateLiteral") {
      for (const ex of listProp(node, "expressions")) inspectExpr(ex, ctxName);
      return;
    }

    for (const child of jsChildren(node)) inspectExpr(child, ctxName);
  };

  const inspectFunction = (fn: AstNode, fnName: string | undefined): void => {
    scopes.push();
    const selfName = strProp(fn["id"], "name");
    if (selfName !== undefined && fn["type"] === "FunctionExpression")
      scopes.set(selfName, { kind: "dynamic", prov: "input" });
    for (const param of listProp(fn, "params")) {
      declarePattern(param, "input");
      inspectPattern(param, fnName);
    }
    const body = fn["body"];
    if (isRec(body) && body["type"] === "BlockStatement") {
      inspectStatements(listProp(body, "body"), fnName);
    } else {
      inspectExpr(body, fnName);
    }
    scopes.pop();
  };

  const inspectStatement = (
    stmt: unknown,
    ctxName: string | undefined
  ): void => {
    if (!isRec(stmt)) return;
    const t = strProp(stmt, "type") ?? "";
    if (JS_TYPE_ONLY.has(t)) return;
    if (t === "ExportNamedDeclaration" || t === "ExportDefaultDeclaration") {
      inspectStatement(stmt["declaration"], ctxName);
      return;
    }
    if (t === "VariableDeclaration") {
      for (const d of listProp(stmt, "declarations")) {
        if (!isRec(d)) continue;
        const names: Array<string> = [];
        tsPatternNames(d["id"], names);
        const init = d["init"];
        const nameHint = names[0] ?? ctxName;
        if (init !== null && init !== undefined) {
          if (isExternalLoad(init) || loaderRole(init) !== undefined)
            inspectLoad(init, nameHint);
          else inspectExpr(init, nameHint);
          bindPattern(d["id"], init);
        } else declarePattern(d["id"], "unset");
        inspectPattern(d["id"], nameHint);
        refuseOpaqueKeys(d["id"], loaderRole(init), nameHint);
      }
      return;
    }
    if (t === "FunctionDeclaration" || t === "TSDeclareFunction") {
      const fnName = isRec(stmt["id"]) ? strProp(stmt["id"], "name") : ctxName;
      inspectFunction(stmt, fnName);
      return;
    }
    if (t === "TSEnumDeclaration") {
      const enumName = isRec(stmt["id"])
        ? strProp(stmt["id"], "name")
        : ctxName;
      for (const member of enumMembers(stmt)) {
        if (!isRec(member)) continue;
        if (member["computed"] === true) inspectExpr(member["id"], enumName);
        const mName = isRec(member["id"])
          ? (strProp(member["id"], "name") ?? enumName)
          : enumName;
        if (
          member["initializer"] !== null &&
          member["initializer"] !== undefined
        )
          inspectExpr(member["initializer"], mName);
      }
      return;
    }
    if (t === "ClassDeclaration" || t === "ClassExpression") {
      const clsName = isRec(stmt["id"]) ? strProp(stmt["id"], "name") : ctxName;
      const body = isRec(stmt["body"]) ? listProp(stmt["body"], "body") : [];
      inspectCallee(stmt["superClass"], clsName);
      for (const d of listProp(stmt, "decorators")) inspectExpr(d, clsName);
      for (const item of body) {
        if (!isRec(item)) continue;
        for (const d of listProp(item, "decorators")) inspectExpr(d, clsName);
        inspectKey(item, clsName);
        const keyNode = item["key"];
        const memberName =
          isRec(keyNode) && keyNode["type"] === "Identifier"
            ? strProp(keyNode, "name")
            : clsName;
        if (
          item["type"] === "PropertyDefinition" ||
          item["type"] === "AccessorProperty"
        ) {
          inspectExpr(item["value"], memberName);
        } else if (
          (item["type"] === "MethodDefinition" ||
            item["type"] === "TSAbstractMethodDefinition") &&
          isRec(item["value"])
        ) {
          inspectFunction(item["value"], memberName);
        } else if (item["type"] === "StaticBlock") {
          scopes.push();
          inspectStatements(listProp(item, "body"), clsName);
          scopes.pop();
        }
      }
      return;
    }
    if (t === "BlockStatement") {
      scopes.push();
      inspectStatements(listProp(stmt, "body"), ctxName);
      scopes.pop();
      return;
    }
    if (t === "ReturnStatement") {
      inspectExpr(stmt["argument"], ctxName);
      return;
    }
    if (t === "ExpressionStatement") {
      if (isModuleLoad(stmt["expression"])) {
        inspectLoad(stmt["expression"], ctxName);
        return;
      }
      inspectExpr(stmt["expression"], ctxName);
      return;
    }
    if (t === "IfStatement") {
      inspectExpr(stmt["test"], ctxName);
      inspectStatement(stmt["consequent"], ctxName);
      inspectStatement(stmt["alternate"], ctxName);
      return;
    }
    if (t === "ForStatement") {
      scopes.push();
      inspectStatement(stmt["init"], ctxName);
      inspectExpr(stmt["test"], ctxName);
      inspectExpr(stmt["update"], ctxName);
      inspectStatement(stmt["body"], ctxName);
      scopes.pop();
      return;
    }
    if (t === "ForOfStatement" || t === "ForInStatement") {
      scopes.push();
      const left = stmt["left"];
      const items = meetProvenance(["input", provenanceOf(stmt["right"])]);
      inspectExpr(stmt["right"], ctxName);
      if (isRec(left) && left["type"] === "VariableDeclaration") {
        inspectStatement(left, ctxName);
        for (const d of listProp(left, "declarations"))
          declarePattern(isRec(d) ? d["id"] : undefined, items);
      } else {
        inspectPattern(left, ctxName);
        for (const [name, prov] of patternProvenance(left, items))
          scopes.assign(name, { kind: "dynamic", prov });
      }
      inspectStatement(stmt["body"], ctxName);
      scopes.pop();
      return;
    }
    if (t === "WhileStatement" || t === "DoWhileStatement") {
      inspectExpr(stmt["test"], ctxName);
      inspectStatement(stmt["body"], ctxName);
      return;
    }
    if (t === "SwitchStatement") {
      inspectExpr(stmt["discriminant"], ctxName);
      scopes.push();
      const cases = A.filter(listProp(stmt, "cases"), isRec);
      prebindBlockDecls(A.flatMap(cases, (c) => listProp(c, "consequent")));
      for (const c of cases) {
        inspectExpr(c["test"], ctxName);
        for (const s of listProp(c, "consequent")) inspectStatement(s, ctxName);
      }
      scopes.pop();
      return;
    }
    if (t === "TryStatement") {
      inspectStatement(stmt["block"], ctxName);
      if (isRec(stmt["handler"])) {
        scopes.push();
        declarePattern(stmt["handler"]["param"], "input");
        inspectPattern(stmt["handler"]["param"], ctxName);
        inspectStatement(stmt["handler"]["body"], ctxName);
        scopes.pop();
      }
      inspectStatement(stmt["finalizer"], ctxName);
      return;
    }
    if (t === "ThrowStatement") {
      inspectExpr(stmt["argument"], ctxName);
      return;
    }
    if (t === "LabeledStatement") {
      inspectStatement(stmt["body"], ctxName);
      return;
    }
    if (t === "BreakStatement" || t === "ContinueStatement") return;
    if (t === "TSModuleDeclaration") {
      const body = stmt["body"];
      if (isRec(body) && body["type"] === "TSModuleBlock") {
        scopes.push();
        inspectStatements(listProp(body, "body"), ctxName);
        scopes.pop();
      } else inspectStatement(body, ctxName);
      return;
    }
    if (t === "TSImportEqualsDeclaration") return;
    inspectExpr(stmt, ctxName);
  };

  const inspectStatements = (
    stmts: ReadonlyArray<unknown>,
    ctxName: string | undefined
  ): void => {
    prebindBlockDecls(stmts);
    for (const stmt of stmts) inspectStatement(stmt, ctxName);
  };

  bindImports(program.body);
  scopes.push();
  inspectStatements(program.body, undefined);
  const audit = (root: AstNode): void => {
    auditSyntax({
      grammar: JS_GRAMMAR,
      root,
      settled,
      unhandled: (node) => {
        emit(
          node,
          "unparseable-source",
          undefined,
          `Unhandled ${language} syntax ${jsKind(node)} in declared money/risk math path`
        );
      },
      unreached: (node) => {
        const hidden = JS_TYPE_ONLY.has(jsKind(node))
          ? jsTypeExpressions(node)
          : [];
        for (const expression of hidden) {
          inspectExpr(expression, undefined);
          audit(expression);
        }
        if (hidden.length === 0)
          emit(
            node,
            "unparseable-source",
            undefined,
            `Numeric constant ${textOf(node)} sits in syntax the analyzer does not inspect`
          );
      },
    });
  };
  audit({ ...program });
  return findings;
};

const RUST_SKIP_TYPES = new Set([
  "line_comment",
  "block_comment",
  "use_declaration",
  "extern_crate_declaration",
  "lifetime",
  "label",
]);

const RUST_INERT_ATTRIBUTES = new Set([
  "allow",
  "cfg",
  "deny",
  "derive",
  "expect",
  "feature",
  "forbid",
  "proc_macro_derive",
  "repr",
  "warn",
]);

const RUST_LEXICAL_ITEMS = new Set([
  "block",
  "enum_item",
  "function_item",
  "function_signature_item",
  "impl_item",
  "mod_item",
  "struct_item",
  "trait_item",
  "type_item",
  "union_item",
]);

const RUST_TYPE_CONTAINERS = new Set(["Box", "Option"]);
const RUST_VALUE_WRAPPERS = new Set(["Err", "Ok", "Some"]);
const RUST_UNWRAPPERS = new Set(["expect", "unwrap"]);

const RUST_FOLD_OPS = new Set([
  "+",
  "-",
  "*",
  "/",
  "%",
  "<<",
  ">>",
  "|",
  "&",
  "^",
]);

const RUST_FOLD_METHODS = new Set([
  "pow",
  "powi",
  "powf",
  "checked_pow",
  "saturating_pow",
  "wrapping_pow",
  "overflowing_pow",
  "checked_add",
  "checked_sub",
  "checked_mul",
  "checked_div",
  "saturating_add",
  "saturating_sub",
  "saturating_mul",
  "wrapping_add",
  "wrapping_sub",
  "wrapping_mul",
  "wrapping_div",
]);

const RUST_COERCE_ASSOC = new Set(["from_str", "from_str_radix"]);

const rustSpan = (node: RustNode): C.ZeroMagicConstantSpan => ({
  start: node.startIndex,
  end: Math.max(node.startIndex, node.endIndex),
  line: node.startPosition.row + 1,
  column: node.startPosition.column + 1,
  endLine: node.endPosition.row + 1,
  endColumn: node.endPosition.column + 1,
});

const findFirstRustError = (node: RustNode): RustNode | undefined => {
  if (node.isError || node.isMissing) return node;
  for (const child of node.children) {
    const found = findFirstRustError(child);
    if (found !== undefined) return found;
  }
  return undefined;
};

const unwrapRust = (node: RustNode | null): RustNode | null => {
  let cur = node;
  while (cur !== null) {
    if (cur.type === "parenthesized_expression") {
      cur = rustChildren(cur)[0] ?? null;
    } else if (cur.type === "type_cast_expression") {
      cur = cur.childForFieldName("value");
    } else if (cur.type === "try_expression") {
      cur = rustChildren(cur)[0] ?? null;
    } else if (cur.type === "reference_expression") {
      cur = cur.childForFieldName("value");
    } else {
      break;
    }
  }
  return cur;
};

const rustRootIdent = (node: RustNode | null): string | undefined => {
  let cur = unwrapRust(node);
  while (cur !== null) {
    if (cur.type === "identifier") return unrawRust(cur.text);
    if (cur.type === "field_expression") {
      cur = unwrapRust(cur.childForFieldName("value"));
    } else if (cur.type === "call_expression") {
      const fn = cur.childForFieldName("function");
      const args = rustChildren(cur.childForFieldName("arguments"));
      if (fn !== null && fn.type === "scoped_identifier" && args.length === 1) {
        const fnName = fn.childForFieldName("name")?.text;
        if (fnName === "from" || fnName === "try_from") {
          cur = unwrapRust(args[0] ?? null);
          continue;
        }
      }
      if (fn !== null && fn.type === "field_expression" && args.length === 0) {
        const mName = fn.childForFieldName("field")?.text;
        if (mName === "into" || mName === "try_into") {
          cur = unwrapRust(fn.childForFieldName("value"));
          continue;
        }
      }
      return undefined;
    } else {
      return undefined;
    }
  }
  return undefined;
};

const isRustConstantName = (name: string): boolean => /^[A-Z]/u.test(name);

const rustPatternNames = (node: RustNode | null, out: Array<string>): void => {
  if (node === null) return;
  if (
    node.type === "identifier" ||
    node.type === "shorthand_field_identifier"
  ) {
    const name = unrawRust(node.text);
    if (!isRustConstantName(name)) out.push(name);
    return;
  }
  if (node.type === "match_pattern") {
    rustPatternNames(rustChildren(node)[0] ?? null, out);
    return;
  }
  if (Str.endsWith("_pattern")(node.type)) {
    const type = node.childForFieldName("type");
    for (const c of rustChildren(node))
      if (type === null || c.id !== type.id) rustPatternNames(c, out);
  }
};

const rustPlaceRoot = (node: RustNode | null): string | undefined => {
  let cur = unwrapRust(node);
  while (
    cur !== null &&
    (cur.type === "field_expression" ||
      cur.type === "index_expression" ||
      cur.type === "unary_expression")
  )
    cur = unwrapRust(rustChildren(cur)[0] ?? null);
  return cur !== null && cur.type === "identifier"
    ? unrawRust(cur.text)
    : undefined;
};

const isRustCallee = (node: RustNode): boolean => {
  const { parent } = node;
  if (parent?.childForFieldName("function")?.id !== node.id) return false;
  return (
    parent.type === "call_expression" ||
    (parent.type === "generic_function" && isRustCallee(parent))
  );
};

const rustTokenPath = (node: RustNode): ReadonlyArray<string> => {
  const path = [unrawRust(node.text)];
  if (node.nextSibling?.text === "::") return [];
  let sep = node.previousSibling;
  if (sep?.text === ".") return [];
  while (sep?.text === "::") {
    const head = sep.previousSibling;
    if (head === null) break;
    path.unshift(unrawRust(head.text));
    sep = head.previousSibling;
  }
  return path;
};

const rustMutationTarget = (node: RustNode): RustNode | null => {
  if (
    node.type === "assignment_expression" ||
    node.type === "compound_assignment_expr"
  )
    return node.childForFieldName("left");
  return node.type === "reference_expression" &&
    A.some(rustChildren(node), (c) => c.type === "mutable_specifier")
    ? node.childForFieldName("value")
    : null;
};

const rustMutatedNames = (root: RustNode): ReadonlySet<string> => {
  const out = new Set<string>();
  const visit = (node: RustNode): void => {
    const name = rustPlaceRoot(rustMutationTarget(node));
    if (name !== undefined) out.add(name);
    for (const child of rustChildren(node)) visit(child);
  };
  visit(root);
  return out;
};

const rustBinaryOp = (node: RustNode): string => {
  for (const child of node.children) {
    if (!child.isNamed && RUST_FOLD_OPS.has(child.text)) return child.text;
  }
  return "";
};

const rustUnaryOp = (node: RustNode): string => {
  const first = node.children[0];
  return first !== undefined && !first.isNamed ? first.text : "";
};

const isRustStringLit = (node: RustNode | null): boolean => {
  const cur = unwrapRust(node);
  return (
    cur !== null &&
    (cur.type === "string_literal" || cur.type === "raw_string_literal")
  );
};

const analyzeRustSource = (input: {
  readonly file: string;
  readonly source: string;
  readonly policy: C.ResolvedZeroMagicConstantPolicy;
}): ReadonlyArray<C.ZeroMagicConstantFinding> => {
  const { file, source, policy } = input;
  if (rustParser === undefined)
    return [
      {
        code: "analyzer-unavailable",
        file,
        category: "syntax-or-target",
        message: `Rust analyzer unavailable, refusing ${file}: ${rustRefusal}`,
      },
    ];
  return withRustTree(rustParser, source, (tree) => {
    const root = tree.rootNode;
    if (root.hasError) {
      const errNode = findFirstRustError(root) ?? root;
      const span = rustSpan(errNode);
      return [
        {
          code: "unparseable-source",
          file,
          span,
          line: span.line,
          column: span.column,
          expression: clipExpr(errNode.text || "<syntax-error>"),
          category: "syntax-or-target",
          message: `Unparseable Rust source near line ${String(span.line)}`,
        },
      ];
    }

    const findings: Array<C.ZeroMagicConstantFinding> = [];
    const emitted = new Set<string>();
    const settled = new Set<unknown>();
    const scopes = new ScopeStack();
    const names = collectRustNames({ root, policy });
    const valueOf = (name: string): Binding | undefined => {
      const frame = names.blockFrame(name);
      return frame !== undefined && frame > scopes.frameOf(name)
        ? undefined
        : scopes.get(name);
    };
    const mutated = rustMutatedNames(root);

    const nameProvenance = (name: string): Provenance => {
      const binding = valueOf(name);
      if (binding === undefined) {
        if (names.isTrusted([name])) return "verified";
        return names.isImported(name) ||
          names.hasUntrustedGlob() ||
          isTrustedRoot({ name, policy })
          ? "unverified"
          : "input";
      }
      if (binding.prov === "unset") return "unverified";
      return mutated.has(name)
        ? meetProvenance([binding.prov, "input"])
        : binding.prov;
    };

    const isUnverifiedRoot = (name: string): boolean =>
      isTrustedRoot({ name, policy }) && nameProvenance(name) === "unverified";

    const pathCallProvenance = (
      target: RustNode,
      args: ReadonlyArray<RustNode>
    ): Provenance => {
      const segments = rustPathSegments(target);
      const first = segments?.[0];
      if (segments === undefined || first === undefined) return "unverified";
      const head = target.childForFieldName("path");
      if (
        head?.type === "primitive_type" ||
        /^(?:[iu](?:8|16|32|64|128|size)|f(?:32|64))$/u.test(first) ||
        (segments.length === 1 && RUST_VALUE_WRAPPERS.has(first))
      )
        return meetAll(A.map(args, provenanceOf));
      if (first === "Self") return "input";
      if (segments.length === 1) {
        const local = valueOf(first);
        if (local !== undefined) return meetProvenance(["input", local.prov]);
      }
      if (names.isLocal(segments)) return "input";
      const resolved = names.resolve(segments);
      if (resolved === undefined || !names.isTrustedCall(segments))
        return "unverified";
      return isLiveStateCall({ path: resolved, policy }) ? "verified" : "input";
    };

    const provenanceOf = (node: RustNode | null): Provenance => {
      const cur = unwrapRust(node);
      if (cur === null) return "input";
      switch (cur.type) {
        case "identifier":
          return nameProvenance(unrawRust(cur.text));
        case "field_expression":
          return provenanceOf(cur.childForFieldName("value"));
        case "await_expression":
          return provenanceOf(rustChildren(cur)[0] ?? null);
        case "index_expression":
        case "unary_expression":
        case "expression_statement":
          return meetProvenance([
            "input",
            provenanceOf(rustChildren(cur)[0] ?? null),
          ]);
        case "scoped_identifier":
          return names.isTrusted(rustPathSegments(cur) ?? [])
            ? "verified"
            : "unverified";
        case "call_expression": {
          const fn = cur.childForFieldName("function");
          const target =
            fn?.type === "generic_function"
              ? fn.childForFieldName("function")
              : fn;
          const args = rustChildren(cur.childForFieldName("arguments"));
          if (target === null) return "unverified";
          if (target.type !== "field_expression")
            return pathCallProvenance(target, args);
          const receiver = target.childForFieldName("value");
          const method = target.childForFieldName("field")?.text ?? "";
          const prov = provenanceOf(receiver);
          const live = isLiveStateCall({
            path: [rustPlaceRoot(receiver) ?? "", method],
            policy,
          });
          return prov === "verified" && (RUST_UNWRAPPERS.has(method) || live)
            ? "verified"
            : meetProvenance(["input", prov]);
        }
        case "if_expression":
          return meetAll([
            provenanceOf(cur.childForFieldName("consequence")),
            provenanceOf(cur.childForFieldName("alternative")),
          ]);
        case "else_clause":
        case "block":
          return meetProvenance([
            "input",
            provenanceOf(rustChildren(cur).at(-1) ?? null),
          ]);
        case "match_expression":
          return meetAll(
            A.map(rustChildren(cur.childForFieldName("body")), (arm) =>
              provenanceOf(arm.childForFieldName("value"))
            )
          );
        case "field_initializer":
          return provenanceOf(cur.childForFieldName("value"));
        case "struct_expression":
          return provenanceOf(cur.childForFieldName("body"));
        case "array_expression":
        case "base_field_initializer":
        case "binary_expression":
        case "field_initializer_list":
        case "shorthand_field_initializer":
        case "tuple_expression":
          return meetAll(A.map(rustChildren(cur), provenanceOf));
        case "boolean_literal":
        case "break_expression":
        case "char_literal":
        case "closure_expression":
        case "continue_expression":
        case "field_identifier":
        case "float_literal":
        case "integer_literal":
        case "let_declaration":
        case "return_expression":
        case "self":
        case "string_literal":
        case "unit_expression":
          return "input";
        default:
          return "unverified";
      }
    };

    const isTrustedRustType = (node: RustNode | null): boolean => {
      if (node === null) return false;
      if (node.type === "reference_type")
        return isTrustedRustType(node.childForFieldName("type"));
      const segments = rustPathSegments(node);
      if (segments === undefined || node.type === "primitive_type")
        return false;
      const args = A.filter(
        rustChildren(node.childForFieldName("type_arguments")),
        (arg) => arg.type !== "lifetime"
      );
      const container =
        args.length > 0 &&
        segments.length === 1 &&
        RUST_TYPE_CONTAINERS.has(segments[0] ?? "") &&
        !names.isImported(segments[0] ?? "");
      return (
        (container || names.isTrusted(segments)) &&
        A.every(args, isTrustedRustType)
      );
    };

    const bindRustPattern = (
      pattern: RustNode | null,
      prov: Provenance,
      init?: RustNode | null
    ): void => {
      const bound: Array<string> = [];
      rustPatternNames(pattern, bound);
      for (const name of bound)
        scopes.set(name, {
          kind:
            init === undefined ? "dynamic" : bindingKindForRustInit(name, init),
          prov,
        });
    };

    const bindRustParameter = (param: RustNode): void => {
      if (param.type === "self_parameter") {
        scopes.set("self", { kind: "dynamic", prov: "input" });
        return;
      }
      const typed = param.type === "parameter";
      const pattern = typed ? param.childForFieldName("pattern") : param;
      const type = typed ? param.childForFieldName("type") : null;
      bindRustPattern(pattern, isTrustedRustType(type) ? "verified" : "input");
      inspectRustPattern(pattern, undefined);
      inspectRustType(type, undefined, false);
    };

    const inspectRustPattern = (
      node: RustNode | null,
      ctxName: string | undefined
    ): void => {
      if (node === null || node.type === "shorthand_field_identifier") return;
      if (node.type === "match_pattern") {
        inspectRustPattern(rustChildren(node)[0] ?? null, ctxName);
        inspectRustNode(node.childForFieldName("condition"), ctxName);
        return;
      }
      if (Str.endsWith("_pattern")(node.type)) {
        const type = node.childForFieldName("type");
        for (const child of rustChildren(node))
          if (child.id === type?.id) inspectRustType(child, ctxName, true);
          else inspectRustPattern(child, ctxName);
        return;
      }
      if (
        node.type !== "identifier" ||
        isRustConstantName(unrawRust(node.text))
      )
        inspectRustNode(node, ctxName);
    };

    const isUnboundRustItem = (name: string): boolean =>
      valueOf(name)?.item ?? valueOf(name) === undefined;

    const isExternalRustPath = (node: RustNode): boolean => {
      const segments = rustPathSegments(node);
      if (segments !== undefined) return names.isExternalValue(segments);
      const owner = rustChildren(node.childForFieldName("path"))[0];
      const name = unrawRust(node.childForFieldName("name")?.text ?? "");
      return (
        owner?.type !== "qualified_type" ||
        A.some(["type", "alias"], (field) => {
          const part = rustPathSegments(owner.childForFieldName(field));
          return part === undefined || names.isExternalValue([...part, name]);
        })
      );
    };

    const emitExternalRust = (
      node: RustNode,
      ctxName: string | undefined
    ): void => {
      emit(
        node,
        "untrusted-config-source",
        ctxName ?? clipExpr(node.text),
        `Constant ${clipExpr(node.text)} comes from outside this file without governed module provenance`
      );
    };

    const isTypeOnlyGeneric = (owner: RustNode | null): boolean =>
      owner !== null &&
      owner.type !== "generic_function" &&
      names.takesOnlyTypes(rustPathSegments(owner) ?? []);

    const inspectRustConstName = (
      node: RustNode,
      ctxName: string | undefined
    ): void => {
      const segments = rustPathSegments(node) ?? [];
      const direct = segments.length === 1 || segments[0] === "Self";
      const name = (direct ? segments.at(-1) : segments.at(-2)) ?? "";
      const kind = valueOf(name)?.kind;
      if (
        node.parent?.type === "type_arguments" &&
        kind !== "magic" &&
        kind !== "shadowed-config" &&
        !isTypeOnlyGeneric(node.parent.parent) &&
        names.isExternalConstArgument(segments)
      )
        emitExternalRust(node, ctxName);
      if (kind === "magic")
        emit(
          node,
          "aliased-magic-constant",
          ctxName,
          `Aliased magic constant ${clipExpr(node.text)} used as a const generic argument`
        );
      else if (kind === "shadowed-config")
        emit(
          node,
          "untrusted-config-source",
          ctxName,
          `Locally shadowed config/state binding ${clipExpr(node.text)} used as a const generic argument`
        );
    };

    const inspectRustType = (
      node: RustNode | null,
      ctxName: string | undefined,
      inExpression: boolean
    ): void => {
      if (node === null) return;
      if (isRustAttribute(node)) {
        inspectRustAttribute(node, ctxName);
        return;
      }
      const role = rustGenericRole(node.type);
      if (role === "inert") return;
      if (role === "constant") {
        inspectRustNode(node, ctxName);
        return;
      }
      if (node.type === "type_identifier") {
        inspectRustConstName(node, ctxName);
        return;
      }
      if (node.type === "scoped_type_identifier") {
        inspectRustConstName(node, ctxName);
        inspectRustType(node.childForFieldName("path"), ctxName, inExpression);
        return;
      }
      if (node.type === "scoped_identifier") {
        inspectRustType(node.childForFieldName("path"), ctxName, inExpression);
        return;
      }
      if (node.type === "array_type") {
        inspectRustType(
          node.childForFieldName("element"),
          ctxName,
          inExpression
        );
        const length = node.childForFieldName("length");
        if (
          inExpression ||
          (length !== null && length.type !== "integer_literal")
        )
          inspectRustNode(length, ctxName);
        else settled.add(length?.id);
        return;
      }
      if (node.type === "const_parameter") {
        const name = node.childForFieldName("name");
        inspectRustNode(
          node.childForFieldName("value"),
          name === null ? ctxName : unrawRust(name.text)
        );
        return;
      }
      if (RUST_NESTED_TYPES.has(node.type)) {
        for (const child of rustChildren(node))
          inspectRustType(child, ctxName, inExpression);
        return;
      }
      emit(
        node,
        "obfuscated-constant-expression",
        ctxName,
        `Unsupported const generic argument ${clipExpr(node.text)} in declared money/risk math path`
      );
    };

    const inspectRustCallee = (
      fn: RustNode | null,
      ctxName: string | undefined
    ): void => {
      if (fn === null) return;
      if (fn.type === "generic_function") {
        inspectRustCallee(fn.childForFieldName("function"), ctxName);
        inspectRustType(fn.childForFieldName("type_arguments"), ctxName, true);
      } else if (
        fn.type !== "identifier" ||
        !isUnverifiedRoot(unrawRust(fn.text))
      )
        inspectRustNode(fn, ctxName);
    };

    const emit = (
      node: RustNode,
      code: C.ZeroMagicConstantViolationCode,
      ctxName: string | undefined,
      message: string
    ): void => {
      settled.add(node.id);
      const span = rustSpan(node);
      const expr = clipExpr(node.text);
      const key = `${String(span.start)}:${String(span.end)}:${code}`;
      if (emitted.has(key)) return;
      emitted.add(key);
      findings.push({
        code,
        file,
        span,
        line: span.line,
        column: span.column,
        expression: expr,
        category: inferCategory(ctxName, expr),
        message,
      });
    };

    const isAllowedRustBase10Pow = (
      baseNode: RustNode | null,
      expNode: RustNode | null
    ): boolean => {
      const base = unwrapRust(baseNode);
      if (
        base === null ||
        (base.type !== "integer_literal" && base.type !== "float_literal") ||
        !RUST_BASE10_RE.test(Str.trim(base.text))
      )
        return false;
      if (classifyRustExpr(expNode).kind !== "dynamic") return false;
      const rootName = rustRootIdent(expNode);
      return (
        rootName !== undefined &&
        isTrustedRoot({ name: rootName, policy }) &&
        nameProvenance(rootName) === "verified"
      );
    };

    const classifyRustExpr = (node: RustNode | null): ExprClass => {
      if (node === null) return { kind: "dynamic" };
      if (
        node.type === "parenthesized_expression" ||
        node.type === "type_cast_expression" ||
        node.type === "try_expression" ||
        node.type === "reference_expression"
      ) {
        const inner =
          node.type === "type_cast_expression" ||
          node.type === "reference_expression"
            ? node.childForFieldName("value")
            : (rustChildren(node)[0] ?? null);
        return classifyRustExpr(inner);
      }
      if (node.type === "integer_literal" || node.type === "float_literal") {
        return classifyNumericRaw(
          node.text,
          "rust",
          policy.allowedTrivialIdentities
        );
      }
      if (node.type === "unary_expression") {
        const op = rustUnaryOp(node);
        const arg = rustChildren(node)[0] ?? null;
        if (op === "-") {
          if (
            arg !== null &&
            (arg.type === "integer_literal" || arg.type === "float_literal")
          ) {
            if (
              HEX_BIN_OCT_RE.test(Str.trim(arg.text)) ||
              SCI_RE.test(Str.trim(arg.text)) ||
              LEADING_ZERO_INT_RE.test(Str.trim(arg.text)) ||
              isCanonicalZero(arg.text, "rust")
            )
              return { kind: "magic", code: "obfuscated-constant-expression" };
            if (isCanonicalOne(arg.text, "rust")) {
              return policy.allowedTrivialIdentities.has("-1")
                ? { kind: "trivial", identity: "-1" }
                : { kind: "magic", code: "hardcoded-magic-constant" };
            }
            return { kind: "magic", code: "hardcoded-magic-constant" };
          }
          const inner = classifyRustExpr(arg);
          if (inner.kind === "trivial" || inner.kind === "magic")
            return { kind: "magic", code: "obfuscated-constant-expression" };
          return { kind: "dynamic" };
        }
        if (op === "!") {
          const inner = classifyRustExpr(arg);
          if (inner.kind === "trivial" || inner.kind === "magic")
            return { kind: "magic", code: "obfuscated-constant-expression" };
          return { kind: "dynamic" };
        }
        return { kind: "dynamic" };
      }
      if (node.type === "binary_expression") {
        const op = rustBinaryOp(node);
        if (RUST_FOLD_OPS.has(op)) {
          const l = classifyRustExpr(node.childForFieldName("left"));
          const r = classifyRustExpr(node.childForFieldName("right"));
          if (
            (l.kind === "trivial" || l.kind === "magic") &&
            (r.kind === "trivial" || r.kind === "magic")
          )
            return { kind: "magic", code: "obfuscated-constant-expression" };
        }
        return { kind: "dynamic" };
      }
      if (node.type === "call_expression") {
        const fn = node.childForFieldName("function");
        const args = rustChildren(node.childForFieldName("arguments"));
        const target =
          fn !== null && fn.type === "generic_function"
            ? fn.childForFieldName("function")
            : fn;
        if (target !== null && target.type === "field_expression") {
          const recv = target.childForFieldName("value");
          const method = target.childForFieldName("field")?.text ?? "";
          if (method === "parse" && isRustStringLit(recv))
            return { kind: "magic", code: "obfuscated-constant-expression" };
          if (
            method === "len" &&
            args.length === 0 &&
            (isRustStringLit(recv) ||
              unwrapRust(recv)?.type === "array_expression")
          )
            return { kind: "magic", code: "obfuscated-constant-expression" };
          if (
            (method === "pow" || method === "checked_pow") &&
            args.length === 1 &&
            isAllowedRustBase10Pow(recv, args[0] ?? null)
          )
            return { kind: "dynamic" };
          if (RUST_FOLD_METHODS.has(method) && args.length >= 1) {
            const rc = classifyRustExpr(recv);
            const allConst =
              (rc.kind === "trivial" || rc.kind === "magic") &&
              A.every(args, (a) => {
                const c = classifyRustExpr(a);
                return c.kind === "trivial" || c.kind === "magic";
              });
            if (allConst)
              return { kind: "magic", code: "obfuscated-constant-expression" };
          }
        } else if (target !== null && target.type === "scoped_identifier") {
          const fnName = target.childForFieldName("name")?.text ?? "";
          if (
            RUST_COERCE_ASSOC.has(fnName) &&
            args.length >= 1 &&
            isRustStringLit(args[0] ?? null)
          )
            return { kind: "magic", code: "obfuscated-constant-expression" };
          if (
            (fnName === "pow" || fnName === "checked_pow") &&
            args.length === 2 &&
            isAllowedRustBase10Pow(args[0] ?? null, args[1] ?? null)
          )
            return { kind: "dynamic" };
          if (RUST_FOLD_METHODS.has(fnName) && args.length >= 2) {
            const allConst = A.every(args, (a) => {
              const c = classifyRustExpr(a);
              return c.kind === "trivial" || c.kind === "magic";
            });
            if (allConst)
              return { kind: "magic", code: "obfuscated-constant-expression" };
          }
        }
        return { kind: "dynamic" };
      }
      if (node.type === "identifier") {
        const name = unrawRust(node.text);
        const b = valueOf(name)?.kind;
        if (b === "trivial") return { kind: "trivial", identity: "1" };
        if (b === "shadowed-config")
          return { kind: "magic", code: "untrusted-config-source" };
        if (b === "magic")
          return { kind: "magic", code: "aliased-magic-constant" };
        return { kind: "dynamic" };
      }
      if (node.type === "scoped_identifier") {
        const pathNode = node.childForFieldName("path");
        const nameNode = node.childForFieldName("name");
        const name = nameNode !== null ? unrawRust(nameNode.text) : "";
        const pathText = pathNode?.text ?? "";
        if (pathText === "Self" || pathText === "self") {
          const b = valueOf(name)?.kind;
          if (b === "shadowed-config")
            return { kind: "magic", code: "untrusted-config-source" };
          if (b === "magic")
            return { kind: "magic", code: "aliased-magic-constant" };
        }
        const bPath = valueOf(unrawRust(pathText))?.kind;
        if (bPath === "shadowed-config")
          return { kind: "magic", code: "untrusted-config-source" };
        if (bPath === "magic")
          return { kind: "magic", code: "aliased-magic-constant" };
        return { kind: "dynamic" };
      }
      if (node.type === "field_expression") {
        const rootName = rustRootIdent(node.childForFieldName("value"));
        if (rootName !== undefined) {
          const b = valueOf(rootName)?.kind;
          if (b === "shadowed-config")
            return { kind: "magic", code: "untrusted-config-source" };
          if (b === "magic")
            return { kind: "magic", code: "aliased-magic-constant" };
        }
        return { kind: "dynamic" };
      }
      if (
        node.type === "struct_expression" ||
        node.type === "array_expression" ||
        node.type === "tuple_expression"
      ) {
        const hasMagic = (n: RustNode): boolean => {
          if (
            n.type === "integer_literal" ||
            n.type === "float_literal" ||
            n.type === "unary_expression" ||
            n.type === "binary_expression" ||
            n.type === "call_expression" ||
            n.type === "identifier"
          ) {
            const c = classifyRustExpr(n);
            return c.kind === "magic" || c.kind === "constant-container";
          }
          return A.some(rustChildren(n), hasMagic);
        };
        return hasMagic(node)
          ? { kind: "constant-container" }
          : { kind: "dynamic" };
      }
      return { kind: "dynamic" };
    };

    const bindingKindForRustInit = (
      name: string,
      init: RustNode | null
    ): BindingKind => {
      const cls = classifyRustExpr(init);
      if (cls.kind === "trivial") return "trivial";
      if (cls.kind === "magic" || cls.kind === "constant-container") {
        return isTrustedRoot({ name, policy }) ? "shadowed-config" : "magic";
      }
      return "dynamic";
    };

    const constantBinding = (name: string): Binding => ({
      kind: isTrustedRoot({ name, policy }) ? "shadowed-config" : "magic",
      prov: "input",
    });

    const prebindRustItems = (items: ReadonlyArray<RustNode>): void => {
      const decls: Array<{
        readonly name: string;
        readonly init: RustNode | null;
      }> = [];
      for (const item of items) {
        if (item.type === "const_item" || item.type === "static_item") {
          const nm = item.childForFieldName("name");
          if (nm !== null) {
            decls.push({
              name: unrawRust(nm.text),
              init: item.childForFieldName("value"),
            });
          }
        } else if (item.type === "enum_item") {
          const nm = item.childForFieldName("name");
          const body = item.childForFieldName("body");
          if (nm !== null && body !== null) {
            const hasMagic = A.some(rustChildren(body), (v) => {
              if (v.type !== "enum_variant") return false;
              const val = v.childForFieldName("value");
              return val !== null && classifyRustExpr(val).kind !== "trivial";
            });
            if (hasMagic) {
              const enumName = unrawRust(nm.text);
              scopes.set(enumName, constantBinding(enumName));
            }
          }
        } else if (item.type === "mod_item") {
          const nm = item.childForFieldName("name");
          const body = item.childForFieldName("body");
          if (nm !== null && body !== null) {
            const hasMagicConst = A.some(rustChildren(body), (c) => {
              if (c.type !== "const_item" && c.type !== "static_item")
                return false;
              const val = c.childForFieldName("value");
              return val !== null && classifyRustExpr(val).kind !== "trivial";
            });
            if (hasMagicConst) {
              const modName = unrawRust(nm.text);
              scopes.set(modName, constantBinding(modName));
            }
          }
        }
      }
      for (let pass = 0; pass < 16; pass += 1) {
        let changed = false;
        for (const { name, init } of decls)
          changed =
            scopes.set(name, {
              kind: bindingKindForRustInit(name, init),
              prov: provenanceOf(init),
              item: true,
            }) || changed;
        if (!changed) break;
      }
    };

    const isInertAttribute = (path: ReadonlyArray<string>): boolean =>
      path.length === 1 &&
      RUST_INERT_ATTRIBUTES.has(path[0] ?? "") &&
      !names.isImported(path[0] ?? "");

    const inspectInertTokens = (
      node: RustNode | null,
      ctxName: string | undefined
    ): void => {
      for (const child of rustChildren(node))
        if (rustRole(child.type) === "value") inspectRustNode(child, ctxName);
        else inspectInertTokens(child, ctxName);
    };

    const inspectCfgAttr = (
      tree: RustNode | null,
      ctxName: string | undefined
    ): void => {
      const comma = A.findFirst(tree?.children ?? [], (c) => c.text === ",");
      const end = Option.isSome(comma) ? comma.value.endIndex : 0;
      for (const child of rustChildren(tree)) {
        const head = child.type === "token_tree" ? child.previousSibling : null;
        const path =
          head?.type === "identifier" ? rustTokenPath(head) : ([] as const);
        if (child.startIndex < end || isInertAttribute(path)) {
          if (rustRole(child.type) === "value") inspectRustNode(child, ctxName);
          else inspectInertTokens(child, ctxName);
        } else if (path.length === 1 && path[0] === "cfg_attr")
          inspectCfgAttr(child, ctxName);
        else inspectRustNode(child, ctxName);
      }
    };

    const inspectRustAttribute = (
      item: RustNode,
      ctxName: string | undefined
    ): void => {
      settled.add(item.id);
      const attribute = rustChildren(item)[0];
      const path = rustPathSegments(rustChildren(attribute)[0] ?? null) ?? [];
      if (attribute === undefined) return;
      if (isInertAttribute(path)) {
        inspectInertTokens(attribute, ctxName);
        return;
      }
      inspectRustNode(attribute.childForFieldName("value"), ctxName);
      const tokens = attribute.childForFieldName("arguments");
      if (path.length === 1 && path[0] === "cfg_attr")
        inspectCfgAttr(tokens, ctxName);
      else inspectRustNode(tokens, ctxName);
    };

    const inspectRustAttributes = (
      owner: RustNode | null,
      ctxName: string | undefined
    ): void => {
      for (const child of rustChildren(owner))
        if (isRustAttribute(child)) inspectRustAttribute(child, ctxName);
    };

    const inspectRustSignature = (
      node: RustNode,
      ctxName: string | undefined
    ): void => {
      for (const field of [
        "type_parameters",
        "return_type",
        "trait",
        "type",
        "bounds",
      ])
        inspectRustType(node.childForFieldName(field), ctxName, false);
      for (const child of rustChildren(node))
        if (child.type === "where_clause")
          inspectRustType(child, ctxName, false);
    };

    const inspectRustNode = (
      node: RustNode | null,
      ctxName: string | undefined
    ): void => {
      if (node === null || !RUST_LEXICAL_ITEMS.has(node.type)) {
        inspectRustSyntax(node, ctxName);
        return;
      }
      names.enter(node, scopes.depth());
      inspectRustSyntax(node, ctxName);
      names.leave();
    };

    const inspectRustSyntax = (
      node: RustNode | null,
      ctxName: string | undefined
    ): void => {
      if (node === null || RUST_SKIP_TYPES.has(node.type)) return;
      if (isRustAttribute(node)) {
        inspectRustAttribute(node, ctxName);
        return;
      }
      if (rustGenericRole(node.type) === "type") {
        inspectRustType(node, ctxName, true);
        return;
      }

      if (node.type === "const_item" || node.type === "static_item") {
        const nm = node.childForFieldName("name");
        const name = nm !== null ? unrawRust(nm.text) : ctxName;
        const val = node.childForFieldName("value");
        inspectRustType(node.childForFieldName("type"), name, false);
        inspectRustNode(val, name);
        if (name !== undefined)
          scopes.set(name, {
            kind: bindingKindForRustInit(name, val),
            prov: provenanceOf(val),
            item: true,
          });
        return;
      }

      if (node.type === "let_declaration") {
        const pattern = node.childForFieldName("pattern");
        const bound: Array<string> = [];
        rustPatternNames(pattern, bound);
        const val = node.childForFieldName("value");
        const type = node.childForFieldName("type");
        const nameHint = bound[0] ?? ctxName;
        inspectRustType(type, nameHint, false);
        inspectRustNode(val, nameHint);
        inspectRustNode(node.childForFieldName("alternative"), ctxName);
        if (val === null) bindRustPattern(pattern, "unset");
        else {
          const prov = provenanceOf(val);
          const place = rustPlaceRoot(val) !== undefined;
          bindRustPattern(
            pattern,
            place && prov !== "unverified" && isTrustedRustType(type)
              ? "verified"
              : prov,
            val
          );
        }
        inspectRustPattern(pattern, nameHint);
        return;
      }

      if (node.type === "assignment_expression") {
        const left = node.childForFieldName("left");
        const right = node.childForFieldName("right");
        const assigned: Array<string> = [];
        rustPatternNames(left, assigned);
        inspectRustNode(right, assigned[0] ?? ctxName);
        for (const n of assigned)
          scopes.assign(n, {
            kind: bindingKindForRustInit(n, right),
            prov: provenanceOf(right),
          });
        if (assigned.length === 0) inspectRustNode(left, ctxName);
        return;
      }

      if (
        node.type === "function_item" ||
        node.type === "function_signature_item"
      ) {
        const fnName = node.childForFieldName("name");
        const nextCtx = fnName !== null ? unrawRust(fnName.text) : ctxName;
        scopes.push();
        for (const p of rustChildren(node.childForFieldName("parameters")))
          bindRustParameter(p);
        inspectRustSignature(node, nextCtx);
        inspectRustNode(node.childForFieldName("body"), nextCtx);
        scopes.pop();
        return;
      }

      if (node.type === "closure_expression") {
        scopes.push();
        for (const p of rustChildren(node.childForFieldName("parameters")))
          bindRustParameter(p);
        inspectRustSignature(node, ctxName);
        inspectRustNode(node.childForFieldName("body"), ctxName);
        scopes.pop();
        return;
      }

      if (node.type === "if_expression" || node.type === "while_expression") {
        scopes.push();
        inspectRustNode(node.childForFieldName("condition"), ctxName);
        inspectRustNode(
          node.childForFieldName("consequence") ??
            node.childForFieldName("body"),
          ctxName
        );
        scopes.pop();
        inspectRustNode(node.childForFieldName("alternative"), ctxName);
        return;
      }

      if (node.type === "let_condition") {
        const value = node.childForFieldName("value");
        const pattern = node.childForFieldName("pattern");
        inspectRustNode(value, ctxName);
        bindRustPattern(
          pattern,
          meetProvenance(["input", provenanceOf(value)])
        );
        inspectRustPattern(pattern, ctxName);
        return;
      }

      if (node.type === "for_expression") {
        const value = node.childForFieldName("value");
        const pattern = node.childForFieldName("pattern");
        inspectRustNode(value, ctxName);
        scopes.push();
        bindRustPattern(
          pattern,
          meetProvenance(["input", provenanceOf(value)])
        );
        inspectRustPattern(pattern, ctxName);
        inspectRustNode(node.childForFieldName("body"), ctxName);
        scopes.pop();
        return;
      }

      if (node.type === "match_expression") {
        const value = node.childForFieldName("value");
        const prov = meetProvenance(["input", provenanceOf(value)]);
        inspectRustNode(value, ctxName);
        for (const arm of rustChildren(node.childForFieldName("body"))) {
          if (arm.type !== "match_arm") continue;
          inspectRustAttributes(arm, ctxName);
          const pattern = arm.childForFieldName("pattern");
          scopes.push();
          bindRustPattern(pattern, prov);
          inspectRustPattern(pattern, ctxName);
          inspectRustNode(arm.childForFieldName("value"), ctxName);
          scopes.pop();
        }
        return;
      }

      if (node.type === "macro_invocation") {
        for (const child of rustChildren(node))
          if (child.type === "token_tree") inspectRustNode(child, ctxName);
        return;
      }

      if (node.type === "block" || node.type === "declaration_list") {
        scopes.push();
        prebindRustItems(rustChildren(node));
        for (const child of rustChildren(node)) inspectRustNode(child, ctxName);
        scopes.pop();
        return;
      }

      if (
        node.type === "mod_item" ||
        node.type === "impl_item" ||
        node.type === "trait_item"
      ) {
        inspectRustSignature(node, ctxName);
        inspectRustNode(node.childForFieldName("body"), ctxName);
        return;
      }

      if (node.type === "enum_item") {
        const nm = node.childForFieldName("name");
        const enumName = nm !== null ? unrawRust(nm.text) : ctxName;
        inspectRustSignature(node, enumName);
        const body = node.childForFieldName("body");
        if (body !== null) {
          for (const variant of rustChildren(body)) {
            if (isRustAttribute(variant))
              inspectRustAttribute(variant, enumName);
            if (variant.type !== "enum_variant") continue;
            inspectRustNode(variant.childForFieldName("body"), enumName);
            const vName = variant.childForFieldName("name");
            const val = variant.childForFieldName("value");
            if (val !== null)
              inspectRustNode(
                val,
                vName !== null ? unrawRust(vName.text) : enumName
              );
          }
        }
        return;
      }

      if (node.type === "struct_item" || node.type === "union_item") {
        inspectRustSignature(node, ctxName);
        inspectRustNode(node.childForFieldName("body"), ctxName);
        return;
      }

      if (node.type === "field_declaration") {
        inspectRustType(node.childForFieldName("type"), ctxName, false);
        return;
      }

      if (node.type === "ordered_field_declaration_list") {
        for (const child of rustChildren(node))
          if (child.type !== "visibility_modifier")
            inspectRustType(child, ctxName, false);
        return;
      }

      if (node.type === "type_item" || node.type === "associated_type") {
        inspectRustSignature(node, ctxName);
        return;
      }

      if (node.type === "integer_literal" || node.type === "float_literal") {
        settled.add(node.id);
        const cls = classifyNumericRaw(
          node.text,
          "rust",
          policy.allowedTrivialIdentities
        );
        if (cls.kind === "magic") {
          emit(
            node,
            cls.code,
            ctxName,
            cls.code === "obfuscated-constant-expression"
              ? `Obfuscated Rust numeric literal ${clipExpr(node.text)} in declared money/risk math path`
              : `Hardcoded Rust numeric constant ${clipExpr(node.text)} in declared money/risk math path`
          );
        }
        return;
      }

      if (node.type === "unary_expression") {
        const op = rustUnaryOp(node);
        const arg = rustChildren(node)[0] ?? null;
        if (op === "-") {
          if (
            arg !== null &&
            (arg.type === "integer_literal" || arg.type === "float_literal")
          ) {
            settled.add(arg.id);
            const cls = classifyRustExpr(node);
            if (cls.kind === "magic") {
              emit(
                node,
                cls.code,
                ctxName,
                cls.code === "obfuscated-constant-expression"
                  ? `Obfuscated unary Rust numeric constant ${clipExpr(node.text)} in declared money/risk math path`
                  : `Hardcoded negative Rust constant ${clipExpr(node.text)} in declared money/risk math path`
              );
            }
            return;
          }
          const cls = classifyRustExpr(node);
          if (cls.kind === "magic") {
            emit(
              node,
              cls.code,
              ctxName,
              `Obfuscated unary Rust constant expression ${clipExpr(node.text)} in declared money/risk math path`
            );
            return;
          }
          inspectRustNode(arg, ctxName);
          return;
        }
        if (op === "!") {
          const cls = classifyRustExpr(node);
          if (cls.kind === "magic") {
            emit(
              node,
              cls.code,
              ctxName,
              `Obfuscated unary Rust constant expression ${clipExpr(node.text)} in declared money/risk math path`
            );
            return;
          }
        }
        inspectRustNode(arg, ctxName);
        return;
      }

      if (node.type === "binary_expression") {
        const op = rustBinaryOp(node);
        const left = node.childForFieldName("left");
        const right = node.childForFieldName("right");
        if (RUST_FOLD_OPS.has(op)) {
          const l = classifyRustExpr(left);
          const r = classifyRustExpr(right);
          if (
            (l.kind === "trivial" || l.kind === "magic") &&
            (r.kind === "trivial" || r.kind === "magic")
          ) {
            emit(
              node,
              "obfuscated-constant-expression",
              ctxName,
              `Constant-folded Rust expression ${clipExpr(node.text)} in declared money/risk math path`
            );
            return;
          }
        }
        inspectRustNode(left, ctxName);
        inspectRustNode(right, ctxName);
        return;
      }

      if (node.type === "call_expression") {
        const fn = node.childForFieldName("function");
        const args = rustChildren(node.childForFieldName("arguments"));
        const target =
          fn !== null && fn.type === "generic_function"
            ? fn.childForFieldName("function")
            : fn;
        if (target !== null && target.type === "field_expression") {
          const recv = target.childForFieldName("value");
          const method = target.childForFieldName("field")?.text ?? "";
          if (method === "parse" && isRustStringLit(recv)) {
            emit(
              node,
              "obfuscated-constant-expression",
              ctxName,
              `String-parsed numeric constant ${clipExpr(node.text)} in declared money/risk math path`
            );
            return;
          }
          if (
            method === "len" &&
            args.length === 0 &&
            (isRustStringLit(recv) ||
              unwrapRust(recv)?.type === "array_expression")
          ) {
            emit(
              node,
              "obfuscated-constant-expression",
              ctxName,
              `Constant length expression ${clipExpr(node.text)} in declared money/risk math path`
            );
            return;
          }
          if (
            (method === "pow" || method === "checked_pow") &&
            args.length === 1 &&
            isAllowedRustBase10Pow(recv, args[0] ?? null)
          ) {
            inspectRustNode(args[0] ?? null, ctxName);
            settled.add(recv?.id);
            return;
          }
          if (RUST_FOLD_METHODS.has(method) && args.length >= 1) {
            const rc = classifyRustExpr(recv);
            const allConst =
              (rc.kind === "trivial" || rc.kind === "magic") &&
              A.every(args, (a) => {
                const c = classifyRustExpr(a);
                return c.kind === "trivial" || c.kind === "magic";
              });
            if (allConst) {
              emit(
                node,
                "obfuscated-constant-expression",
                ctxName,
                `Constant-folded Rust call ${clipExpr(node.text)} in declared money/risk math path`
              );
              if (
                rc.kind === "magic" &&
                (rc.code === "untrusted-config-source" ||
                  rc.code === "aliased-magic-constant")
              )
                inspectRustNode(recv, ctxName);
              for (const a of args) {
                const c = classifyRustExpr(a);
                if (
                  c.kind === "magic" &&
                  (c.code === "untrusted-config-source" ||
                    c.code === "aliased-magic-constant")
                )
                  inspectRustNode(a, ctxName);
              }
              return;
            }
          }
        } else if (target !== null && target.type === "scoped_identifier") {
          const fnName = target.childForFieldName("name")?.text ?? "";
          if (
            RUST_COERCE_ASSOC.has(fnName) &&
            args.length >= 1 &&
            isRustStringLit(args[0] ?? null)
          ) {
            emit(
              node,
              "obfuscated-constant-expression",
              ctxName,
              `String-parsed numeric constant ${clipExpr(node.text)} in declared money/risk math path`
            );
            return;
          }
          if (
            (fnName === "pow" || fnName === "checked_pow") &&
            args.length === 2 &&
            isAllowedRustBase10Pow(args[0] ?? null, args[1] ?? null)
          ) {
            inspectRustCallee(fn, ctxName);
            inspectRustNode(args[1] ?? null, ctxName);
            settled.add(args[0]?.id);
            return;
          }
          if (RUST_FOLD_METHODS.has(fnName) && args.length >= 2) {
            const allConst = A.every(args, (a) => {
              const c = classifyRustExpr(a);
              return c.kind === "trivial" || c.kind === "magic";
            });
            if (allConst) {
              emit(
                node,
                "obfuscated-constant-expression",
                ctxName,
                `Constant-folded Rust call ${clipExpr(node.text)} in declared money/risk math path`
              );
              for (const a of args) {
                const c = classifyRustExpr(a);
                if (
                  c.kind === "magic" &&
                  (c.code === "untrusted-config-source" ||
                    c.code === "aliased-magic-constant")
                )
                  inspectRustNode(a, ctxName);
              }
              return;
            }
          }
        }
        inspectRustCallee(fn, ctxName);
        for (const a of args) inspectRustNode(a, ctxName);
        return;
      }

      if (node.type === "field_expression") {
        const valueNode = node.childForFieldName("value");
        const fieldNode = node.childForFieldName("field");
        const rootName = rustRootIdent(valueNode);
        if (rootName !== undefined) {
          const b = valueOf(rootName)?.kind;
          if (b === "shadowed-config") {
            emit(
              node,
              "untrusted-config-source",
              ctxName ?? clipExpr(node.text),
              `Field read ${clipExpr(node.text)} from locally shadowed config/state binding`
            );
            return;
          }
          if (b === "magic") {
            emit(
              node,
              "aliased-magic-constant",
              ctxName ?? clipExpr(node.text),
              `Field read ${clipExpr(node.text)} from local magic-constant binding`
            );
            return;
          }
        }
        inspectRustNode(valueNode, ctxName);
        if (fieldNode !== null && fieldNode.type !== "integer_literal")
          inspectRustNode(fieldNode, ctxName);
        else settled.add(fieldNode?.id);
        return;
      }

      if (node.type === "scoped_identifier") {
        const pathNode = node.childForFieldName("path");
        const nameNode = node.childForFieldName("name");
        const pathText = pathNode?.text ?? "";
        const name = nameNode !== null ? unrawRust(nameNode.text) : "";
        inspectRustType(pathNode, ctxName, true);
        if (
          !isRustCallee(node) &&
          valueOf(pathText)?.kind !== "magic" &&
          valueOf(pathText)?.kind !== "shadowed-config" &&
          isExternalRustPath(node)
        ) {
          emitExternalRust(node, ctxName);
          return;
        }
        if (pathText === "Self" || pathText === "self") {
          const b = valueOf(name)?.kind;
          if (b === "shadowed-config") {
            emit(
              node,
              "untrusted-config-source",
              ctxName ?? name,
              `Locally shadowed config/state binding ${clipExpr(node.text)}`
            );
            return;
          }
          if (b === "magic") {
            emit(
              node,
              "aliased-magic-constant",
              ctxName ?? name,
              `Aliased magic constant ${clipExpr(node.text)} used in declared money/risk math path`
            );
            return;
          }
        }
        const bPath = valueOf(unrawRust(pathText))?.kind;
        if (bPath === "shadowed-config") {
          emit(
            node,
            "untrusted-config-source",
            ctxName ?? clipExpr(node.text),
            `Locally shadowed config/state binding ${clipExpr(node.text)}`
          );
          return;
        }
        if (bPath === "magic") {
          emit(
            node,
            "aliased-magic-constant",
            ctxName ?? clipExpr(node.text),
            `Aliased magic constant ${clipExpr(node.text)} used in declared money/risk math path`
          );
          return;
        }
        return;
      }

      if (node.type === "identifier") {
        const name = unrawRust(node.text);
        const b = valueOf(name)?.kind;
        if (b === "shadowed-config") {
          emit(
            node,
            "untrusted-config-source",
            ctxName ?? name,
            `Locally shadowed config/state binding ${name} initialized from hardcoded constant`
          );
        } else if (b === "magic") {
          emit(
            node,
            "aliased-magic-constant",
            ctxName ?? name,
            `Aliased magic constant identifier ${name} used in declared money/risk math path`
          );
        } else if (
          isUnverifiedRoot(name) &&
          (node.parent?.type !== "token_tree" ||
            ((valueOf(name) !== undefined || names.isImported(name)) &&
              node.previousSibling?.text !== "." &&
              node.previousSibling?.text !== "::"))
        ) {
          emit(
            node,
            "untrusted-config-source",
            ctxName ?? name,
            `Config/state binding ${name} has no governed import or live-state call provenance`
          );
        } else if (!isRustCallee(node)) {
          const token = node.parent?.type === "token_tree";
          const path = token ? rustTokenPath(node) : [name];
          const free =
            path.length > 1 ||
            (path.length === 1 &&
              isUnboundRustItem(name) &&
              (!token ||
                isRustConstantName(name) ||
                scopes.get(name) !== undefined ||
                names.isImported(name) ||
                names.isReexported(name)));
          if (free && names.isExternalValue(path))
            emitExternalRust(node, ctxName);
        }
        return;
      }

      if (node.type === "field_initializer") {
        const fieldName = node.childForFieldName("field")?.text;
        inspectRustAttributes(node, ctxName);
        inspectRustNode(node.childForFieldName("value"), fieldName ?? ctxName);
        return;
      }

      for (const child of rustChildren(node)) inspectRustNode(child, ctxName);
    };

    prebindRustItems(rustChildren(root));
    for (const child of rustChildren(root)) inspectRustNode(child, undefined);
    auditSyntax({
      grammar: RUST_GRAMMAR,
      root,
      settled,
      unhandled: (node) => {
        emit(
          node,
          "unparseable-source",
          undefined,
          `Unhandled Rust syntax ${node.type} in declared money/risk math path`
        );
      },
      unreached: (node) => {
        emit(
          node,
          "unparseable-source",
          undefined,
          `Numeric constant ${clipExpr(node.text)} sits in syntax the analyzer does not inspect`
        );
      },
    });
    return findings;
  });
};

export const analyzeZeroMagicConstantSource = (input: {
  readonly file: string;
  readonly source: string;
  readonly language?: C.ZeroMagicConstantLanguage | undefined;
  readonly policy: C.ResolvedZeroMagicConstantPolicy;
}): ReadonlyArray<C.ZeroMagicConstantFinding> => {
  const target = C.classifyZeroMagicConstantTarget({
    file: input.file,
    language: input.language,
  });
  if (target === undefined) {
    return [
      {
        code: "unsupported-target",
        file: input.file,
        category: "syntax-or-target",
        message: `Unsupported target language for declared math path: ${input.file}`,
      },
    ];
  }
  if (target === "rust") {
    return analyzeRustSource({
      file: input.file,
      source: input.source,
      policy: input.policy,
    });
  }
  return analyzeTsSource({
    file: input.file,
    source: input.source,
    language: target,
    policy: input.policy,
  });
};

export const evaluateZeroMagicConstantGate = (
  input: C.ZeroMagicConstantGateInput
): C.ZeroMagicConstantVerdict => {
  const policy = C.resolveZeroMagicConstantPolicy(input.policy);
  const checkedFiles: Array<string> = [];
  const skippedFiles: Array<string> = [];
  const violations: Array<C.ZeroMagicConstantFinding> = [];

  for (const entry of input.files) {
    if (!C.isMathPathMatch({ mathPaths: policy.mathPaths, file: entry.path })) {
      skippedFiles.push(entry.path);
      continue;
    }
    checkedFiles.push(entry.path);
    for (const finding of analyzeZeroMagicConstantSource({
      file: entry.path,
      source: entry.source,
      language: entry.language,
      policy,
    }))
      violations.push(finding);
  }

  for (const glob of C.idleMathPaths({
    mathPaths: policy.mathPaths,
    files: checkedFiles,
  })) {
    violations.push({
      code: "empty-math-scope",
      file: "<math-scope>",
      category: "syntax-or-target",
      message: `No source file matched declared math path: ${glob}`,
    });
  }

  return C.buildZeroMagicConstantVerdict({
    checkedFiles,
    skippedFiles,
    violations,
  });
};

const invalidGateInput = (message: string): C.ZeroMagicConstantVerdict =>
  C.makeZeroMagicConstantFailVerdict({
    code: "invalid-input",
    file: "<input>",
    category: "syntax-or-target",
    message,
  });

export const evaluateZeroMagicConstantGateJson = (
  raw: string
): C.ZeroMagicConstantVerdict => {
  const decoded = C.decodeZeroMagicConstantInputJson(raw);
  return R.isFailure(decoded)
    ? invalidGateInput(decoded.failure)
    : evaluateZeroMagicConstantGate(decoded.success);
};

export const needsRustAnalyzer = (input: {
  readonly mathPaths: ReadonlyArray<string> | undefined;
  readonly files: ReadonlyArray<string>;
}): boolean => {
  const { mathPaths, files } = input;
  return (
    mathPaths !== undefined &&
    A.some(
      files,
      (file) =>
        C.classifyZeroMagicConstantTarget({ file }) === "rust" &&
        C.isMathPathMatch({ mathPaths, file })
    )
  );
};

export const runZeroMagicConstantGateJson = async (
  raw: string
): Promise<C.ZeroMagicConstantVerdict> => {
  const decoded = C.decodeZeroMagicConstantInputJson(raw);
  if (R.isFailure(decoded)) return invalidGateInput(decoded.failure);
  const { policy, files } = decoded.success;
  if (
    needsRustAnalyzer({
      mathPaths: policy.mathPaths,
      files: A.map(files, (f) => f.path),
    })
  )
    await prepareRustAnalyzer();
  return evaluateZeroMagicConstantGate(decoded.success);
};
