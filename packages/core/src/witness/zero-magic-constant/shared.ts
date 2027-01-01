import { existsSync, readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import * as A from "effect/Array";
import * as Str from "effect/String";
import { Parser, type Tree } from "web-tree-sitter";

import * as C from "../../contract/index.ts";
import { jsChildren, type JsNode as AstNode } from "../ast-walker.ts";

export type { AstNode };

export type LoadWasmAsset = (pkg: string, file: string) => Promise<Uint8Array>;
export type RustAnalyzerStatus =
  | { readonly ready: true }
  | { readonly ready: false; readonly message: string };

export type ExprClass =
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

const loadWasm = async (
  pkg: string,
  file: string
): Promise<Uint8Array> => {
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

export const isParserRuntimeReady = (): boolean => {
  try {
    new Parser().delete();
    return true;
  } catch {
    return false;
  }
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

export const isRec = (v: unknown): v is AstNode =>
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

export const lineStarts = (src: string): ReadonlyArray<number> => {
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

export const clipExpr = (text: string): string => {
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

export const HEX_BIN_OCT_RE = /^0[xXbBoO]/u;
export const SCI_RE = /[eE][+-]?\d/u;
export const LEADING_ZERO_INT_RE =
  /^0[0-9_]+(?:n|[ui](?:8|16|32|64|128|size))?$/u;
export const OBFUSCATED_TRIVIAL_FLOAT_RE =
  /^(?:0|1|2)\.0(?:0+|_0+)(?:_?(?:f32|f64))?$/u;
const TS_TRIVIAL_RE = /^(0|1|2)(?:n|\.0)?$/u;
const RUST_TRIVIAL_INT_RE =
  /^(0|1|2)(?:_?(?:u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize))?$/u;
const RUST_TRIVIAL_FLOAT_RE = /^(0|1|2)\.0(?:_?(?:f32|f64))?$/u;
export const TS_BASE10_RE = /^10n?$/u;
export const RUST_BASE10_RE =
  /^10(?:_?(?:u8|u16|u32|u64|u128|usize|i8|i16|i32|i64|i128|isize|f32|f64))?(?:\.0(?:_?(?:f32|f64))?)?$/u;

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

export const TS_WRAPPERS = new Set([
  "ParenthesizedExpression",
  "TSAsExpression",
  "TSSatisfiesExpression",
  "TSNonNullExpression",
  "TSTypeAssertion",
  "TSInstantiationExpression",
]);

export const TS_FOLD_OPS = new Set([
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

export const TS_COERCE_CALLEES = new Set([
  "Number",
  "BigInt",
  "parseInt",
  "parseFloat",
  "Number.parseInt",
  "Number.parseFloat",
]);

export const NODE_MODULE = new Set(["module", "node:module"]);
export const NODE_MODULE_SELF = new Set([
  "Module",
  "default",
  "module.exports",
]);
export const LOADER_HOSTS = new Set([
  "global",
  "globalThis",
  "module",
  "self",
  "window",
]);

export const TS_FUNCTIONS = new Set([
  "FunctionDeclaration",
  "FunctionExpression",
  "ArrowFunctionExpression",
  "ClassDeclaration",
  "ClassExpression",
]);

export const TS_VALUE_GLOBALS = new Set([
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

export const PROMISE_METHODS = new Set(["catch", "finally", "then"]);

const TS_MUTATORS = new Set([
  "Object.assign",
  "Object.defineProperties",
  "Object.defineProperty",
  "Object.setPrototypeOf",
  "Reflect.defineProperty",
  "Reflect.set",
  "Reflect.setPrototypeOf",
]);

export const unwrapTs = (node: unknown): unknown => {
  let cur = node;
  while (isRec(cur) && TS_WRAPPERS.has(strProp(cur, "type") ?? ""))
    cur = cur["expression"];
  return cur;
};

export const tsStaticString = (node: unknown): string | undefined => {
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

const tsNumericRaw = (
  node: unknown,
  source: string
): string | undefined => {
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

export const tsPatternKey = (prop: AstNode): string | undefined =>
  tsStaticString(prop["key"]) ??
  (prop["computed"] === true ? undefined : strProp(prop["key"], "name"));

export const tsMemberChain = (
  node: unknown
): ReadonlyArray<string> | undefined => {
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

export const stripJsGlobal = (
  chain: ReadonlyArray<string>
): ReadonlyArray<string> =>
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

export const enumMembers = (decl: AstNode): ReadonlyArray<unknown> =>
  isRec(decl["body"])
    ? listProp(decl["body"], "members")
    : listProp(decl, "members");

export const tsMutatedNames = (root: unknown): ReadonlySet<string> => {
  const out: Array<string> = [];
  const target = (node: unknown): void => {
    tsPatternNames(node, out);
    const name = tsRootIdent(node);
    if (name !== undefined) out.push(name);
    if (isRec(node) && Str.endsWith("Pattern")(strProp(node, "type") ?? ""))
      for (const child of jsChildren(node)) target(child);
  };
  const pending: Array<AstNode> = isRec(root) ? [root] : [];
  while (pending.length > 0) {
    const node = pending.pop();
    if (node === undefined) break;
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
    for (const child of jsChildren(node)) pending.push(child);
  }
  return new Set(out);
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

const matchTrivial = (
  trimmed: string,
  lang: "ts" | "rust",
  allowed: ReadonlySet<C.TrivialMathIdentity>
): ExprClass => {
  const match =
    lang === "ts"
      ? TS_TRIVIAL_RE.exec(trimmed)
      : (RUST_TRIVIAL_INT_RE.exec(trimmed) ??
        RUST_TRIVIAL_FLOAT_RE.exec(trimmed));
  if (match !== null) {
    const digit = match[1];
    if (digit === "0" || digit === "1" || digit === "2")
      return allowed.has(digit)
        ? { identity: digit, kind: "trivial" }
        : { code: "hardcoded-magic-constant", kind: "magic" };
  }
  return { code: "hardcoded-magic-constant", kind: "magic" };
};

export const OBF = "obfuscated-constant-expression" as const;
export const UNV = "untrusted-config-source" as const;
export const OBF_RES: ExprClass = { code: OBF, kind: "magic" };

const msgFold = (expr: string): string =>
  `Constant-folded expression ${expr} in declared money/risk math path`;
const msgRustFold = (expr: string): string =>
  `Constant-folded Rust expression ${expr} in declared money/risk math path`;
const msgLen = (expr: string): string =>
  `Constant length expression ${expr} in declared money/risk math path`;
const msgParse = (expr: string): string =>
  `String-parsed numeric constant ${expr} in declared money/risk math path`;
export const mu = (name: string): string =>
  `Config/state binding ${name} has no governed import or live-state call provenance`;
const mf = (t: (n: AstNode) => string, n: AstNode): string => msgFold(t(n));
const mtl = (t: (n: AstNode) => string, n: AstNode): string => msgLen(t(n));
export const mrf = (n: { readonly text: string }): string =>
  msgRustFold(clipExpr(n.text));
export const mp = (n: { readonly text: string }): string =>
  msgParse(clipExpr(n.text));
export const mrl = (n: { readonly text: string }): string =>
  msgLen(clipExpr(n.text));

export const zmcSharedOps = {
  inferCategory,
  isCanonicalOne,
  isCanonicalZero,
  listProp,
  loadWasm,
  makeSpanFromOffsets,
  matchTrivial,
  mf,
  mtl,
  numProp,
  strProp,
  tsNumericRaw,
  tsPatternNames,
  tsRootIdent,
  withRustTree,
};
