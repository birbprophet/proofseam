import { existsSync, readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { parse, type ParserOptions, type ParserPlugin } from "@babel/parser";
import * as A from "effect/Array";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as Str from "effect/String";
import {
  Language,
  type Node as RustNode,
  Parser,
  type Tree,
} from "web-tree-sitter";

import * as C from "../contract/index.ts";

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

const initRustParser = async (): Promise<Parser> => {
  let alreadyInit = false;
  try {
    const probe = new Parser();
    probe.delete();
    alreadyInit = true;
  } catch {
    alreadyInit = false;
  }
  if (!alreadyInit) {
    await Parser.init({
      wasmBinary: await loadWasm("web-tree-sitter", "web-tree-sitter.wasm"),
    });
  }
  const p = new Parser();
  p.setLanguage(
    await Language.load(
      await loadWasm("tree-sitter-rust", "tree-sitter-rust.wasm")
    )
  );
  return p;
};

const rustParser = await initRustParser();

const withRustTree = <T>(src: string, fn: (tree: Tree) => T): T => {
  const tree = rustParser.parse(src);
  if (!tree) throw new Error("Failed to parse Rust source");
  try {
    return fn(tree);
  } finally {
    tree.delete();
  }
};

type AstNode = Record<string, unknown>;
type BindingKind = "trivial" | "magic" | "shadowed-config" | "dynamic";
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

class ScopeStack {
  private readonly frames: Array<Map<string, BindingKind>> = [
    new Map<string, BindingKind>(),
  ];

  push(): void {
    this.frames.push(new Map());
  }

  pop(): void {
    if (this.frames.length > 1) this.frames.pop();
  }

  set(name: string, kind: BindingKind): void {
    const top = this.frames[this.frames.length - 1];
    if (top !== undefined) top.set(name, kind);
  }

  updateExisting(name: string, kind: BindingKind): void {
    for (let i = this.frames.length - 1; i >= 0; i -= 1) {
      const frame = this.frames[i];
      if (frame !== undefined && frame.has(name)) {
        frame.set(name, kind);
        return;
      }
    }
    this.set(name, kind);
  }

  get(name: string): BindingKind | undefined {
    for (let i = this.frames.length - 1; i >= 0; i -= 1) {
      const frame = this.frames[i];
      if (frame !== undefined && frame.has(name)) return frame.get(name);
    }
    return undefined;
  }
}

const isTrustedRoot = (
  name: string,
  policy: C.ResolvedZeroMagicConstantPolicy
): boolean =>
  policy.governedConfigRoots.has(name) || policy.liveStateRoots.has(name);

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

const TS_TYPE_ONLY = new Set([
  "TSTypeAnnotation",
  "TSTypeAliasDeclaration",
  "TSInterfaceDeclaration",
  "TSTypeParameterDeclaration",
  "TSTypeParameterInstantiation",
  "TSPropertySignature",
  "TSMethodSignature",
  "TSDeclareFunction",
  "TSDeclareMethod",
  "TSIndexSignature",
  "ImportDeclaration",
  "ExportAllDeclaration",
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

const tsRootIdent = (node: unknown): string | undefined => {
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
  const scopes = new ScopeStack();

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
    const root = tsRootIdent(expNode);
    if (root === undefined || !isTrustedRoot(root, policy)) return false;
    const binding = scopes.get(root);
    return binding !== "magic" && binding !== "shadowed-config";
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
      const chain = tsMemberChain(node["callee"]);
      const calleeName =
        chain === undefined ? "" : A.join(stripJsGlobal(chain), ".");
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
      const b = scopes.get(name);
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
        const b = scopes.get(root);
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
      return isTrustedRoot(name, policy) ? "shadowed-config" : "magic";
    }
    return "dynamic";
  };

  const collectStmtDecls = (
    stmts: ReadonlyArray<unknown>
  ): ReadonlyArray<{
    readonly names: ReadonlyArray<string>;
    readonly init: unknown;
  }> => {
    const out: Array<{
      readonly names: ReadonlyArray<string>;
      readonly init: unknown;
    }> = [];
    for (const stmt of stmts) {
      if (!isRec(stmt)) continue;
      let decl: unknown = stmt;
      if (
        stmt["type"] === "ExportNamedDeclaration" ||
        stmt["type"] === "ExportDefaultDeclaration"
      )
        decl = stmt["declaration"];
      if (!isRec(decl)) continue;
      if (decl["type"] === "VariableDeclaration") {
        for (const d of listProp(decl, "declarations")) {
          if (!isRec(d) || d["init"] === null || d["init"] === undefined)
            continue;
          const names: Array<string> = [];
          tsPatternNames(d["id"], names);
          if (names.length > 0) out.push({ names, init: d["init"] });
        }
      } else if (decl["type"] === "TSEnumDeclaration") {
        const enumName = isRec(decl["id"])
          ? strProp(decl["id"], "name")
          : undefined;
        if (enumName !== undefined) {
          const members = isRec(decl["body"])
            ? listProp(decl["body"], "members")
            : listProp(decl, "members");
          const hasMagicMember = A.some(members, (m) => {
            if (!isRec(m)) return false;
            const init = m["initializer"];
            if (init === null || init === undefined) return false;
            return classifyExpr(init).kind !== "trivial";
          });
          if (hasMagicMember)
            scopes.set(
              enumName,
              isTrustedRoot(enumName, policy) ? "shadowed-config" : "magic"
            );
        }
      }
    }
    return out;
  };

  const prebindBlockDecls = (stmts: ReadonlyArray<unknown>): void => {
    const decls = collectStmtDecls(stmts);
    for (let pass = 0; pass < 16; pass += 1) {
      let changed = false;
      for (const { names, init } of decls) {
        for (const name of names) {
          const next = bindingKindForInit(name, init);
          const prev = scopes.get(name);
          if (prev !== next) {
            scopes.set(name, next);
            changed = true;
          }
        }
      }
      if (!changed) break;
    }
  };

  const inspectExpr = (node: unknown, ctxName: string | undefined): void => {
    if (!isRec(node)) return;
    const t = strProp(node, "type") ?? "";
    if (TS_TYPE_ONLY.has(t)) return;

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

    if (t === "UnaryExpression") {
      const op = strProp(node, "operator") ?? "";
      const arg = node["argument"];
      if (op === "-") {
        const directRaw = tsNumericRaw(arg, source);
        if (directRaw !== undefined) {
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
      inspectExpr(node["right"], ctxName);
      return;
    }

    if (t === "CallExpression") {
      const chain = tsMemberChain(node["callee"]);
      const calleeName =
        chain === undefined ? "" : A.join(stripJsGlobal(chain), ".");
      const args = listProp(node, "arguments");
      if (
        calleeName === "Math.pow" &&
        args.length === 2 &&
        isAllowedBase10LivePow(args[0], args[1])
      ) {
        inspectExpr(args[1], ctxName);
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
      inspectExpr(node["callee"], ctxName);
      for (const a of args) inspectExpr(a, ctxName);
      return;
    }

    if (t === "Identifier") {
      const name = strProp(node, "name") ?? "";
      const b = scopes.get(name);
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
        const b = scopes.get(root);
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
      for (const name of leftNames) {
        scopes.updateExisting(name, bindingKindForInit(name, right));
      }
      if (leftNames.length === 0) inspectExpr(left, ctxName);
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
        if (
          prop["computed"] === true ||
          (isRec(keyNode) && tsNumericRaw(keyNode, source) !== undefined)
        )
          inspectExpr(keyNode, ctxName);
        inspectExpr(prop["value"], keyName ?? ctxName);
      }
      return;
    }

    if (t === "ArrayExpression") {
      for (const el of listProp(node, "elements")) inspectExpr(el, ctxName);
      return;
    }

    if (t === "NewExpression") {
      inspectExpr(node["callee"], ctxName);
      for (const a of listProp(node, "arguments")) inspectExpr(a, ctxName);
      return;
    }

    if (t === "TemplateLiteral") {
      for (const ex of listProp(node, "expressions")) inspectExpr(ex, ctxName);
      return;
    }

    for (const [k, v] of Rec.toEntries(node)) {
      if (k === "loc" || k === "type" || k === "start" || k === "end") continue;
      if (A.isArray(v)) {
        for (const item of v) inspectExpr(item, ctxName);
      } else if (isRec(v)) {
        inspectExpr(v, ctxName);
      }
    }
  };

  const inspectFunction = (fn: AstNode, fnName: string | undefined): void => {
    scopes.push();
    for (const param of listProp(fn, "params")) {
      const pNames: Array<string> = [];
      tsPatternNames(param, pNames);
      for (const pName of pNames) scopes.set(pName, "dynamic");
      if (isRec(param) && param["type"] === "AssignmentPattern") {
        inspectExpr(param["right"], pNames[0] ?? fnName);
      }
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
    if (TS_TYPE_ONLY.has(t)) return;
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
          inspectExpr(init, nameHint);
          for (const n of names) {
            scopes.set(n, bindingKindForInit(n, init));
          }
        }
      }
      return;
    }
    if (t === "FunctionDeclaration") {
      const fnName = isRec(stmt["id"]) ? strProp(stmt["id"], "name") : ctxName;
      inspectFunction(stmt, fnName);
      return;
    }
    if (t === "TSEnumDeclaration") {
      const enumName = isRec(stmt["id"])
        ? strProp(stmt["id"], "name")
        : ctxName;
      const members = isRec(stmt["body"])
        ? listProp(stmt["body"], "members")
        : listProp(stmt, "members");
      for (const member of members) {
        if (!isRec(member)) continue;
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
      for (const item of body) {
        if (!isRec(item)) continue;
        const keyNode = item["key"];
        const memberName =
          isRec(keyNode) && keyNode["type"] === "Identifier"
            ? strProp(keyNode, "name")
            : clsName;
        if (item["type"] === "PropertyDefinition") {
          inspectExpr(item["value"], memberName);
        } else if (
          item["type"] === "MethodDefinition" &&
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
      inspectStatement(stmt["left"], ctxName);
      inspectExpr(stmt["right"], ctxName);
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
      for (const c of listProp(stmt, "cases")) {
        if (!isRec(c)) continue;
        inspectExpr(c["test"], ctxName);
        inspectStatements(listProp(c, "consequent"), ctxName);
      }
      return;
    }
    if (t === "TryStatement") {
      inspectStatement(stmt["block"], ctxName);
      if (isRec(stmt["handler"]))
        inspectStatement(stmt["handler"]["body"], ctxName);
      inspectStatement(stmt["finalizer"], ctxName);
      return;
    }
    if (t === "ThrowStatement") {
      inspectExpr(stmt["argument"], ctxName);
      return;
    }
    inspectExpr(stmt, ctxName);
  };

  const inspectStatements = (
    stmts: ReadonlyArray<unknown>,
    ctxName: string | undefined
  ): void => {
    prebindBlockDecls(stmts);
    for (const stmt of stmts) inspectStatement(stmt, ctxName);
  };

  inspectStatements(attempt.parsed.program.body, undefined);
  return findings;
};

const RUST_SKIP_TYPES = new Set([
  "line_comment",
  "block_comment",
  "attribute_item",
  "inner_attribute_item",
  "use_declaration",
  "extern_crate_declaration",
  "type_arguments",
  "type_parameters",
  "primitive_type",
  "generic_type",
  "reference_type",
  "array_type",
  "tuple_type",
  "function_type",
  "pointer_type",
  "scoped_type_identifier",
  "type_identifier",
  "lifetime",
  "where_clause",
]);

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

const unrawRust = (name: string): string => Str.replace(/^r#/u, "")(name);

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
      cur = cur.namedChildren[0] ?? null;
    } else if (cur.type === "type_cast_expression") {
      cur = cur.childForFieldName("value");
    } else if (cur.type === "try_expression") {
      cur = cur.namedChildren[0] ?? null;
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
      const args = cur.childForFieldName("arguments")?.namedChildren ?? [];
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

const rustPatternNames = (node: RustNode | null, out: Array<string>): void => {
  if (node === null) return;
  if (node.type === "identifier") {
    out.push(unrawRust(node.text));
    return;
  }
  if (node.type === "mutable_specifier" || node.type === "ref_pattern") {
    for (const c of node.namedChildren) rustPatternNames(c, out);
    return;
  }
  if (
    node.type === "tuple_pattern" ||
    node.type === "tuple_struct_pattern" ||
    node.type === "slice_pattern" ||
    node.type === "struct_pattern" ||
    node.type === "field_pattern" ||
    node.type === "mut_pattern"
  ) {
    for (const c of node.namedChildren) rustPatternNames(c, out);
  }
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
  return withRustTree(source, (tree) => {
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
    const scopes = new ScopeStack();

    const emit = (
      node: RustNode,
      code: C.ZeroMagicConstantViolationCode,
      ctxName: string | undefined,
      message: string
    ): void => {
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
      if (rootName === undefined || !isTrustedRoot(rootName, policy))
        return false;
      const b = scopes.get(rootName);
      return b !== "magic" && b !== "shadowed-config";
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
            : (node.namedChildren[0] ?? null);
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
        const arg = node.namedChildren[0] ?? null;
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
        const args = node.childForFieldName("arguments")?.namedChildren ?? [];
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
        const b = scopes.get(name);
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
          const b = scopes.get(name);
          if (b === "shadowed-config")
            return { kind: "magic", code: "untrusted-config-source" };
          if (b === "magic")
            return { kind: "magic", code: "aliased-magic-constant" };
        }
        const bPath = scopes.get(unrawRust(pathText));
        if (bPath === "shadowed-config")
          return { kind: "magic", code: "untrusted-config-source" };
        if (bPath === "magic")
          return { kind: "magic", code: "aliased-magic-constant" };
        return { kind: "dynamic" };
      }
      if (node.type === "field_expression") {
        const rootName = rustRootIdent(node.childForFieldName("value"));
        if (rootName !== undefined) {
          const b = scopes.get(rootName);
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
          return A.some(n.namedChildren, hasMagic);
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
        return isTrustedRoot(name, policy) ? "shadowed-config" : "magic";
      }
      return "dynamic";
    };

    const prebindRustItems = (items: ReadonlyArray<RustNode>): void => {
      const decls: Array<{
        readonly names: ReadonlyArray<string>;
        readonly init: RustNode | null;
      }> = [];
      for (const item of items) {
        if (item.type === "const_item" || item.type === "static_item") {
          const nm = item.childForFieldName("name");
          if (nm !== null) {
            decls.push({
              names: [unrawRust(nm.text)],
              init: item.childForFieldName("value"),
            });
          }
        } else if (item.type === "let_declaration") {
          const names: Array<string> = [];
          rustPatternNames(item.childForFieldName("pattern"), names);
          const init = item.childForFieldName("value");
          if (names.length > 0 && init !== null) decls.push({ names, init });
        } else if (item.type === "enum_item") {
          const nm = item.childForFieldName("name");
          const body = item.childForFieldName("body");
          if (nm !== null && body !== null) {
            const hasMagic = A.some(body.namedChildren, (v) => {
              if (v.type !== "enum_variant") return false;
              const val = v.childForFieldName("value");
              return val !== null && classifyRustExpr(val).kind !== "trivial";
            });
            if (hasMagic) {
              const enumName = unrawRust(nm.text);
              scopes.set(
                enumName,
                isTrustedRoot(enumName, policy) ? "shadowed-config" : "magic"
              );
            }
          }
        } else if (item.type === "mod_item") {
          const nm = item.childForFieldName("name");
          const body = item.childForFieldName("body");
          if (nm !== null && body !== null) {
            const hasMagicConst = A.some(body.namedChildren, (c) => {
              if (c.type !== "const_item" && c.type !== "static_item")
                return false;
              const val = c.childForFieldName("value");
              return val !== null && classifyRustExpr(val).kind !== "trivial";
            });
            if (hasMagicConst) {
              const modName = unrawRust(nm.text);
              scopes.set(
                modName,
                isTrustedRoot(modName, policy) ? "shadowed-config" : "magic"
              );
            }
          }
        }
      }
      for (let pass = 0; pass < 16; pass += 1) {
        let changed = false;
        for (const { names, init } of decls) {
          for (const name of names) {
            const next = bindingKindForRustInit(name, init);
            const prev = scopes.get(name);
            if (prev !== next) {
              scopes.set(name, next);
              changed = true;
            }
          }
        }
        if (!changed) break;
      }
    };

    const inspectRustNode = (
      node: RustNode | null,
      ctxName: string | undefined
    ): void => {
      if (node === null || RUST_SKIP_TYPES.has(node.type)) return;

      if (node.type === "const_item" || node.type === "static_item") {
        const nm = node.childForFieldName("name");
        const name = nm !== null ? unrawRust(nm.text) : ctxName;
        const val = node.childForFieldName("value");
        inspectRustNode(val, name);
        if (nm !== null)
          scopes.set(
            unrawRust(nm.text),
            bindingKindForRustInit(unrawRust(nm.text), val)
          );
        return;
      }

      if (node.type === "let_declaration") {
        const names: Array<string> = [];
        rustPatternNames(node.childForFieldName("pattern"), names);
        const val = node.childForFieldName("value");
        const nameHint = names[0] ?? ctxName;
        inspectRustNode(val, nameHint);
        if (val !== null) {
          for (const n of names) scopes.set(n, bindingKindForRustInit(n, val));
        }
        return;
      }

      if (node.type === "assignment_expression") {
        const left = node.childForFieldName("left");
        const right = node.childForFieldName("right");
        const names: Array<string> = [];
        rustPatternNames(left, names);
        inspectRustNode(right, names[0] ?? ctxName);
        for (const n of names)
          scopes.updateExisting(n, bindingKindForRustInit(n, right));
        if (names.length === 0) inspectRustNode(left, ctxName);
        return;
      }

      if (node.type === "function_item") {
        const fnName = node.childForFieldName("name");
        const nextCtx = fnName !== null ? unrawRust(fnName.text) : ctxName;
        scopes.push();
        const params = node.childForFieldName("parameters");
        if (params !== null) {
          for (const p of params.namedChildren) {
            if (p.type === "parameter") {
              const pNames: Array<string> = [];
              rustPatternNames(p.childForFieldName("pattern"), pNames);
              for (const n of pNames) scopes.set(n, "dynamic");
            } else if (p.type === "self_parameter") {
              scopes.set("self", "dynamic");
            }
          }
        }
        inspectRustNode(node.childForFieldName("body"), nextCtx);
        scopes.pop();
        return;
      }

      if (node.type === "closure_expression") {
        scopes.push();
        const params = node.childForFieldName("parameters");
        if (params !== null) {
          for (const p of params.namedChildren) {
            const pNames: Array<string> = [];
            rustPatternNames(p, pNames);
            for (const n of pNames) scopes.set(n, "dynamic");
          }
        }
        inspectRustNode(node.childForFieldName("body"), ctxName);
        scopes.pop();
        return;
      }

      if (node.type === "block" || node.type === "declaration_list") {
        scopes.push();
        prebindRustItems(node.namedChildren);
        for (const child of node.namedChildren) inspectRustNode(child, ctxName);
        scopes.pop();
        return;
      }

      if (
        node.type === "mod_item" ||
        node.type === "impl_item" ||
        node.type === "trait_item"
      ) {
        const body = node.childForFieldName("body");
        inspectRustNode(body, ctxName);
        return;
      }

      if (node.type === "enum_item") {
        const nm = node.childForFieldName("name");
        const enumName = nm !== null ? unrawRust(nm.text) : ctxName;
        const body = node.childForFieldName("body");
        if (body !== null) {
          for (const variant of body.namedChildren) {
            if (variant.type !== "enum_variant") continue;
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

      if (node.type === "integer_literal" || node.type === "float_literal") {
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
        const arg = node.namedChildren[0] ?? null;
        if (op === "-") {
          if (
            arg !== null &&
            (arg.type === "integer_literal" || arg.type === "float_literal")
          ) {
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
        const args = node.childForFieldName("arguments")?.namedChildren ?? [];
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
            inspectRustNode(args[1] ?? null, ctxName);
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
        inspectRustNode(fn, ctxName);
        for (const a of args) inspectRustNode(a, ctxName);
        return;
      }

      if (node.type === "field_expression") {
        const valueNode = node.childForFieldName("value");
        const fieldNode = node.childForFieldName("field");
        const rootName = rustRootIdent(valueNode);
        if (rootName !== undefined) {
          const b = scopes.get(rootName);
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
        return;
      }

      if (node.type === "scoped_identifier") {
        const pathNode = node.childForFieldName("path");
        const nameNode = node.childForFieldName("name");
        const pathText = pathNode?.text ?? "";
        const name = nameNode !== null ? unrawRust(nameNode.text) : "";
        if (pathText === "Self" || pathText === "self") {
          const b = scopes.get(name);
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
        const bPath = scopes.get(unrawRust(pathText));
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
        const b = scopes.get(name);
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
        }
        return;
      }

      if (node.type === "field_initializer") {
        const fieldName = node.childForFieldName("field")?.text;
        inspectRustNode(node.childForFieldName("value"), fieldName ?? ctxName);
        return;
      }

      for (const child of node.namedChildren) inspectRustNode(child, ctxName);
    };

    prebindRustItems(root.namedChildren);
    for (const child of root.namedChildren) inspectRustNode(child, undefined);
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

  if (checkedFiles.length === 0 && policy.requireNonEmptyMatches) {
    violations.push({
      code: "empty-math-scope",
      file: "<math-scope>",
      category: "syntax-or-target",
      message: `No source files matched declared mathPaths: ${A.join(policy.mathPaths, ", ")}`,
    });
  }

  return C.buildZeroMagicConstantVerdict({
    checkedFiles,
    skippedFiles,
    violations,
  });
};

export const evaluateZeroMagicConstantGateJson = (
  raw: string
): C.ZeroMagicConstantVerdict => {
  const decoded = C.decodeZeroMagicConstantInputJson(raw);
  if (R.isFailure(decoded)) {
    return C.makeZeroMagicConstantFailVerdict({
      code: "invalid-input",
      file: "<input>",
      category: "syntax-or-target",
      message: decoded.failure,
    });
  }
  return evaluateZeroMagicConstantGate(decoded.success);
};
