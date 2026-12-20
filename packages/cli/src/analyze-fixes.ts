import * as C from "@proofseam/contract";
import * as A from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";
import { parseSync } from "oxc-parser";

const JS_RE = /\.[cm]?[jt]sx?$/u;
const IDENT_RE = /^[A-Za-z_$][A-Za-z0-9_$]*$/u;
const RETURN_EXPR_RE = /^return[^\S\r\n\u2028\u2029]+([\s\S]+?)\s*;?\s*$/u;

export const AnalyzeFix = S.Struct({
  file: S.String,
  line: S.Number,
  code: C.ProofseamDiagnosticCode,
  rule: S.Literals(["pure-function-ctor", "pure-eval-literal"]),
  before: S.String,
  after: S.String,
});
export type AnalyzeFix = typeof AnalyzeFix.Type;

export interface TextEdit {
  readonly start: number;
  readonly end: number;
  readonly replacement: string;
  readonly fix: AnalyzeFix;
}

const isRec = (v: unknown): v is Record<string, unknown> =>
  typeof v === "object" && v !== null && !A.isArray(v);

const strProp = (v: unknown, k: string): string | null =>
  isRec(v) && typeof v[k] === "string" ? v[k] : null;

const numProp = (v: unknown, k: string): number | null =>
  isRec(v) && typeof v[k] === "number" ? v[k] : null;

const identOf = (v: unknown): string | null =>
  strProp(v, "type") === "Identifier" ? strProp(v, "name") : null;

const memberChain = (v: unknown): ReadonlyArray<string> | null => {
  const id = identOf(v);
  if (id !== null) return [id];
  if (!isRec(v) || v["type"] !== "MemberExpression" || v["computed"] === true)
    return null;
  const obj = memberChain(v["object"]);
  const prop = identOf(v["property"]);
  return obj !== null && prop !== null ? [...obj, prop] : null;
};

const stripGlobal = (chain: ReadonlyArray<string>) =>
  chain[0] === "globalThis" || chain[0] === "window" || chain[0] === "self"
    ? chain.slice(1)
    : chain;

const lineOffsets = (src: string): ReadonlyArray<number> => {
  const out = [0];
  for (let i = 0; i < src.length; i += 1) if (src[i] === "\n") out.push(i + 1);
  return out;
};

const lineForOffset = (starts: ReadonlyArray<number>, offset: number) => {
  let [lo, hi] = [0, starts.length - 1];
  while (lo <= hi) {
    const mid = (lo + hi) >> 1;
    if ((starts[mid] ?? 0) <= offset) lo = mid + 1;
    else hi = mid - 1;
  }
  return Math.max(1, hi + 1);
};

const walkAst = (
  node: unknown,
  visit: (n: Record<string, unknown>) => void
): void => {
  if (A.isArray(node)) {
    for (const child of node) walkAst(child, visit);
    return;
  }
  if (!isRec(node)) return;
  visit(node);
  for (const [, val] of Rec.toEntries(node)) walkAst(val, visit);
};

const RESERVED_IDS = new Set([
  "arguments",
  "await",
  "break",
  "case",
  "catch",
  "class",
  "const",
  "continue",
  "debugger",
  "default",
  "delete",
  "do",
  "else",
  "enum",
  "eval",
  "export",
  "extends",
  "false",
  "finally",
  "for",
  "function",
  "if",
  "implements",
  "import",
  "in",
  "instanceof",
  "interface",
  "let",
  "new",
  "null",
  "package",
  "private",
  "protected",
  "public",
  "return",
  "static",
  "super",
  "switch",
  "this",
  "throw",
  "true",
  "try",
  "typeof",
  "var",
  "void",
  "while",
  "with",
  "yield",
]);

const hasLegacyOctalEscape = (raw: string): boolean => {
  for (let i = 0; i < raw.length; i += 1) {
    if (raw[i] !== "\\") continue;
    const next = raw[i + 1] ?? "";
    if (/^[1-9]$/u.test(next)) return true;
    if (next === "0" && /^[0-9]$/u.test(raw[i + 2] ?? "")) return true;
    i += 1;
  }
  return false;
};

const stringLiteralValue = (node: unknown): string | null => {
  if (!isRec(node) || node["type"] !== "Literal") return null;
  return typeof node["value"] === "string" ? node["value"] : null;
};

const isPureExprWithAllowedIds = (
  node: unknown,
  allowedIds: ReadonlySet<string>
): boolean => {
  if (A.isArray(node))
    return A.every(node, (c) => isPureExprWithAllowedIds(c, allowedIds));
  if (!isRec(node)) return true;
  const t = strProp(node, "type");
  if (t === null) return true;
  if (t === "Identifier") {
    const name = strProp(node, "name");
    return name !== null && allowedIds.has(name);
  }
  if (
    t === "Literal" ||
    t === "UnaryExpression" ||
    t === "BinaryExpression" ||
    t === "LogicalExpression" ||
    t === "ConditionalExpression" ||
    t === "ArrayExpression" ||
    t === "ObjectExpression" ||
    t === "Property" ||
    t === "ParenthesizedExpression" ||
    t === "SpreadElement" ||
    t === "SequenceExpression" ||
    t === "TemplateLiteral" ||
    t === "TemplateElement"
  ) {
    if (t === "UnaryExpression" && node["operator"] === "delete") return false;
    if (t === "Literal") {
      const raw = strProp(node, "raw") ?? "";
      if (typeof node["value"] === "number" && /^0\d/u.test(raw)) return false;
      if (typeof node["value"] === "string" && hasLegacyOctalEscape(raw))
        return false;
    }
    if (t === "TemplateElement") {
      const tplVal = node["value"];
      const raw = isRec(tplVal) ? strProp(tplVal, "raw") : null;
      if (raw !== null && hasLegacyOctalEscape(raw)) return false;
    }
    if (t === "Property" && node["computed"] === true) return false;
    for (const [k, v] of Rec.toEntries(node)) {
      if (k === "key" && t === "Property") {
        if (
          isRec(v) &&
          v["type"] === "Literal" &&
          !isPureExprWithAllowedIds(v, allowedIds)
        )
          return false;
        continue;
      }
      if (
        typeof v === "object" &&
        v !== null &&
        !isPureExprWithAllowedIds(v, allowedIds)
      )
        return false;
    }
    return true;
  }
  return false;
};

const isPureStaticExpr = (node: unknown): boolean =>
  isPureExprWithAllowedIds(node, new Set());

const parseSingleExpression = (
  filename: string,
  exprSrc: string
): Record<string, unknown> | null => {
  const wrapped = `(${exprSrc})`;
  const parsed = parseSync(filename, wrapped);
  if (parsed.errors.length > 0) return null;
  const body = parsed.program.body;
  if (body.length !== 1) return null;
  const stmt = body[0];
  if (!isRec(stmt) || stmt["type"] !== "ExpressionStatement") return null;
  let expr = stmt["expression"];
  while (isRec(expr) && expr["type"] === "ParenthesizedExpression")
    expr = expr["expression"];
  return isRec(expr) ? expr : null;
};

const isSafeFunctionBody = (
  filename: string,
  params: ReadonlyArray<string>,
  rawBody: string,
  bodyExpr: string
): boolean => {
  const fnSrc = `function __pf(${A.join(params, ", ")}) { ${rawBody} }`;
  const fnParsed = parseSync(filename, fnSrc);
  if (fnParsed.errors.length > 0) return false;
  const fnBody = fnParsed.program.body;
  if (fnBody.length !== 1) return false;
  const fnDecl = fnBody[0];
  if (!isRec(fnDecl) || fnDecl["type"] !== "FunctionDeclaration") return false;
  const block = fnDecl["body"];
  if (!isRec(block) || !A.isArray(block["body"]) || block["body"].length !== 1)
    return false;
  const retStmt = block["body"][0];
  if (
    !isRec(retStmt) ||
    retStmt["type"] !== "ReturnStatement" ||
    !isRec(retStmt["argument"])
  )
    return false;

  const arrowSrc = `(${A.join(params, ", ")}) => (${bodyExpr})`;
  const parsed = parseSync(filename, arrowSrc);
  if (parsed.errors.length > 0) return false;
  const body = parsed.program.body;
  if (body.length !== 1) return false;
  const stmt = body[0];
  if (!isRec(stmt) || stmt["type"] !== "ExpressionStatement") return false;
  const fn = stmt["expression"];
  if (!isRec(fn) || fn["type"] !== "ArrowFunctionExpression") return false;
  const allowed = new Set(params);
  return isPureExprWithAllowedIds(fn["body"], allowed);
};

const planFunctionCtorFix = (
  filename: string,
  source: string,
  starts: ReadonlyArray<number>,
  node: Record<string, unknown>
): TextEdit | null => {
  const start = numProp(node, "start");
  const end = numProp(node, "end");
  const args = node["arguments"];
  if (start === null || end === null || !A.isArray(args) || args.length === 0)
    return null;
  const parts: Array<string> = [];
  for (const arg of args) {
    const val = stringLiteralValue(arg);
    if (val === null) return null;
    parts.push(val);
  }
  const rawBody = parts[parts.length - 1] ?? "";
  const paramParts = parts.slice(0, -1);
  const params: Array<string> = [];
  for (const rawParam of paramParts) {
    for (const seg of Str.split(",")(rawParam)) {
      const pName = Str.trim(seg);
      if (pName === "") continue;
      if (!IDENT_RE.test(pName) || RESERVED_IDS.has(pName)) return null;
      params.push(pName);
    }
  }
  if (A.dedupe(params).length !== params.length) return null;
  const m = RETURN_EXPR_RE.exec(Str.trim(rawBody));
  if (!m?.[1]) return null;
  const bodyExpr = Str.trim(m[1]);
  if (Str.includes(";")(bodyExpr)) return null;
  if (!isSafeFunctionBody(filename, params, rawBody, bodyExpr)) return null;
  const exprNode = parseSingleExpression(filename, bodyExpr);
  if (exprNode === null) return null;
  const wrappedBody =
    strProp(exprNode, "type") === "ObjectExpression"
      ? `(${bodyExpr})`
      : bodyExpr;
  const replacement = `((${A.join(params, ", ")}) => ${wrappedBody})`;
  const before = Str.slice(start, end)(source);
  return {
    start,
    end,
    replacement,
    fix: {
      file: filename,
      line: lineForOffset(starts, start),
      code: "PROOFSEAM_UNSAFE_CODE",
      rule: "pure-function-ctor",
      before,
      after: replacement,
    },
  };
};

const planEvalFix = (
  filename: string,
  source: string,
  starts: ReadonlyArray<number>,
  node: Record<string, unknown>
): TextEdit | null => {
  const start = numProp(node, "start");
  const end = numProp(node, "end");
  const args = node["arguments"];
  if (start === null || end === null || !A.isArray(args) || args.length !== 1)
    return null;
  const rawExpr = stringLiteralValue(args[0]);
  if (rawExpr === null) return null;
  const trimmed = Str.trim(Str.replace(/;+\s*$/u, "")(Str.trim(rawExpr)));
  if (trimmed === "" || Str.startsWith("{")(trimmed)) return null;
  const exprNode = parseSingleExpression(filename, trimmed);
  if (exprNode === null || !isPureStaticExpr(exprNode)) return null;
  const replacement = `(${trimmed})`;
  const before = Str.slice(start, end)(source);
  return {
    start,
    end,
    replacement,
    fix: {
      file: filename,
      line: lineForOffset(starts, start),
      code: "PROOFSEAM_UNSAFE_CODE",
      rule: "pure-eval-literal",
      before,
      after: replacement,
    },
  };
};

export const planSourceFixes = (input: {
  readonly filename: string;
  readonly source: string;
}): ReadonlyArray<TextEdit> => {
  if (!JS_RE.test(input.filename)) return [];
  const parsed = parseSync(input.filename, input.source);
  if (parsed.errors.length > 0) return [];
  const starts = lineOffsets(input.source);
  const candidates: Array<TextEdit> = [];
  walkAst(parsed.program, (node) => {
    const t = strProp(node, "type");
    if (t !== "CallExpression" && t !== "NewExpression") return;
    const raw = memberChain(node["callee"]);
    const chain = raw ? stripGlobal(raw) : null;
    if (!chain) return;
    const name = A.join(chain, ".");
    if (name === "Function") {
      const edit = planFunctionCtorFix(
        input.filename,
        input.source,
        starts,
        node
      );
      if (edit !== null) candidates.push(edit);
    } else if (t === "CallExpression" && name === "eval") {
      const edit = planEvalFix(input.filename, input.source, starts, node);
      if (edit !== null) candidates.push(edit);
    }
  });
  const sorted = A.sort(
    candidates,
    Order.combine(
      Order.mapInput(Order.Number, (e: TextEdit) => e.start),
      Order.mapInput(Order.Number, (e: TextEdit) => -(e.end - e.start))
    )
  );
  const accepted: Array<TextEdit> = [];
  let cursor = -1;
  for (const edit of sorted) {
    if (edit.start < cursor) continue;
    accepted.push(edit);
    cursor = edit.end;
  }
  return accepted;
};

export const applyTextEdits = (input: {
  readonly filename: string;
  readonly source: string;
  readonly edits: ReadonlyArray<TextEdit>;
}): Result.Result<string, string> => {
  const { filename, source, edits } = input;
  if (edits.length === 0) return Result.succeed(source);
  let next = source;
  const desc = A.sort(
    edits,
    Order.mapInput(Order.Number, (e: TextEdit) => -e.start)
  );
  for (const edit of desc) {
    next = `${Str.slice(0, edit.start)(next)}${edit.replacement}${Str.slice(edit.end)(next)}`;
  }
  const reparsed = parseSync(filename, next);
  if (reparsed.errors.length > 0)
    return Result.fail(
      `Mechanical rewrite produced invalid syntax in ${filename}`
    );
  return Result.succeed(next);
};
