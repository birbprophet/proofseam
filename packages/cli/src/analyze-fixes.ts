import * as C from "@proofseam/core/contract";
import { parseJsSync } from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const JS_RE = /\.[cm]?[jt]sx?$/u;
const IDENT_RE = /^[A-Za-z_$][A-Za-z0-9_$]*$/u;
const RETURN_EXPR_RE = /^return[^\S\r\n\u2028\u2029]+([\s\S]+?)\s*;?\s*$/u;
const ws = (s: string) => new Set(Str.split(" ")(s));
const RESERVED_IDS = ws(
  "arguments await break case catch class const continue debugger default delete do else enum eval export extends false finally for function if implements import in instanceof interface let new null package private protected public return static super switch this throw true try typeof var void while with yield"
);
const PURE_TYPES = ws(
  "Literal UnaryExpression BinaryExpression LogicalExpression ConditionalExpression ArrayExpression ObjectExpression Property ParenthesizedExpression SpreadElement SequenceExpression TemplateLiteral TemplateElement"
);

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
const lineForOffset = (src: string, offset: number) =>
  Str.split("\n")(Str.slice(0, offset)(src)).length;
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

const stringLiteralValue = (node: unknown): string | null =>
  isRec(node) && node["type"] === "Literal" && typeof node["value"] === "string"
    ? node["value"]
    : null;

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
  if (!PURE_TYPES.has(t)) return false;
  if (t === "UnaryExpression" && node["operator"] === "delete") return false;
  if (t === "Literal") {
    const raw = strProp(node, "raw") ?? "";
    if (typeof node["value"] === "number" && /^0\d/u.test(raw)) return false;
    if (typeof node["value"] === "string" && hasLegacyOctalEscape(raw))
      return false;
  }
  if (t === "TemplateElement") {
    const raw = isRec(node["value"]) ? strProp(node["value"], "raw") : null;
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
};

const isPureStaticExpr = (node: unknown): boolean =>
  isPureExprWithAllowedIds(node, new Set());

const parseProgram = (
  filename: string,
  source: string
): ReadonlyArray<unknown> | null => {
  const parsed = parseJsSync({ filename, source });
  return parsed.errors.length > 0 ? null : parsed.program.body;
};

const parseSingleExpression = (
  filename: string,
  exprSrc: string
): Record<string, unknown> | null => {
  const body = parseProgram(filename, `(${exprSrc})`);
  if (body?.length !== 1) return null;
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
  const fnBody = parseProgram(
    filename,
    `function __pf(${A.join(params, ", ")}) { ${rawBody} }`
  );
  if (fnBody?.length !== 1) return false;
  const fnDecl = fnBody[0];
  const block = isRec(fnDecl) ? fnDecl["body"] : null;
  if (
    !isRec(fnDecl) ||
    fnDecl["type"] !== "FunctionDeclaration" ||
    !isRec(block) ||
    !A.isArray(block["body"]) ||
    block["body"].length !== 1
  )
    return false;
  const retStmt = block["body"][0];
  if (
    !isRec(retStmt) ||
    retStmt["type"] !== "ReturnStatement" ||
    !isRec(retStmt["argument"])
  )
    return false;
  const body = parseProgram(
    filename,
    `(${A.join(params, ", ")}) => (${bodyExpr})`
  );
  if (body?.length !== 1) return false;
  const stmt = body[0];
  if (!isRec(stmt) || stmt["type"] !== "ExpressionStatement") return false;
  const fn = stmt["expression"];
  return (
    isRec(fn) &&
    fn["type"] === "ArrowFunctionExpression" &&
    isPureExprWithAllowedIds(fn["body"], new Set(params))
  );
};

const makeEdit = (
  filename: string,
  source: string,
  start: number,
  end: number,
  replacement: string,
  rule: AnalyzeFix["rule"]
): TextEdit => ({
  start,
  end,
  replacement,
  fix: {
    file: filename,
    line: lineForOffset(source, start),
    code: "PROOFSEAM_UNSAFE_CODE",
    rule,
    before: Str.slice(start, end)(source),
    after: replacement,
  },
});

const planFunctionCtorFix = (
  filename: string,
  source: string,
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
  const params = A.flatMap(parts.slice(0, -1), (rawParam) =>
    A.filter(
      A.map(Str.split(",")(rawParam), (seg) => Str.trim(seg)),
      (p) => p !== ""
    )
  );
  if (
    A.some(params, (p) => !IDENT_RE.test(p) || RESERVED_IDS.has(p)) ||
    new Set(params).size !== params.length
  )
    return null;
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
  return makeEdit(
    filename,
    source,
    start,
    end,
    `((${A.join(params, ", ")}) => ${wrappedBody})`,
    "pure-function-ctor"
  );
};

const planEvalFix = (
  filename: string,
  source: string,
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
  return makeEdit(
    filename,
    source,
    start,
    end,
    `(${trimmed})`,
    "pure-eval-literal"
  );
};

export const planSourceFixes = (input: {
  readonly filename: string;
  readonly source: string;
}): ReadonlyArray<TextEdit> => {
  if (!JS_RE.test(input.filename)) return [];
  const parsed = parseJsSync(input);
  if (parsed.errors.length > 0) return [];
  const candidates: Array<TextEdit> = [];
  walkAst(parsed.program, (node) => {
    const t = strProp(node, "type");
    if (t !== "CallExpression" && t !== "NewExpression") return;
    const raw = memberChain(node["callee"]);
    const chain = raw ? stripGlobal(raw) : null;
    if (!chain) return;
    const name = A.join(chain, ".");
    let edit: TextEdit | null = null;
    if (name === "Function")
      edit = planFunctionCtorFix(input.filename, input.source, node);
    else if (t === "CallExpression" && name === "eval")
      edit = planEvalFix(input.filename, input.source, node);
    if (edit !== null) candidates.push(edit);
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
  for (const edit of A.sort(
    edits,
    Order.mapInput(Order.Number, (e: TextEdit) => -e.start)
  ))
    next = `${Str.slice(0, edit.start)(next)}${edit.replacement}${Str.slice(edit.end)(next)}`;
  return parseJsSync({ filename, source: next }).errors.length > 0
    ? Result.fail(`Mechanical rewrite produced invalid syntax in ${filename}`)
    : Result.succeed(next);
};
