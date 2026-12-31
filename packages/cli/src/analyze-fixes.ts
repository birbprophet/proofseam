import * as C from "@proofseam/core/contract";
import { parseJsSync } from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as Ord from "effect/Order";
import * as D from "effect/Record";
import * as R from "effect/Result";
import * as S from "effect/Schema";
import * as T from "effect/String";

import * as Sh from "./cli-shared.ts";

const JS_RE = /\.[cm]?[jt]sx?$/u;
const IDENT_RE = /^[A-Za-z_$][A-Za-z0-9_$]*$/u;
const RET_RE = /^return[^\S\r\n\u2028\u2029]+([\s\S]+?)\s*;?\s*$/u;
const RESERVED = Sh.ws(
  "arguments await break case catch class const continue debugger default delete do else enum eval export extends false finally for function if implements import in instanceof interface let new null package private protected public return static super switch this throw true try typeof var void while with yield"
);
const PURE = Sh.ws(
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

const ts = (v: unknown) => Sh.propS({ v, k: "type" });
const strLit = (v: unknown) =>
  Sh.isRec(v) && v["type"] === "Literal" && typeof v["value"] === "string"
    ? v["value"]
    : null;
const legacyOctal = (raw: string) => {
  for (let i = 0; i < raw.length; i += 1) {
    if (raw[i] !== "\\") continue;
    const nx = raw[i + 1] ?? "";
    if (
      /^[1-9]$/u.test(nx) ||
      (nx === "0" && /^[0-9]$/u.test(raw[i + 2] ?? ""))
    )
      return true;
    i += 1;
  }
  return false;
};
const isPure = (n: unknown, ok: ReadonlySet<string>): boolean => {
  if (A.isArray(n)) return A.every(n, (c) => isPure(c, ok));
  if (!Sh.isRec(n)) return true;
  const t = ts(n);
  if (t === null) return true;
  if (t === "Identifier") {
    const nm = Sh.propS({ v: n, k: "name" });
    return nm !== null && ok.has(nm);
  }
  if (!PURE.has(t) || (t === "UnaryExpression" && n["operator"] === "delete"))
    return false;
  if (t === "Literal") {
    const raw = Sh.propS({ v: n, k: "raw" }) ?? "";
    if (typeof n["value"] === "number" && /^0\d/u.test(raw)) return false;
    if (typeof n["value"] === "string" && legacyOctal(raw)) return false;
  }
  if (t === "TemplateElement") {
    const raw = Sh.isRec(n["value"])
      ? Sh.propS({ v: n["value"], k: "raw" })
      : null;
    if (raw !== null && legacyOctal(raw)) return false;
  }
  if (t === "Property" && n["computed"] === true) return false;
  for (const [k, v] of D.toEntries(n)) {
    if (k === "key" && t === "Property") {
      if (Sh.isRec(v) && v["type"] === "Literal" && !isPure(v, ok))
        return false;
      continue;
    }
    if (typeof v === "object" && v !== null && !isPure(v, ok)) return false;
  }
  return true;
};
const parseBody = (filename: string, source: string) => {
  const p = parseJsSync({ filename, source });
  return p.errors.length > 0 ? null : p.program.body;
};
const parseExpr = (filename: string, expr: string) => {
  const body = parseBody(filename, `(${expr})`);
  const st = body?.length === 1 ? body[0] : null;
  if (!Sh.isRec(st) || st["type"] !== "ExpressionStatement") return null;
  let ex = st["expression"];
  while (Sh.isRec(ex) && ex["type"] === "ParenthesizedExpression")
    ex = ex["expression"];
  return Sh.isRec(ex) ? ex : null;
};
const safeBody = (
  filename: string,
  params: ReadonlyArray<string>,
  raw: string,
  expr: string
) => {
  const ps = A.join(params, ", ");
  const fnB = parseBody(filename, `function __pf(${ps}) { ${raw} }`);
  const d = fnB?.length === 1 ? fnB[0] : null;
  const blk = Sh.isRec(d) ? d["body"] : null;
  if (
    !Sh.isRec(d) ||
    d["type"] !== "FunctionDeclaration" ||
    !Sh.isRec(blk) ||
    !A.isArray(blk["body"]) ||
    blk["body"].length !== 1
  )
    return false;
  const ret = blk["body"][0];
  if (
    !Sh.isRec(ret) ||
    ret["type"] !== "ReturnStatement" ||
    !Sh.isRec(ret["argument"])
  )
    return false;
  const b = parseBody(filename, `(${ps}) => (${expr})`);
  const st = b?.length === 1 ? b[0] : null;
  const fn =
    Sh.isRec(st) && st["type"] === "ExpressionStatement"
      ? st["expression"]
      : null;
  return (
    Sh.isRec(fn) &&
    fn["type"] === "ArrowFunctionExpression" &&
    isPure(fn["body"], new Set(params))
  );
};
const mkEdit = (
  file: string,
  src: string,
  n: Record<string, unknown>,
  after: string,
  rule: AnalyzeFix["rule"]
): TextEdit | null => {
  const start = Sh.propN({ v: n, k: "start" });
  const end = Sh.propN({ v: n, k: "end" });
  if (start === null || end === null) return null;
  return {
    start,
    end,
    replacement: after,
    fix: {
      file,
      line: Sh.lineAt({ src, off: start }),
      code: "PROOFSEAM_UNSAFE_CODE",
      rule,
      before: T.slice(start, end)(src),
      after,
    },
  };
};
const planFn = (file: string, src: string, n: Record<string, unknown>) => {
  const args = n["arguments"];
  if (!A.isArray(args) || args.length === 0) return null;
  const parts: Array<string> = [];
  for (const a of args) {
    const v = strLit(a);
    if (v === null) return null;
    parts.push(v);
  }
  const raw = parts[parts.length - 1] ?? "";
  const params = A.flatMap(parts.slice(0, -1), (s) =>
    A.filter(A.map(T.split(",")(s), T.trim), (p) => p !== "")
  );
  if (
    A.some(params, (p) => !IDENT_RE.test(p) || RESERVED.has(p)) ||
    new Set(params).size !== params.length
  )
    return null;
  const m = RET_RE.exec(T.trim(raw));
  const expr = m?.[1] ? T.trim(m[1]) : "";
  if (!expr || T.includes(";")(expr) || !safeBody(file, params, raw, expr))
    return null;
  const node = parseExpr(file, expr);
  if (node === null) return null;
  const body = ts(node) === "ObjectExpression" ? `(${expr})` : expr;
  return mkEdit(
    file,
    src,
    n,
    `((${A.join(params, ", ")}) => ${body})`,
    "pure-function-ctor"
  );
};
const planEval = (file: string, src: string, n: Record<string, unknown>) => {
  const args = n["arguments"];
  const raw = A.isArray(args) && args.length === 1 ? strLit(args[0]) : null;
  if (raw === null) return null;
  const s = T.trim(T.replace(/;+\s*$/u, "")(T.trim(raw)));
  if (s === "" || T.startsWith("{")(s)) return null;
  const node = parseExpr(file, s);
  return node !== null && isPure(node, new Set())
    ? mkEdit(file, src, n, `(${s})`, "pure-eval-literal")
    : null;
};
export const mayHaveFixCandidate = (source: string): boolean =>
  T.includes("\\")(source) ||
  T.includes("eval")(source) ||
  T.includes("Function")(source);
export const planSourceFixes = (input: {
  readonly filename: string;
  readonly source: string;
  readonly parsed?: ReturnType<typeof parseJsSync> | undefined;
}): ReadonlyArray<TextEdit> => {
  if (!JS_RE.test(input.filename) || !mayHaveFixCandidate(input.source))
    return [];
  const p = parseJsSync(input);
  if (p.errors.length > 0) return [];
  const cands: Array<TextEdit> = [];
  Sh.walkAst({
    node: p.program,
    visit: (n) => {
      const t = ts(n);
      if (t !== "CallExpression" && t !== "NewExpression") return;
      const raw = Sh.memberChain(n["callee"]);
      const nm = raw ? A.join(Sh.stripGlobal(raw), ".") : "";
      let edit: TextEdit | null = null;
      if (nm === "Function") edit = planFn(input.filename, input.source, n);
      else if (t === "CallExpression" && nm === "eval")
        edit = planEval(input.filename, input.source, n);
      if (edit !== null) cands.push(edit);
    },
  });
  const sorted = A.sort(
    cands,
    Ord.combine(
      Ord.mapInput(Ord.Number, (e: TextEdit) => e.start),
      Ord.mapInput(Ord.Number, (e: TextEdit) => -(e.end - e.start))
    )
  );
  const out: Array<TextEdit> = [];
  let cur = -1;
  for (const e of sorted)
    if (e.start >= cur) {
      out.push(e);
      cur = e.end;
    }
  return out;
};
export const applyTextEdits = (input: {
  readonly filename: string;
  readonly source: string;
  readonly edits: ReadonlyArray<TextEdit>;
}): R.Result<string, string> => {
  const { filename, source, edits } = input;
  if (edits.length === 0) return R.succeed(source);
  let next = source;
  for (const e of A.sort(
    edits,
    Ord.mapInput(Ord.Number, (x: TextEdit) => -x.start)
  ))
    next = `${T.slice(0, e.start)(next)}${e.replacement}${T.slice(e.end)(next)}`;
  return parseJsSync({ filename, source: next }).errors.length > 0
    ? R.fail(`Mechanical rewrite produced invalid syntax in ${filename}`)
    : R.succeed(next);
};
