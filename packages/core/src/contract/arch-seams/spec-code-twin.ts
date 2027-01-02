import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as Str from "effect/String";

import type { SeamRec } from "../seam-value.ts";
import { parseStrictJson } from "../strict-json.ts";
import { sha256Digest } from "../text.ts";
import type {
  ArchSeamFinding,
  SpecCodeTwinSeamDecl,
  SpockContractClauseKind,
  SpockTraceObservation,
  TwinReceiptObservation,
} from "./schema.ts";
import { MAX_ARCH_SEAM_TRACE_STEPS } from "./schema.ts";

interface SpockToken {
  readonly kind: "ident" | "number" | "string" | "op";
  readonly text: string;
}

interface SpockContractClause {
  readonly kind: SpockContractClauseKind;
  readonly actionName: string | null;
  readonly exprText: string;
  readonly tokens: ReadonlyArray<SpockToken>;
}

interface SpockActionDecl {
  readonly name: string;
  readonly params: ReadonlyArray<string>;
  readonly clauses: ReadonlyArray<SpockContractClause>;
}

interface ParsedSpockSpec {
  readonly models: ReadonlySet<string>;
  readonly structFields: ReadonlySet<string>;
  readonly actions: ReadonlyMap<string, SpockActionDecl>;
  readonly allClauses: ReadonlyArray<SpockContractClause>;
}

const TS_PARSE_OPTS = {
  sourceType: "module" as const,
  plugins: ["typescript" as const, "jsx" as const],
  errorRecovery: false,
};

const isRec = (v: unknown): v is SeamRec =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const tokenizeSpock = (
  source: string
): R.Result<ReadonlyArray<SpockToken>, string> => {
  const tokens: Array<SpockToken> = [];
  const len = source.length;
  let i = 0;
  while (i < len) {
    const ch = source[i] ?? "";
    if (/\s/u.test(ch)) {
      i += 1;
      continue;
    }
    if (ch === "/" && source[i + 1] === "/") {
      i += 2;
      while (i < len && source[i] !== "\n") i += 1;
      continue;
    }
    if (ch === "/" && source[i + 1] === "*") {
      i += 2;
      let closed = false;
      while (i + 1 < len) {
        if (source[i] === "*" && source[i + 1] === "/") {
          i += 2;
          closed = true;
          break;
        }
        i += 1;
      }
      if (!closed) return R.fail("Unterminated block comment in Spock spec");
      continue;
    }
    if (ch === '"') {
      i += 1;
      let val = "";
      let closed = false;
      while (i < len) {
        const c = source[i] ?? "";
        if (c === "\\") {
          const next = source[i + 1];
          if (next === undefined) break;
          val += next;
          i += 2;
          continue;
        }
        if (c === '"') {
          i += 1;
          closed = true;
          break;
        }
        val += c;
        i += 1;
      }
      if (!closed) return R.fail("Unterminated string literal in Spock spec");
      tokens.push({ kind: "string", text: val });
      continue;
    }
    if (/[0-9]/u.test(ch)) {
      let end = i + 1;
      while (end < len && /[0-9_]/u.test(source[end] ?? "")) end += 1;
      tokens.push({
        kind: "number",
        text: Str.replaceAll("_", "")(Str.slice(i, end)(source)),
      });
      i = end;
      continue;
    }
    if (/[A-Za-z_]/u.test(ch)) {
      let end = i + 1;
      while (end < len && /[A-Za-z0-9_]/u.test(source[end] ?? "")) end += 1;
      tokens.push({ kind: "ident", text: Str.slice(i, end)(source) });
      i = end;
      continue;
    }
    const three = Str.slice(i, i + 3)(source);
    if (three === "==>") {
      tokens.push({ kind: "op", text: three });
      i += 3;
      continue;
    }
    const two = Str.slice(i, i + 2)(source);
    if (
      two === "==" ||
      two === "!=" ||
      two === "<=" ||
      two === ">=" ||
      two === "&&" ||
      two === "||" ||
      two === "::" ||
      two === "->" ||
      two === ".."
    ) {
      tokens.push({ kind: "op", text: two });
      i += 2;
      continue;
    }
    tokens.push({ kind: "op", text: ch });
    i += 1;
  }
  return R.succeed(tokens);
};

const clauseKindOf = (
  tok: SpockToken | undefined
): SpockContractClauseKind | undefined => {
  if (tok?.kind !== "ident") return undefined;
  if (
    tok.text === "requires" ||
    tok.text === "ensures" ||
    tok.text === "guarantees"
  )
    return tok.text;
  return undefined;
};

const skipBalanced = (
  tokens: ReadonlyArray<SpockToken>,
  start: number,
  open: string,
  close: string
): number => {
  let depth = 0;
  for (let i = start; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t?.kind === "op" && t.text === open) depth += 1;
    else if (t?.kind === "op" && t.text === close) {
      depth -= 1;
      if (depth === 0) return i;
    }
  }
  return -1;
};

const parseActionParams = (
  paramTokens: ReadonlyArray<SpockToken>
): ReadonlyArray<string> => {
  const params: Array<string> = [];
  let i = 0;
  while (i < paramTokens.length) {
    const tok = paramTokens[i];
    if (tok?.kind === "ident") {
      if (tok.text !== "self") params.push(tok.text);
      while (
        i < paramTokens.length &&
        !(paramTokens[i]?.kind === "op" && paramTokens[i]?.text === ",")
      )
        i += 1;
    }
    i += 1;
  }
  return params;
};

const parseSpockSpec = (source: string): R.Result<ParsedSpockSpec, string> => {
  const tokRes = tokenizeSpock(source);
  if (R.isFailure(tokRes)) return R.fail(tokRes.failure);
  const tokens = tokRes.success;
  if (tokens.length === 0) return R.fail("Spock spec is empty");
  const models = new Set<string>();
  const structFields = new Set<string>();
  const actions = new Map<string, SpockActionDecl>();
  const allClauses: Array<SpockContractClause> = [];

  for (let i = 0; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t?.kind !== "ident") continue;
    if (t.text === "model") {
      const nameTok = tokens[i + 1];
      if (nameTok?.kind === "ident") models.add(nameTok.text);
      continue;
    }
    if (t.text === "struct") {
      const openIdx = i + 2;
      const openTok = tokens[openIdx];
      if (openTok?.kind === "op" && openTok.text === "{") {
        const closeIdx = skipBalanced(tokens, openIdx, "{", "}");
        if (closeIdx < 0) return R.fail("Unterminated struct in Spock spec");
        let j = openIdx + 1;
        while (j < closeIdx) {
          const fName = tokens[j];
          const colon = tokens[j + 1];
          if (
            fName?.kind === "ident" &&
            colon?.kind === "op" &&
            colon.text === ":"
          ) {
            structFields.add(fName.text);
            while (
              j < closeIdx &&
              !(tokens[j]?.kind === "op" && tokens[j]?.text === ",")
            )
              j += 1;
          }
          j += 1;
        }
        i = closeIdx;
      }
      continue;
    }
    if (t.text === "action") {
      const nameTok = tokens[i + 1];
      const openParen = tokens[i + 2];
      if (
        nameTok?.kind !== "ident" ||
        openParen?.kind !== "op" ||
        openParen.text !== "("
      )
        continue;
      const closeParen = skipBalanced(tokens, i + 2, "(", ")");
      if (closeParen < 0)
        return R.fail(`Unterminated params in action ${nameTok.text}`);
      const params = parseActionParams(tokens.slice(i + 3, closeParen));
      let j = closeParen + 1;
      if (tokens[j]?.kind === "op" && tokens[j]?.text === "->") {
        j += 1;
        while (
          j < tokens.length &&
          clauseKindOf(tokens[j]) === undefined &&
          !(tokens[j]?.kind === "op" && tokens[j]?.text === "{")
        )
          j += 1;
      }
      const actionClauses: Array<SpockContractClause> = [];
      for (
        let clauseKind = clauseKindOf(tokens[j]);
        j < tokens.length && clauseKind !== undefined;
        clauseKind = clauseKindOf(tokens[j])
      ) {
        j += 1;
        const start = j;
        let pDepth = 0;
        let bDepth = 0;
        while (j < tokens.length) {
          const cur = tokens[j];
          if (cur?.kind === "op" && cur.text === "(") pDepth += 1;
          else if (cur?.kind === "op" && cur.text === ")" && pDepth > 0)
            pDepth -= 1;
          else if (cur?.kind === "op" && cur.text === "{") {
            if (pDepth === 0 && bDepth === 0) break;
            bDepth += 1;
          } else if (cur?.kind === "op" && cur.text === "}" && bDepth > 0)
            bDepth -= 1;
          else if (
            pDepth === 0 &&
            bDepth === 0 &&
            clauseKindOf(cur) !== undefined
          )
            break;
          j += 1;
        }
        const clauseTokens = tokens.slice(start, j);
        const clause: SpockContractClause = {
          kind: clauseKind,
          actionName: nameTok.text,
          exprText: Arr.join(
            Arr.map(clauseTokens, (ct) => ct.text),
            " "
          ),
          tokens: clauseTokens,
        };
        actionClauses.push(clause);
        allClauses.push(clause);
      }
      actions.set(nameTok.text, {
        name: nameTok.text,
        params,
        clauses: actionClauses,
      });
      if (tokens[j]?.kind === "op" && tokens[j]?.text === "{") {
        const closeBody = skipBalanced(tokens, j, "{", "}");
        if (closeBody < 0)
          return R.fail(`Unterminated body in action ${nameTok.text}`);
        i = closeBody;
      }
      continue;
    }
    if (t.text === "guarantees") {
      const start = i + 1;
      let j = start;
      let pDepth = 0;
      while (j < tokens.length) {
        const cur = tokens[j];
        if (cur?.kind === "op" && cur.text === "(") pDepth += 1;
        else if (cur?.kind === "op" && cur.text === ")" && pDepth > 0)
          pDepth -= 1;
        else if (
          pDepth === 0 &&
          cur?.kind === "op" &&
          (cur.text === ";" || cur.text === "}")
        )
          break;
        j += 1;
      }
      const clauseTokens = tokens.slice(start, j);
      allClauses.push({
        kind: "guarantees",
        actionName: null,
        exprText: Arr.join(
          Arr.map(clauseTokens, (ct) => ct.text),
          " "
        ),
        tokens: clauseTokens,
      });
      i = j;
    }
  }
  return R.succeed({ models, structFields, actions, allClauses });
};

type EvalValue = bigint | boolean | string;

interface EvalContext {
  readonly prev: Readonly<SeamRec>;
  readonly next: Readonly<SeamRec>;
  readonly params: ReadonlyMap<string, EvalValue>;
  readonly defaultState: "prev" | "next";
}

const toEvalValue = (raw: unknown): R.Result<EvalValue, string> => {
  if (typeof raw === "boolean" || typeof raw === "string")
    return R.succeed(raw);
  if (typeof raw === "number" && Number.isSafeInteger(raw))
    return R.succeed(BigInt(raw));
  return R.fail(`Unsupported trace value for Spock contract: ${String(raw)}`);
};

const evaluateSpockExpr = (
  tokens: ReadonlyArray<SpockToken>,
  ctx: EvalContext
): R.Result<EvalValue, string> => {
  if (tokens.length === 0) return R.fail("Empty Spock contract expression");
  let pos = 0;
  const peek = () => tokens[pos];
  const consume = () => {
    const cur = tokens[pos];
    pos += 1;
    return cur;
  };
  const matchOp = (op: string): boolean => {
    const tok = peek();
    if (tok?.kind === "op" && tok.text === op) {
      pos += 1;
      return true;
    }
    return false;
  };

  const parseImplies = (): R.Result<EvalValue, string> => {
    const left = parseOr();
    if (R.isFailure(left)) return R.fail(left.failure);
    if (matchOp("==>")) {
      const right = parseImplies();
      if (R.isFailure(right)) return R.fail(right.failure);
      if (
        typeof left.success !== "boolean" ||
        typeof right.success !== "boolean"
      )
        return R.fail("Operator '==>' requires boolean operands");
      return R.succeed(!left.success || right.success);
    }
    return R.succeed(left.success);
  };

  const parseOr = (): R.Result<EvalValue, string> => {
    const first = parseAnd();
    if (R.isFailure(first)) return R.fail(first.failure);
    let acc: EvalValue = first.success;
    while (matchOp("||")) {
      const rhs = parseAnd();
      if (R.isFailure(rhs)) return R.fail(rhs.failure);
      if (typeof acc !== "boolean" || typeof rhs.success !== "boolean")
        return R.fail("Operator '||' requires boolean operands");
      acc = acc || rhs.success;
    }
    return R.succeed(acc);
  };

  const parseAnd = (): R.Result<EvalValue, string> => {
    const first = parseEq();
    if (R.isFailure(first)) return R.fail(first.failure);
    let acc: EvalValue = first.success;
    while (matchOp("&&")) {
      const rhs = parseEq();
      if (R.isFailure(rhs)) return R.fail(rhs.failure);
      if (typeof acc !== "boolean" || typeof rhs.success !== "boolean")
        return R.fail("Operator '&&' requires boolean operands");
      acc = acc && rhs.success;
    }
    return R.succeed(acc);
  };

  const parseEq = (): R.Result<EvalValue, string> => {
    const left = parseRel();
    if (R.isFailure(left)) return R.fail(left.failure);
    if (matchOp("==")) {
      const right = parseRel();
      if (R.isFailure(right)) return R.fail(right.failure);
      return R.succeed(left.success === right.success);
    }
    if (matchOp("!=")) {
      const right = parseRel();
      if (R.isFailure(right)) return R.fail(right.failure);
      return R.succeed(left.success !== right.success);
    }
    return R.succeed(left.success);
  };

  const parseRel = (): R.Result<EvalValue, string> => {
    const left = parseAdd();
    if (R.isFailure(left)) return R.fail(left.failure);
    for (const op of ["<=", ">=", "<", ">"] as const) {
      if (matchOp(op)) {
        const right = parseAdd();
        if (R.isFailure(right)) return R.fail(right.failure);
        if (
          typeof left.success !== "bigint" ||
          typeof right.success !== "bigint"
        )
          return R.fail(`Operator '${op}' requires integer operands`);
        if (op === "<=") return R.succeed(left.success <= right.success);
        if (op === ">=") return R.succeed(left.success >= right.success);
        if (op === "<") return R.succeed(left.success < right.success);
        return R.succeed(left.success > right.success);
      }
    }
    return R.succeed(left.success);
  };

  const parseAdd = (): R.Result<EvalValue, string> => {
    const first = parseMul();
    if (R.isFailure(first)) return R.fail(first.failure);
    let acc: EvalValue = first.success;
    for (;;) {
      const nextTok = peek();
      if (
        nextTok?.kind !== "op" ||
        (nextTok.text !== "+" && nextTok.text !== "-")
      )
        break;
      consume();
      const rhs = parseMul();
      if (R.isFailure(rhs)) return R.fail(rhs.failure);
      if (typeof acc !== "bigint" || typeof rhs.success !== "bigint")
        return R.fail(`Operator '${nextTok.text}' requires integer operands`);
      acc = nextTok.text === "+" ? acc + rhs.success : acc - rhs.success;
    }
    return R.succeed(acc);
  };

  const parseMul = (): R.Result<EvalValue, string> => {
    const first = parseUnary();
    if (R.isFailure(first)) return R.fail(first.failure);
    let acc: EvalValue = first.success;
    while (matchOp("*")) {
      const rhs = parseUnary();
      if (R.isFailure(rhs)) return R.fail(rhs.failure);
      if (typeof acc !== "bigint" || typeof rhs.success !== "bigint")
        return R.fail("Operator '*' requires integer operands");
      acc = acc * rhs.success;
    }
    return R.succeed(acc);
  };

  const parseUnary = (): R.Result<EvalValue, string> => {
    if (matchOp("!")) {
      const inner = parseUnary();
      if (R.isFailure(inner)) return R.fail(inner.failure);
      if (typeof inner.success !== "boolean")
        return R.fail("Operator '!' requires boolean operand");
      return R.succeed(!inner.success);
    }
    if (matchOp("-")) {
      const inner = parseUnary();
      if (R.isFailure(inner)) return R.fail(inner.failure);
      if (typeof inner.success !== "bigint")
        return R.fail("Unary '-' requires integer operand");
      return R.succeed(-inner.success);
    }
    return parsePrimary();
  };

  const parsePrimary = (): R.Result<EvalValue, string> => {
    const tok = peek();
    if (tok === undefined) return R.fail("Unexpected end of Spock expression");
    if (matchOp("(")) {
      const inner = parseImplies();
      if (R.isFailure(inner)) return R.fail(inner.failure);
      if (!matchOp(")")) return R.fail("Missing ')' in Spock expression");
      return R.succeed(inner.success);
    }
    if (tok.kind === "number") {
      consume();
      return R.try({
        try: () => BigInt(tok.text),
        catch: () => `Invalid integer literal: ${tok.text}`,
      });
    }
    if (tok.kind === "string") {
      consume();
      return R.succeed(tok.text);
    }
    if (tok.kind === "ident") {
      consume();
      if (tok.text === "true") return R.succeed(true);
      if (tok.text === "false") return R.succeed(false);
      if (matchOp(".")) {
        const fieldTok = consume();
        if (fieldTok?.kind !== "ident")
          return R.fail(`Expected field name after '${tok.text}.'`);
        let source: Readonly<SeamRec> | undefined;
        if (tok.text === "self") source = ctx.prev;
        else if (tok.text === "result" || tok.text === "next")
          source = ctx.next;
        if (source === undefined)
          return R.fail(`Unknown state root '${tok.text}'`);
        if (!Rec.has(source, fieldTok.text))
          return R.fail(`Missing field '${fieldTok.text}' on '${tok.text}'`);
        return toEvalValue(source[fieldTok.text]);
      }
      const param = ctx.params.get(tok.text);
      if (param !== undefined) return R.succeed(param);
      const fallback = ctx.defaultState === "prev" ? ctx.prev : ctx.next;
      if (Rec.has(fallback, tok.text)) return toEvalValue(fallback[tok.text]);
      return R.fail(`Unbound identifier in Spock contract: ${tok.text}`);
    }
    return R.fail(`Unexpected token in Spock expression: ${tok.text}`);
  };

  const result = parseImplies();
  if (R.isFailure(result)) return R.fail(result.failure);
  if (pos !== tokens.length)
    return R.fail(
      `Trailing token in Spock expression: ${tokens[pos]?.text ?? ""}`
    );
  return R.succeed(result.success);
};

const isTrivialContract = (tokens: ReadonlyArray<SpockToken>): boolean => {
  let lo = 0;
  let hi = tokens.length;
  while (
    hi - lo >= 2 &&
    tokens[lo]?.kind === "op" &&
    tokens[lo]?.text === "(" &&
    tokens[hi - 1]?.kind === "op" &&
    tokens[hi - 1]?.text === ")"
  ) {
    lo += 1;
    hi -= 1;
  }
  return (
    hi - lo === 1 && tokens[lo]?.kind === "ident" && tokens[lo]?.text === "true"
  );
};

const extractCodeSymbols = (
  filePath: string,
  source: string
): R.Result<ReadonlySet<string>, string> => {
  const symbols = new Set<string>();
  const lower = Str.toLowerCase(filePath);
  if (
    Str.endsWith(".ts")(lower) ||
    Str.endsWith(".tsx")(lower) ||
    Str.endsWith(".mts")(lower) ||
    Str.endsWith(".js")(lower) ||
    Str.endsWith(".mjs")(lower)
  ) {
    const parsed = R.try({
      try: () => parse(source, TS_PARSE_OPTS),
      catch: (e) => (e instanceof Error ? e.message : String(e)),
    });
    if (R.isFailure(parsed)) return R.fail(parsed.failure);
    const collectDecl = (decl: unknown): void => {
      if (!isRec(decl)) return;
      const t = decl["type"];
      if (
        (t === "FunctionDeclaration" ||
          t === "ClassDeclaration" ||
          t === "TSTypeAliasDeclaration" ||
          t === "TSInterfaceDeclaration" ||
          t === "TSEnumDeclaration") &&
        isRec(decl["id"]) &&
        typeof decl["id"]["name"] === "string"
      ) {
        symbols.add(decl["id"]["name"]);
        return;
      }
      if (t === "VariableDeclaration" && Arr.isArray(decl["declarations"])) {
        for (const d of decl["declarations"]) {
          if (
            isRec(d) &&
            isRec(d["id"]) &&
            d["id"]["type"] === "Identifier" &&
            typeof d["id"]["name"] === "string"
          ) {
            symbols.add(d["id"]["name"]);
          }
        }
      }
    };
    const programBody: ReadonlyArray<unknown> = parsed.success.program.body;
    for (const stmt of programBody) {
      if (!isRec(stmt)) continue;
      if (stmt["type"] === "ExportNamedDeclaration") {
        collectDecl(stmt["declaration"]);
        if (Arr.isArray(stmt["specifiers"])) {
          for (const spec of stmt["specifiers"]) {
            if (
              isRec(spec) &&
              isRec(spec["exported"]) &&
              typeof spec["exported"]["name"] === "string"
            ) {
              symbols.add(spec["exported"]["name"]);
            }
          }
        }
      } else {
        collectDecl(stmt);
      }
    }
    return R.succeed(symbols);
  }
  const tokRes = tokenizeSpock(source);
  if (R.isFailure(tokRes)) return R.fail(tokRes.failure);
  const declKeywords = new Set([
    "fn",
    "struct",
    "enum",
    "const",
    "static",
    "trait",
    "type",
    "mod",
    "def",
    "theorem",
    "lemma",
    "structure",
    "inductive",
    "abbrev",
    "class",
  ]);
  const tokens = tokRes.success;
  for (let i = 0; i + 1 < tokens.length; i += 1) {
    const cur = tokens[i];
    const next = tokens[i + 1];
    if (
      cur?.kind === "ident" &&
      declKeywords.has(cur.text) &&
      next?.kind === "ident"
    ) {
      symbols.add(next.text);
    }
  }
  return R.succeed(symbols);
};

const calleeChain = (node: unknown): ReadonlyArray<string> | undefined => {
  if (!isRec(node)) return undefined;
  if (node["type"] === "Identifier" && typeof node["name"] === "string")
    return [node["name"]];
  if (
    node["type"] === "MemberExpression" &&
    node["computed"] !== true &&
    isRec(node["property"]) &&
    node["property"]["type"] === "Identifier" &&
    typeof node["property"]["name"] === "string"
  ) {
    const base = calleeChain(node["object"]);
    return base === undefined ? undefined : [...base, node["property"]["name"]];
  }
  if (node["type"] === "CallExpression") return calleeChain(node["callee"]);
  return undefined;
};

const staticStringArg = (arg: unknown): string | undefined => {
  if (!isRec(arg)) return undefined;
  if (arg["type"] === "StringLiteral" && typeof arg["value"] === "string")
    return arg["value"];
  if (
    arg["type"] === "TemplateLiteral" &&
    Arr.isArray(arg["expressions"]) &&
    arg["expressions"].length === 0 &&
    Arr.isArray(arg["quasis"]) &&
    arg["quasis"].length === 1
  ) {
    const q = arg["quasis"][0];
    if (
      isRec(q) &&
      isRec(q["value"]) &&
      typeof q["value"]["cooked"] === "string"
    )
      return q["value"]["cooked"];
  }
  return undefined;
};

const SKIP_MODIFIERS = new Set(["skip", "skipIf", "todo", "only"]);
const SKIP_CALLS = new Set(["xit", "xtest", "xdescribe", "fit", "ftest"]);
const TEST_ROOTS = new Set(["it", "test", "xit", "xtest", "fit", "ftest"]);
const DESCRIBE_ROOTS = new Set(["describe", "suite", "xdescribe"]);

interface TwinTestInspection {
  readonly matches: number;
  readonly skippedMatches: number;
}

const inspectTwinTestAst = (
  source: string,
  expectedTitle: string
): R.Result<TwinTestInspection, string> => {
  const parsed = R.try({
    try: () => parse(source, TS_PARSE_OPTS),
    catch: (e) => (e instanceof Error ? e.message : String(e)),
  });
  if (R.isFailure(parsed)) return R.fail(parsed.failure);
  let matches = 0;
  let skippedMatches = 0;
  const walk = (node: unknown, insideSkipped: boolean): void => {
    if (Arr.isArray(node)) {
      for (const item of node) walk(item, insideSkipped);
      return;
    }
    if (!isRec(node)) return;
    let nextSkipped = insideSkipped;
    if (node["type"] === "CallExpression") {
      const chain = calleeChain(node["callee"]);
      const args = Arr.isArray(node["arguments"]) ? node["arguments"] : [];
      if (chain !== undefined && chain.length > 0) {
        const root = chain[0] ?? "";
        const hasSkip =
          SKIP_CALLS.has(root) ||
          Arr.some(chain, (part) => SKIP_MODIFIERS.has(part));
        if (DESCRIBE_ROOTS.has(root) && hasSkip) nextSkipped = true;
        if (TEST_ROOTS.has(root)) {
          const title = staticStringArg(args[0]);
          if (title === expectedTitle) {
            matches += 1;
            if (insideSkipped || hasSkip) skippedMatches += 1;
          }
        }
      }
    }
    for (const key of Rec.keys(node)) {
      if (key === "loc" || key === "start" || key === "end") continue;
      walk(node[key], nextSkipped);
    }
  };
  walk(parsed.success.program, false);
  return R.succeed({ matches, skippedMatches });
};

const stripActionQualifier = (action: string): string => {
  const parts = Str.split("::")(action);
  return parts[parts.length - 1] ?? action;
};

export const evaluateSpecCodeTwinSeam = (input: {
  readonly decl: SpecCodeTwinSeamDecl;
  readonly sourceMap: ReadonlyMap<string, string | null>;
  readonly observedCommits: ReadonlyMap<string, string>;
  readonly twinReceipts: ReadonlyArray<TwinReceiptObservation>;
  readonly spockTraces: ReadonlyArray<SpockTraceObservation>;
}): ReadonlyArray<ArchSeamFinding> => {
  const { decl, sourceMap } = input;
  const findings: Array<ArchSeamFinding> = [];
  const push = (
    code: ArchSeamFinding["code"],
    message: string,
    target?: string
  ) =>
    findings.push({
      code,
      seamKind: "spec-code-twin",
      seamName: decl.name,
      ...(target === undefined ? {} : { target }),
      message,
    });

  const specSrc = sourceMap.get(decl.spec);
  const codeSrc = sourceMap.get(decl.code);
  const twinSrc = sourceMap.get(decl.twin_test_path);
  const traceSrc = sourceMap.get(decl.trace);

  if (specSrc === undefined || specSrc === null)
    push("missing-source", `Missing Spock spec file: ${decl.spec}`, decl.spec);
  if (codeSrc === undefined || codeSrc === null)
    push("missing-source", `Missing code file: ${decl.code}`, decl.code);
  if (twinSrc === undefined || twinSrc === null)
    push(
      "missing-source",
      `Missing twin test file: ${decl.twin_test_path}`,
      decl.twin_test_path
    );
  if (traceSrc === undefined || traceSrc === null)
    push("missing-source", `Missing trace file: ${decl.trace}`, decl.trace);

  if (codeSrc !== undefined && codeSrc !== null) {
    if (decl.synced_sha256 !== undefined) {
      const actualSha = sha256Digest(codeSrc);
      if (actualSha !== decl.synced_sha256) {
        push(
          "sync-digest-mismatch",
          `Code SHA-256 ${actualSha} disagrees with synced_sha256 ${decl.synced_sha256}`,
          decl.code
        );
      }
    }
    if (decl.synced_commit !== undefined) {
      const observedCommit = input.observedCommits.get(decl.code);
      if (
        observedCommit === undefined ||
        observedCommit !== decl.synced_commit
      ) {
        push(
          "sync-commit-mismatch",
          `Code commit ${observedCommit ?? "<missing>"} disagrees with synced_commit ${decl.synced_commit}`,
          decl.code
        );
      }
    }
    const codeSymbols = extractCodeSymbols(decl.code, codeSrc);
    if (R.isFailure(codeSymbols)) {
      push(
        "missing-code-symbol",
        `Unable to parse code file ${decl.code}: ${codeSymbols.failure}`,
        decl.code
      );
    } else {
      for (const sym of decl.symbols) {
        if (!codeSymbols.success.has(sym)) {
          push(
            "missing-code-symbol",
            `Declared symbol '${sym}' not found in ${decl.code}`,
            decl.code
          );
        }
      }
    }
  }

  if (twinSrc !== undefined && twinSrc !== null) {
    const twin = inspectTwinTestAst(twinSrc, decl.twin_test_name);
    if (R.isFailure(twin)) {
      push(
        "missing-twin-test",
        `Unable to parse twin test file ${decl.twin_test_path}: ${twin.failure}`,
        decl.twin_test_path
      );
    } else {
      if (twin.success.matches === 0) {
        push(
          "missing-twin-test",
          `Exact twinTestRef '${decl.twin_test_name}' not found in ${decl.twin_test_path}`,
          decl.twin_test_path
        );
      } else if (twin.success.matches > 1) {
        push(
          "ambiguous-twin-test",
          `Duplicate twinTestRef '${decl.twin_test_name}' (${String(twin.success.matches)} matches) in ${decl.twin_test_path}`,
          decl.twin_test_path
        );
      } else if (twin.success.skippedMatches > 0) {
        push(
          "skipped-twin-test",
          `twinTestRef '${decl.twin_test_name}' is skipped, todo, or .only in ${decl.twin_test_path}`,
          decl.twin_test_path
        );
      }
    }
  }

  for (const receipt of input.twinReceipts) {
    if (
      receipt.path === decl.twin_test_path &&
      receipt.test === decl.twin_test_name
    ) {
      if (receipt.status !== "passed" || receipt.matches !== 1) {
        push(
          "twin-receipt-failed",
          `Twin test receipt for '${decl.twin_test_name}' reported status=${receipt.status}, matches=${String(receipt.matches)}`,
          decl.twin_test_path
        );
      }
    }
  }

  for (const spockObs of input.spockTraces) {
    if (spockObs.seamName === decl.name && !spockObs.ok) {
      push(
        "spock-trace-refused",
        spockObs.message ?? `Spock trace check failed for seam ${decl.name}`,
        decl.trace
      );
    }
  }

  if (specSrc === undefined || specSrc === null) return findings;
  const parsedSpec = parseSpockSpec(specSrc);
  if (R.isFailure(parsedSpec)) {
    push("invalid-spock-spec", parsedSpec.failure, decl.spec);
    return findings;
  }
  const spec = parsedSpec.success;
  if (!spec.models.has(decl.model)) {
    push(
      "missing-spock-model",
      `Spock model '${decl.model}' not found in ${decl.spec}`,
      decl.spec
    );
  }
  const presentClauseKinds = new Set<SpockContractClauseKind>(
    Arr.map(spec.allClauses, (c) => c.kind)
  );
  if (decl.require_contracts !== undefined) {
    for (const reqKind of decl.require_contracts) {
      if (!presentClauseKinds.has(reqKind)) {
        push(
          "missing-spock-contract",
          `Spock spec ${decl.spec} is missing required '${reqKind}' contract clause`,
          decl.spec
        );
      }
    }
  } else if (spec.allClauses.length === 0) {
    push(
      "missing-spock-contract",
      `Spock spec ${decl.spec} declares no requires/ensures/guarantees contract clauses`,
      decl.spec
    );
  }

  for (const clause of spec.allClauses) {
    if (isTrivialContract(clause.tokens)) {
      push(
        "trivial-spock-contract",
        `Spock ${clause.kind} clause is trivially 'true'`,
        decl.spec
      );
    }
  }

  if (traceSrc === undefined || traceSrc === null) return findings;
  const lines = Arr.filter(
    Str.split(traceSrc, /\r?\n/u),
    (ln) => Str.trim(ln) !== ""
  );
  if (lines.length === 0) {
    push("invalid-trace", `Trace file ${decl.trace} is empty`, decl.trace);
    return findings;
  }
  if (lines.length > MAX_ARCH_SEAM_TRACE_STEPS) {
    push(
      "invalid-trace",
      `Trace file ${decl.trace} exceeds maximum steps (${String(MAX_ARCH_SEAM_TRACE_STEPS)})`,
      decl.trace
    );
    return findings;
  }

  const globalGuarantees = Arr.filter(
    spec.allClauses,
    (c) => c.kind === "guarantees" && c.actionName === null
  );
  let prevState: SeamRec | undefined;

  for (let idx = 0; idx < lines.length; idx += 1) {
    const rawLine = lines[idx] ?? "";
    const parsedRow = parseStrictJson(rawLine);
    if (R.isFailure(parsedRow) || !isRec(parsedRow.success)) {
      push(
        "invalid-trace",
        `Trace step ${String(idx)} in ${decl.trace} is not a valid JSON object`,
        decl.trace
      );
      return findings;
    }
    const row = parsedRow.success;
    const rawAction = row["action"];
    const rawState = row["state"];
    const rawArgs = row["args"];
    if (typeof rawAction !== "string" || !isRec(rawState)) {
      push(
        "invalid-trace",
        `Trace step ${String(idx)} requires string 'action' and object 'state'`,
        decl.trace
      );
      return findings;
    }
    for (const field of spec.structFields) {
      if (!Object.hasOwn(rawState, field)) {
        push(
          "trace-missing-state-field",
          `Trace step ${String(idx)} missing Spock struct field '${field}'`,
          decl.trace
        );
      }
    }
    const actionKey = stripActionQualifier(rawAction);
    const actionDecl = spec.actions.get(actionKey);
    if (actionDecl === undefined) {
      push(
        "trace-unknown-action",
        `Trace step ${String(idx)} references unknown Spock action '${rawAction}'`,
        decl.trace
      );
    } else {
      const paramMap = new Map<string, EvalValue>();
      if (Arr.isArray(rawArgs)) {
        for (let p = 0; p < actionDecl.params.length; p += 1) {
          const pName = actionDecl.params[p];
          if (pName === undefined || p >= rawArgs.length) continue;
          const valRes = toEvalValue(rawArgs[p]);
          if (R.isSuccess(valRes)) paramMap.set(pName, valRes.success);
        }
      }
      const effectivePrev = prevState ?? rawState;
      for (const clause of actionDecl.clauses) {
        if (clause.kind === "requires" && prevState === undefined) continue;
        const evalRes = evaluateSpockExpr(clause.tokens, {
          prev: effectivePrev,
          next: rawState,
          params: paramMap,
          defaultState: clause.kind === "requires" ? "prev" : "next",
        });
        if (R.isFailure(evalRes)) {
          push(
            "unparseable-spock-contract",
            `Step ${String(idx)} (${rawAction}) ${clause.kind} error: ${evalRes.failure}`,
            decl.spec
          );
        } else if (evalRes.success !== true) {
          push(
            "trace-contract-violation",
            `Step ${String(idx)} (${rawAction}) violated ${clause.kind}: ${clause.exprText}`,
            decl.trace
          );
        }
      }
    }
    for (const gClause of globalGuarantees) {
      const evalRes = evaluateSpockExpr(gClause.tokens, {
        prev: prevState ?? rawState,
        next: rawState,
        params: new Map(),
        defaultState: "next",
      });
      if (R.isFailure(evalRes)) {
        push(
          "unparseable-spock-contract",
          `Step ${String(idx)} guarantees error: ${evalRes.failure}`,
          decl.spec
        );
      } else if (evalRes.success !== true) {
        push(
          "trace-contract-violation",
          `Step ${String(idx)} violated guarantees: ${gClause.exprText}`,
          decl.trace
        );
      }
    }
    prevState = rawState;
  }

  return findings;
};
