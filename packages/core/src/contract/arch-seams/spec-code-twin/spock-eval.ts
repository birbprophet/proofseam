import * as Rec from "effect/Record";
import * as R from "effect/Result";

import type { SeamRec } from "../../seam-value.ts";
import type { SpockToken } from "./spock-parse.ts";

export type EvalValue = bigint | boolean | string;

interface EvalContext {
  readonly prev: Readonly<SeamRec>;
  readonly next: Readonly<SeamRec>;
  readonly params: ReadonlyMap<string, EvalValue>;
  readonly defaultState: "prev" | "next";
}

export const toEvalValue = (raw: unknown): R.Result<EvalValue, string> => {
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

export const spockEvalOps = {
  evaluateSpockExpr,
} as const;
