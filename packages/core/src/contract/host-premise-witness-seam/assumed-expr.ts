import * as Arr from "effect/Array";

import { isNonBlankWellFormed } from "../seam-value.ts";
import {
  ASSUMED_CHAINED_RANGE_RE,
  ASSUMED_CMP_RE,
  ASSUMED_IN_RE,
  BARE_SCALAR_STR_RE,
  constantOps,
  type ExactRational,
  sortStrings,
  splitCommaRespectingQuotes,
  stripBalancedOuterParens,
} from "./constants.ts";
import type { HostPremiseShape, ParamVal } from "./constraints.ts";

const { parseQuotedStringScalar } = constantOps;

const makeAssumedExprChecker = (
  parseExactRational: (raw: string) => ExactRational | null,
  compareRationals: (a: ExactRational, b: ExactRational) => number,
  hostValuesEqual: (a: ParamVal, b: ParamVal) => boolean,
  valueCanonicalKey: (v: ParamVal) => string
) => {
  const parseScalarToken = (raw: string): ParamVal | null => {
    const token = stripBalancedOuterParens(raw);
    if (token.length === 0) return null;
    if (token[0] === '"' || token[0] === "'") {
      const decoded = parseQuotedStringScalar(token, token[0]);
      if (decoded === null) return null;
      return { kind: "string", value: decoded };
    }
    if (token === "true") return { kind: "boolean", value: true };
    if (token === "false") return { kind: "boolean", value: false };
    if (parseExactRational(token) !== null)
      return { kind: "number", value: token };
    if (BARE_SCALAR_STR_RE.test(token) && isNonBlankWellFormed(token))
      return { kind: "string", value: token };
    return null;
  };

  return (hp: HostPremiseShape): string | null => {
    const expr = stripBalancedOuterParens(hp.assumedExpression);
    const { constraint, parameter } = hp;

    const chained = ASSUMED_CHAINED_RANGE_RE.exec(expr);
    if (chained !== null) {
      const loRaw = chained[1] ?? "";
      const op1 = chained[2] ?? "";
      const param = chained[3] ?? "";
      const op2 = chained[4] ?? "";
      const hiRaw = chained[5] ?? "";
      if (param !== parameter)
        return `assumedExpression references parameter '${param}', expected '${parameter}'`;
      if (constraint.kind !== "range")
        return `assumedExpression is a chained range, expected constraint kind '${constraint.kind}'`;
      const loR = parseExactRational(loRaw);
      const hiR = parseExactRational(hiRaw);
      const minR = parseExactRational(constraint.min);
      const maxR = parseExactRational(constraint.max);
      if (loR === null || hiR === null || minR === null || maxR === null)
        return `assumedExpression range bounds '${loRaw}', '${hiRaw}' are not exact rationals`;
      const minInc = op1 === "<=";
      const maxInc = op2 === "<=";
      if (
        compareRationals(loR, minR) !== 0 ||
        compareRationals(hiR, maxR) !== 0 ||
        minInc !== constraint.minInclusive ||
        maxInc !== constraint.maxInclusive
      ) {
        return `assumedExpression '${hp.assumedExpression}' contradicts structured range constraint`;
      }
      return null;
    }

    const inMatch = ASSUMED_IN_RE.exec(expr);
    if (inMatch !== null) {
      const param = inMatch[1] ?? "";
      const open = inMatch[2] ?? "";
      const body = inMatch[3] ?? "";
      const close = inMatch[4] ?? "";
      if (param !== parameter)
        return `assumedExpression references parameter '${param}', expected '${parameter}'`;
      const items = splitCommaRespectingQuotes(body);
      if (items === null)
        return `assumedExpression '${hp.assumedExpression}' has malformed membership list`;
      if (constraint.kind === "range") {
        if (open === "{" || close === "}")
          return `assumedExpression uses set braces for range constraint`;
        if (items.length !== 2)
          return `assumedExpression range interval must have exactly 2 bounds`;
        const loRaw = items[0] ?? "";
        const hiRaw = items[1] ?? "";
        const loR = parseExactRational(loRaw);
        const hiR = parseExactRational(hiRaw);
        const minR = parseExactRational(constraint.min);
        const maxR = parseExactRational(constraint.max);
        if (loR === null || hiR === null || minR === null || maxR === null)
          return `assumedExpression range bounds '${loRaw}', '${hiRaw}' are not exact rationals`;
        const minInc = open === "[";
        const maxInc = close === "]";
        if (
          compareRationals(loR, minR) !== 0 ||
          compareRationals(hiR, maxR) !== 0 ||
          minInc !== constraint.minInclusive ||
          maxInc !== constraint.maxInclusive
        ) {
          return `assumedExpression '${hp.assumedExpression}' contradicts structured range constraint`;
        }
        return null;
      }
      if (constraint.kind === "one-of") {
        const validBrackets =
          (open === "{" && close === "}") || (open === "[" && close === "]");
        if (!validBrackets)
          return `assumedExpression one-of set must use {...} or [...] delimiters`;
        const parsedItems: Array<ParamVal> = [];
        for (const item of items) {
          const val = parseScalarToken(item);
          if (val === null)
            return `assumedExpression contains unparseable one-of value '${item}'`;
          parsedItems.push(val);
        }
        const exprKeys = sortStrings(Arr.map(parsedItems, valueCanonicalKey));
        const uniqueExprKeys = Arr.dedupe(exprKeys);
        if (uniqueExprKeys.length !== parsedItems.length)
          return `assumedExpression one-of set contains duplicate values`;
        const expectedKeys = sortStrings(
          Arr.map(constraint.values, valueCanonicalKey)
        );
        if (
          uniqueExprKeys.length !== expectedKeys.length ||
          !Arr.every(uniqueExprKeys, (k, idx) => k === expectedKeys[idx])
        ) {
          return `assumedExpression '${hp.assumedExpression}' contradicts structured one-of constraint`;
        }
        return null;
      }
      return `assumedExpression uses membership syntax for constraint kind '${constraint.kind}'`;
    }

    const cmp = ASSUMED_CMP_RE.exec(expr);
    if (cmp !== null) {
      const param = cmp[1] ?? "";
      const op = cmp[2] ?? "";
      const rhsRaw = cmp[3] ?? "";
      if (param !== parameter)
        return `assumedExpression references parameter '${param}', expected '${parameter}'`;
      if (constraint.kind === "eq") {
        if (op !== "==")
          return `assumedExpression uses operator '${op}', expected '==' for eq constraint`;
        const rhsVal = parseScalarToken(rhsRaw);
        if (rhsVal === null)
          return `assumedExpression contains unparseable value '${rhsRaw}'`;
        if (!hostValuesEqual(rhsVal, constraint.expected))
          return `assumedExpression '${hp.assumedExpression}' contradicts structured eq constraint`;
        return null;
      }
      if (
        constraint.kind !== "gte" &&
        constraint.kind !== "gt" &&
        constraint.kind !== "lte" &&
        constraint.kind !== "lt"
      )
        return `assumedExpression uses comparison operator '${op}' for constraint kind '${constraint.kind}'`;
      let expectedOp = "<";
      if (constraint.kind === "gte") expectedOp = ">=";
      else if (constraint.kind === "gt") expectedOp = ">";
      else if (constraint.kind === "lte") expectedOp = "<=";
      if (op !== expectedOp)
        return `assumedExpression uses operator '${op}', expected '${expectedOp}' for ${constraint.kind} constraint`;
      const rhsR = parseExactRational(stripBalancedOuterParens(rhsRaw));
      const boundR = parseExactRational(constraint.bound);
      if (rhsR === null || boundR === null)
        return `assumedExpression bound '${rhsRaw}' is not an exact rational`;
      if (compareRationals(rhsR, boundR) !== 0)
        return `assumedExpression '${hp.assumedExpression}' contradicts structured ${constraint.kind} bound '${constraint.bound}'`;
      return null;
    }

    return `assumedExpression '${hp.assumedExpression}' is not a recognized constraint expression`;
  };
};

export const assumedExprOps = { makeAssumedExprChecker };
