import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { isNonBlankWellFormed } from "../seam-value.ts";
import {
  type ExtractionError,
  isDecimalLike,
  lexOps,
  validateDecodedString,
  validateExactFloatDecimal,
} from "./lex-common.ts";
import {
  ConfigParityIdent,
  FORBIDDEN_KEYS,
  MAX_CONFIG_PARITY_ENUM_VARIANTS,
  MAX_CONFIG_PARITY_SYMBOL_LENGTH,
  MAX_CONFIG_PARITY_TABLE_ENTRIES,
  type ParityEnumVariant,
  type ParityScalarValue,
  type ParityTableEntry,
  type ParityValue,
  schOps,
} from "./schema.ts";
import { type AstNode, isRecordNode, tsSafetyOps } from "./ts-safety.ts";
import {
  canonOps,
  formatBigInt,
  parseExactDecimalValue,
} from "./value-canon.ts";

const { extFail } = lexOps;
const { sEnds, sSlice } = schOps;
const { unwrapTsExpr } = tsSafetyOps;
const {
  canonicalParityValue,
  parseExactIntBigInt,
  parseExactIntValue,
} = canonOps;

export type IsUnsafeTsIntFn = (
  signedNum: number,
  parsedInt: { readonly success: bigint }
) => boolean;

export interface TsValueHooks {
  readonly isUnsafeTsInt: IsUnsafeTsIntFn;
  readonly isComputedProp: (prop: AstNode) => boolean;
}

const parseTsNumericNode = (
  node: AstNode,
  signPrefix: string,
  isUnsafeTsInt: IsUnsafeTsIntFn
): Result.Result<ParityScalarValue, ExtractionError> => {
  const nodeType = node["type"];
  if (nodeType === "BigIntLiteral") {
    const extra = isRecordNode(node["extra"]) ? node["extra"] : undefined;
    let rawBig: string | undefined;
    if (typeof node["value"] === "bigint") {
      rawBig = node["value"].toString(10);
    } else if (typeof node["value"] === "string") {
      rawBig = node["value"];
    } else if (extra !== undefined && typeof extra["rawValue"] === "string") {
      rawBig = extra["rawValue"];
    } else if (extra !== undefined && typeof extra["raw"] === "string") {
      rawBig = Str.replace(/n$/u, "")(extra["raw"]);
    }
    if (rawBig === undefined)
      return extFail("unparseable-expression", "Invalid TS bigint literal");
    const parsed = parseExactIntValue(`${signPrefix}${rawBig}`);
    if (Result.isFailure(parsed))
      return extFail("unparseable-expression", parsed.failure);
    return Result.succeed(parsed.success);
  }
  if (nodeType === "NumericLiteral") {
    const extra = isRecordNode(node["extra"]) ? node["extra"] : undefined;
    let raw: string | undefined;
    if (extra !== undefined && typeof extra["raw"] === "string") {
      raw = extra["raw"];
    } else if (typeof node["value"] === "number") {
      raw = String(node["value"]);
    }
    if (raw === undefined)
      return extFail("unparseable-expression", "Invalid TS numeric literal");
    const combined = `${signPrefix}${raw}`;
    const num = node["value"];
    let signedNum = Number.NaN;
    if (typeof num === "number") {
      signedNum = signPrefix === "-" ? -num : num;
    }
    if (isDecimalLike(raw)) {
      const parsed = parseExactDecimalValue(combined);
      if (Result.isFailure(parsed))
        return extFail("unparseable-expression", parsed.failure);
      const checked = validateExactFloatDecimal(parsed.success.value);
      if (Result.isFailure(checked))
        return extFail("unparseable-expression", checked.failure);
      if (!Number.isFinite(signedNum))
        return extFail(
          "unparseable-expression",
          `TS numeric literal ${raw} is not a finite IEEE-754 number`
        );
      if (sEnds(parsed.success.value, ".0")) {
        const exactBig = BigInt(
          sSlice(parsed.success.value, 0, parsed.success.value.length - 2)
        );
        if (!Number.isSafeInteger(signedNum) || BigInt(signedNum) !== exactBig)
          return extFail(
            "unparseable-expression",
            `TS numeric literal ${raw} loses precision without BigInt 'n' suffix`
          );
      } else {
        const rt = parseExactDecimalValue(String(signedNum));
        if (Result.isFailure(rt) || rt.success.value !== parsed.success.value)
          return extFail(
            "unparseable-expression",
            `TS numeric literal ${raw} does not round-trip exactly in IEEE-754`
          );
      }
      return Result.succeed(parsed.success);
    }
    const parsedInt = parseExactIntBigInt(combined, false);
    if (Result.isFailure(parsedInt))
      return extFail("unparseable-expression", parsedInt.failure);
    if (isUnsafeTsInt(signedNum, parsedInt))
      return extFail(
        "unparseable-expression",
        `TS numeric literal ${raw} loses precision without BigInt 'n' suffix`
      );
    return Result.succeed({
      kind: "int",
      value: formatBigInt(parsedInt.success),
    });
  }
  return extFail("unparseable-expression", "Expected TS numeric literal");
};

const parseTsScalar = (
  rawNode: unknown,
  allowObjectFreeze: boolean,
  isUnsafeTsInt: IsUnsafeTsIntFn
): Result.Result<ParityScalarValue, ExtractionError> => {
  const unwrapped = unwrapTsExpr(rawNode, allowObjectFreeze);
  if (Result.isFailure(unwrapped)) return Result.fail(unwrapped.failure);
  const node = unwrapped.success;
  if (!isRecordNode(node))
    return extFail("unparseable-expression", "Invalid TS AST node");
  const t = node["type"];
  if (t === "BooleanLiteral" && typeof node["value"] === "boolean")
    return Result.succeed({ kind: "bool", value: node["value"] });
  if (t === "StringLiteral" && typeof node["value"] === "string") {
    const checked = validateDecodedString(node["value"]);
    if (Result.isFailure(checked))
      return extFail("unparseable-expression", checked.failure);
    return Result.succeed({ kind: "string", value: checked.success });
  }
  if (t === "TemplateLiteral") {
    const exprs = node["expressions"];
    const quasis = node["quasis"];
    if (
      Arr.isArray(exprs) &&
      exprs.length === 0 &&
      Arr.isArray(quasis) &&
      quasis.length === 1 &&
      isRecordNode(quasis[0]) &&
      isRecordNode(quasis[0]["value"]) &&
      typeof quasis[0]["value"]["cooked"] === "string"
    ) {
      const checked = validateDecodedString(quasis[0]["value"]["cooked"]);
      if (Result.isFailure(checked))
        return extFail("unparseable-expression", checked.failure);
      return Result.succeed({ kind: "string", value: checked.success });
    }
    return extFail(
      "unparseable-expression",
      "Interpolated template literal is not a constant"
    );
  }
  if (t === "NumericLiteral" || t === "BigIntLiteral")
    return parseTsNumericNode(node, "", isUnsafeTsInt);
  if (
    t === "UnaryExpression" &&
    (node["operator"] === "-" || node["operator"] === "+") &&
    node["prefix"] === true
  ) {
    const argRes = unwrapTsExpr(node["argument"], allowObjectFreeze);
    if (Result.isFailure(argRes)) return Result.fail(argRes.failure);
    const arg = argRes.success;
    if (
      isRecordNode(arg) &&
      (arg["type"] === "NumericLiteral" || arg["type"] === "BigIntLiteral")
    ) {
      if (arg["type"] === "BigIntLiteral" && node["operator"] === "+")
        return extFail(
          "unparseable-expression",
          "Unary '+' is invalid on TypeScript BigInt literals"
        );
      return parseTsNumericNode(
        arg,
        node["operator"] === "-" ? "-" : "+",
        isUnsafeTsInt
      );
    }
    return extFail(
      "unparseable-expression",
      "Unary operator on non-literal TS expression"
    );
  }
  const typeText = typeof t === "string" ? t : typeof t;
  return extFail(
    "unparseable-expression",
    `Unsupported TS constant expression type: ${typeText}`
  );
};

const parseTsValue = (
  rawNode: unknown,
  ordered: boolean,
  allowObjectFreeze: boolean,
  hooks: TsValueHooks
): Result.Result<ParityValue, ExtractionError> => {
  const unwrapped = unwrapTsExpr(rawNode, allowObjectFreeze);
  if (Result.isFailure(unwrapped)) return Result.fail(unwrapped.failure);
  const node = unwrapped.success;
  if (!isRecordNode(node))
    return extFail("unparseable-expression", "Invalid TS AST node");
  if (node["type"] === "ObjectExpression") {
    const props = node["properties"];
    if (!Arr.isArray(props))
      return extFail("unparseable-expression", "Invalid TS object literal");
    const entries: Array<ParityTableEntry> = [];
    const seen = new Set<string>();
    for (const prop of props) {
      if (!isRecordNode(prop) || prop["type"] !== "ObjectProperty")
        return extFail(
          "unparseable-expression",
          "TS table object must only contain plain properties"
        );
      if (hooks.isComputedProp(prop))
        return extFail(
          "unparseable-expression",
          "TS table object cannot contain computed keys"
        );
      const keyNode = prop["key"];
      let key: string | undefined;
      if (isRecordNode(keyNode)) {
        if (
          keyNode["type"] === "Identifier" &&
          typeof keyNode["name"] === "string"
        )
          key = keyNode["name"];
        else if (
          keyNode["type"] === "StringLiteral" &&
          typeof keyNode["value"] === "string"
        )
          key = keyNode["value"];
      }
      if (
        key === undefined ||
        !isNonBlankWellFormed(key) ||
        Str.trim(key) !== key ||
        key.length > MAX_CONFIG_PARITY_SYMBOL_LENGTH ||
        FORBIDDEN_KEYS.has(key)
      )
        return extFail(
          "unparseable-expression",
          `Invalid TS table key: ${String(key)}`
        );
      if (seen.has(key))
        return extFail(
          "ambiguous-definition",
          `Duplicate TS table key: ${key}`
        );
      seen.add(key);
      const valRes = parseTsScalar(
        prop["value"],
        allowObjectFreeze,
        hooks.isUnsafeTsInt
      );
      if (Result.isFailure(valRes)) return valRes;
      entries.push({ key, value: valRes.success });
    }
    if (entries.length > MAX_CONFIG_PARITY_TABLE_ENTRIES)
      return extFail("unparseable-expression", "TS table exceeds entry limit");
    return Result.succeed(
      canonicalParityValue({ kind: "table", entries }, ordered)
    );
  }
  return parseTsScalar(node, allowObjectFreeze, hooks.isUnsafeTsInt);
};

export const TS_MIN_SAFE_BIGINT = -9007199254740991n;
export const TS_MAX_SAFE_BIGINT = 9007199254740991n;

const parseTsEnumNode = (
  enumNode: AstNode,
  selector: string,
  allowObjectFreeze: boolean,
  isUnsafeTsInt: IsUnsafeTsIntFn
): Result.Result<ParityValue, ExtractionError> => {
  const members = isRecordNode(enumNode["body"])
    ? enumNode["body"]["members"]
    : enumNode["members"];
  if (!Arr.isArray(members) || members.length === 0)
    return extFail(
      "unparseable-expression",
      `TS enum ${selector} has no members`
    );
  const variants: Array<ParityEnumVariant> = [];
  const seen = new Set<string>();
  let nextVal: bigint | null = 0n;
  for (const member of members) {
    if (!isRecordNode(member))
      return extFail(
        "unparseable-expression",
        `Malformed TS enum member in ${selector}`
      );
    const idNode = member["id"];
    let name: string | undefined;
    if (isRecordNode(idNode)) {
      if (idNode["type"] === "Identifier" && typeof idNode["name"] === "string")
        name = idNode["name"];
      else if (
        idNode["type"] === "StringLiteral" &&
        typeof idNode["value"] === "string"
      )
        name = idNode["value"];
    }
    if (name === undefined || !S.is(ConfigParityIdent)(name))
      return extFail(
        "unparseable-expression",
        `Invalid TS enum member name in ${selector}`
      );
    if (seen.has(name))
      return extFail(
        "ambiguous-definition",
        `Duplicate TS enum member: ${name}`
      );
    seen.add(name);
    const init = member["initializer"];
    if (init !== null && init !== undefined) {
      const valRes = parseTsScalar(init, allowObjectFreeze, isUnsafeTsInt);
      if (Result.isFailure(valRes)) return valRes;
      if (valRes.success.kind === "int") {
        const val = BigInt(valRes.success.value);
        if (val < TS_MIN_SAFE_BIGINT || val > TS_MAX_SAFE_BIGINT)
          return extFail(
            "unparseable-expression",
            `TS enum member ${name} value ${formatBigInt(val)} exceeds safe integer range`
          );
        variants.push({
          name,
          value: { kind: "int", value: formatBigInt(val) },
        });
        nextVal = val + 1n;
      } else if (valRes.success.kind === "string") {
        variants.push({
          name,
          value: { kind: "string", value: valRes.success.value },
        });
        nextVal = null;
      } else {
        return extFail(
          "unparseable-expression",
          `TS enum member ${name} must have an integer or string value`
        );
      }
    } else {
      if (nextVal === null)
        return extFail(
          "unparseable-expression",
          `TS enum member ${name} requires an initializer after a string member`
        );
      if (nextVal < TS_MIN_SAFE_BIGINT || nextVal > TS_MAX_SAFE_BIGINT)
        return extFail(
          "unparseable-expression",
          `TS enum member ${name} implicit value ${formatBigInt(nextVal)} exceeds safe integer range`
        );
      variants.push({
        name,
        value: { kind: "int", value: formatBigInt(nextVal) },
      });
      nextVal += 1n;
    }
  }
  if (!Arr.isReadonlyArrayNonEmpty(variants))
    return extFail(
      "unparseable-expression",
      `TS enum ${selector} has no members`
    );
  if (variants.length > MAX_CONFIG_PARITY_ENUM_VARIANTS)
    return extFail(
      "unparseable-expression",
      `TS enum ${selector} exceeds variant limit`
    );
  return Result.succeed(canonicalParityValue({ kind: "enum", variants }));
};

export const nodeStartOffset = (node: AstNode): string =>
  typeof node["start"] === "number" ? String(node["start"]) : "0";

export const wireFailure = (reason: string) =>
  extFail("unparseable-expression", reason);

export const isWireConst = (ta: unknown) =>
  isRecordNode(ta) &&
  ta["type"] === "TSTypeReference" &&
  ta["typeArguments"] === undefined &&
  isRecordNode(ta["typeName"]) &&
  ta["typeName"]["type"] === "Identifier" &&
  ta["typeName"]["name"] === "const";

export const tsValuesOps = {
  parseTsEnumNode,
  parseTsNumericNode,
  parseTsScalar,
  parseTsValue,
};
