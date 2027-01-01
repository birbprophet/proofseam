import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { type ExtractionError, lexOps } from "./lex-common.ts";
import {
  parseRustConstType,
  parseRustValue,
  parseRustValueDetailed,
  rustLexOps,
  type RustToken,
} from "./rust-lex.ts";
import {
  analyzeRustScopes,
  isRustSelectorValid,
  rustScopeOps,
} from "./rust-scope.ts";
import {
  ConfigParityIdent,
  type ExtractedBinding,
  FORBIDDEN_KEYS,
  MAX_CONFIG_PARITY_ENUM_VARIANTS,
  MAX_CONFIG_PARITY_EXPRESSION_LENGTH,
  type ParityEnumVariant,
} from "./schema.ts";
import { canonOps, formatBigInt } from "./value-canon.ts";

const { extFail } = lexOps;
const { tokenizeRust, validateRustScalarAgainstType } = rustLexOps;
const { isRustCfgAttr, skipRustAttr } = rustScopeOps;
const { canonicalParityValue } = canonOps;

interface RustConstMatch {
  readonly rhs: ReadonlyArray<RustToken>;
  readonly typeTokens: ReadonlyArray<RustToken>;
  readonly fullName: string;
  readonly tokenIndex: number;
}

const extractRustConst = (
  source: string,
  selector: string,
  hooks: {
    readonly isBlockCommentStart: (
      c: number,
      src: string,
      i: number
    ) => boolean;
    readonly checkAmbiguous: (
      matches: ReadonlyArray<RustConstMatch>,
      selector: string
    ) => Result.Result<void, ExtractionError>;
  }
): Result.Result<ExtractedBinding, ExtractionError> => {
  if (!isRustSelectorValid(selector))
    return extFail(
      "invalid-selector",
      `Invalid Rust const selector: ${selector}`
    );
  const tokRes = tokenizeRust(source, hooks.isBlockCommentStart);
  if (Result.isFailure(tokRes)) return Result.fail(tokRes.failure);
  const tokens = tokRes.success;
  const scopesRes = analyzeRustScopes(tokens);
  if (Result.isFailure(scopesRes)) return Result.fail(scopesRes.failure);
  const scopes = scopesRes.success;
  const matches: Array<RustConstMatch> = [];
  let matchHasCfg = false;

  for (let i = 0; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t === undefined || t.kind !== "ident" || t.text !== "const") continue;
    const itemScope = scopes[i];
    if (
      itemScope === undefined ||
      !itemScope.atModuleLevel ||
      itemScope.inMacro
    )
      continue;
    const nameTok = tokens[i + 1];
    if (nameTok === undefined || nameTok.kind !== "ident") continue;
    if (
      nameTok.text === "fn" ||
      nameTok.text === "unsafe" ||
      nameTok.text === "async"
    )
      continue;
    const colonTok = tokens[i + 2];
    if (
      colonTok === undefined ||
      colonTok.kind !== "symbol" ||
      colonTok.text !== ":"
    )
      continue;
    const scope = itemScope.scope;
    const fullName =
      scope.length > 0
        ? `${Arr.join(scope, "::")}::${nameTok.text}`
        : nameTok.text;
    if (fullName !== selector) continue;
    if (itemScope.hasCfg) matchHasCfg = true;
    let j = i + 3;
    let depth = 0;
    let eqIdx = -1;
    while (j < tokens.length) {
      const cur = tokens[j];
      if (cur === undefined) break;
      if (depth === 0) {
        if (cur.kind === "symbol" && cur.text === "=") {
          eqIdx = j;
          break;
        }
        if (cur.kind === "symbol" && (cur.text === ";" || cur.text === "{"))
          break;
      }
      if (
        cur.kind === "symbol" &&
        (cur.text === "(" ||
          cur.text === "[" ||
          cur.text === "{" ||
          cur.text === "<")
      )
        depth += 1;
      else if (
        cur.kind === "symbol" &&
        (cur.text === ")" ||
          cur.text === "]" ||
          cur.text === "}" ||
          cur.text === ">") &&
        depth > 0
      )
        depth -= 1;
      j += 1;
    }
    if (eqIdx < 0)
      return extFail(
        "unparseable-expression",
        `Rust const ${fullName} has no '=' value`
      );
    let k = eqIdx + 1;
    let rDepth = 0;
    let semiIdx = -1;
    while (k < tokens.length) {
      const cur = tokens[k];
      if (cur === undefined) break;
      if (rDepth === 0 && cur.kind === "symbol" && cur.text === ";") {
        semiIdx = k;
        break;
      }
      if (
        cur.kind === "symbol" &&
        (cur.text === "(" || cur.text === "[" || cur.text === "{")
      )
        rDepth += 1;
      else if (
        cur.kind === "symbol" &&
        (cur.text === ")" || cur.text === "]" || cur.text === "}") &&
        rDepth > 0
      )
        rDepth -= 1;
      k += 1;
    }
    if (semiIdx < 0)
      return extFail(
        "unparseable-expression",
        `Rust const ${fullName} missing terminating ';'`
      );
    matches.push({
      rhs: tokens.slice(eqIdx + 1, semiIdx),
      typeTokens: tokens.slice(i + 3, eqIdx),
      fullName,
      tokenIndex: i,
    });
    i = semiIdx;
  }

  if (matches.length === 0)
    return extFail("unresolved-symbol", `Rust const not found: ${selector}`);
  const ambErr = hooks.checkAmbiguous(matches, selector);
  if (Result.isFailure(ambErr)) return Result.fail(ambErr.failure);
  if (matchHasCfg)
    return extFail(
      "unparseable-expression",
      `Rust const ${selector} uses conditional compilation (cfg/cfg_attr)`
    );
  const firstMatch = matches[0];
  if (firstMatch === undefined)
    return extFail("unresolved-symbol", `Rust const not found: ${selector}`);
  if (firstMatch.rhs.length > MAX_CONFIG_PARITY_EXPRESSION_LENGTH)
    return extFail(
      "unparseable-expression",
      `Rust expression too long: ${selector}`
    );
  const typeRes = parseRustConstType(firstMatch.typeTokens);
  if (Result.isFailure(typeRes)) return Result.fail(typeRes.failure);
  const valRes = parseRustValueDetailed(firstMatch.rhs);
  if (Result.isFailure(valRes)) return Result.fail(valRes.failure);
  const checkedRes = validateRustScalarAgainstType(
    valRes.success,
    typeRes.success
  );
  if (Result.isFailure(checkedRes)) return Result.fail(checkedRes.failure);
  return Result.succeed({
    value: checkedRes.success,
    resolvedDeclId: `${firstMatch.fullName}@${String(firstMatch.tokenIndex)}`,
  });
};

interface RustEnumMatch {
  readonly body: ReadonlyArray<RustToken>;
  readonly fullName: string;
  readonly tokenIndex: number;
}

const extractRustEnum = (
  source: string,
  selector: string,
  hooks: {
    readonly isBlockCommentStart: (
      c: number,
      src: string,
      i: number
    ) => boolean;
    readonly isPayloadTok: (nextTok: RustToken | undefined) => boolean;
  }
): Result.Result<ExtractedBinding, ExtractionError> => {
  if (!isRustSelectorValid(selector))
    return extFail(
      "invalid-selector",
      `Invalid Rust enum selector: ${selector}`
    );
  const tokRes = tokenizeRust(source, hooks.isBlockCommentStart);
  if (Result.isFailure(tokRes)) return Result.fail(tokRes.failure);
  const tokens = tokRes.success;
  const scopesRes = analyzeRustScopes(tokens);
  if (Result.isFailure(scopesRes)) return Result.fail(scopesRes.failure);
  const scopes = scopesRes.success;
  const matches: Array<RustEnumMatch> = [];
  let matchHasCfg = false;

  for (let i = 0; i < tokens.length; i += 1) {
    const t = tokens[i];
    if (t === undefined || t.kind !== "ident" || t.text !== "enum") continue;
    const itemScope = scopes[i];
    if (
      itemScope === undefined ||
      !itemScope.atModuleLevel ||
      itemScope.inMacro
    )
      continue;
    const nameTok = tokens[i + 1];
    if (nameTok === undefined || nameTok.kind !== "ident") continue;
    const scope = itemScope.scope;
    const fullName =
      scope.length > 0
        ? `${Arr.join(scope, "::")}::${nameTok.text}`
        : nameTok.text;
    if (fullName !== selector) continue;
    if (itemScope.hasCfg) matchHasCfg = true;
    let j = i + 2;
    while (
      j < tokens.length &&
      !(tokens[j]?.kind === "symbol" && tokens[j]?.text === "{")
    ) {
      if (tokens[j]?.kind === "symbol" && tokens[j]?.text === ";") break;
      j += 1;
    }
    if (tokens[j]?.kind !== "symbol" || tokens[j]?.text !== "{")
      return extFail(
        "unparseable-expression",
        `Rust enum ${fullName} missing body`
      );
    let depth = 0;
    let close = -1;
    for (let k = j; k < tokens.length; k += 1) {
      const cur = tokens[k];
      if (cur === undefined) break;
      if (cur.kind === "symbol" && cur.text === "{") depth += 1;
      else if (cur.kind === "symbol" && cur.text === "}") {
        depth -= 1;
        if (depth === 0) {
          close = k;
          break;
        }
      }
    }
    if (close < 0)
      return extFail(
        "unparseable-expression",
        `Unterminated Rust enum ${fullName}`
      );
    matches.push({
      body: tokens.slice(j + 1, close),
      fullName,
      tokenIndex: i,
    });
    i = close;
  }

  if (matches.length === 0)
    return extFail("unresolved-symbol", `Rust enum not found: ${selector}`);
  if (matches.length > 1)
    return extFail(
      "ambiguous-definition",
      `Rust enum defined ${String(matches.length)} times: ${selector}`
    );
  if (matchHasCfg)
    return extFail(
      "unparseable-expression",
      `Rust enum ${selector} uses conditional compilation (cfg/cfg_attr)`
    );

  const firstMatch = matches[0];
  if (firstMatch === undefined)
    return extFail("unresolved-symbol", `Rust enum not found: ${selector}`);
  const body = firstMatch.body;
  const resolvedDeclId = `${firstMatch.fullName}@${String(firstMatch.tokenIndex)}`;
  const variants: Array<ParityEnumVariant> = [];
  const seen = new Set<string>();
  const seenDiscriminants = new Set<string>();
  let nextVal = 0n;
  let i = 0;
  while (i < body.length) {
    const afterAttr = skipRustAttr(body, i);
    if (afterAttr !== i) {
      if (isRustCfgAttr(body, i, afterAttr))
        return extFail(
          "unparseable-expression",
          `Rust enum ${selector} contains conditional compilation attribute (cfg/cfg_attr)`
        );
      i = afterAttr;
      continue;
    }
    const nameTok = body[i];
    if (nameTok === undefined) break;
    if (nameTok.kind !== "ident")
      return extFail(
        "unparseable-expression",
        `Expected Rust enum variant identifier, got ${nameTok.text}`
      );
    const vName = nameTok.text;
    if (FORBIDDEN_KEYS.has(vName))
      return extFail(
        "unparseable-expression",
        `Forbidden enum variant name: ${vName}`
      );
    if (!S.is(ConfigParityIdent)(vName))
      return extFail(
        "unparseable-expression",
        `Invalid Rust enum variant name: ${nameTok.text}`
      );
    if (seen.has(vName))
      return extFail(
        "ambiguous-definition",
        `Duplicate Rust enum variant: ${vName}`
      );
    seen.add(vName);
    i += 1;
    let val = nextVal;
    const nextTok = body[i];
    if (hooks.isPayloadTok(nextTok))
      return extFail(
        "unparseable-expression",
        `Rust enum variant ${vName} carries payload data and has no pure discriminant`
      );
    if (nextTok?.kind === "symbol" && nextTok.text === "=") {
      i += 1;
      const exprStart = i;
      while (
        i < body.length &&
        !(body[i]?.kind === "symbol" && body[i]?.text === ",")
      )
        i += 1;
      const valRes = parseRustValue(body.slice(exprStart, i));
      if (Result.isFailure(valRes)) return Result.fail(valRes.failure);
      if (valRes.success.kind !== "int")
        return extFail(
          "unparseable-expression",
          `Rust enum discriminant for ${vName} must be an integer`
        );
      val = BigInt(valRes.success.value);
    }
    const valStr = formatBigInt(val);
    if (seenDiscriminants.has(valStr))
      return extFail(
        "ambiguous-definition",
        `Duplicate Rust enum discriminant ${valStr} on variant ${vName}`
      );
    seenDiscriminants.add(valStr);
    variants.push({ name: vName, value: { kind: "int", value: valStr } });
    nextVal = val + 1n;
    if (i < body.length) {
      if (body[i]?.kind !== "symbol" || body[i]?.text !== ",")
        return extFail(
          "unparseable-expression",
          `Expected ',' after Rust enum variant ${vName}`
        );
      i += 1;
    }
  }
  if (!Arr.isReadonlyArrayNonEmpty(variants))
    return extFail(
      "unparseable-expression",
      `Rust enum ${selector} has no variants`
    );
  if (variants.length > MAX_CONFIG_PARITY_ENUM_VARIANTS)
    return extFail(
      "unparseable-expression",
      `Rust enum ${selector} exceeds variant limit`
    );
  return Result.succeed({
    value: canonicalParityValue({ kind: "enum", variants }),
    resolvedDeclId,
  });
};

export const rustOps = {
  extractRustConst,
  extractRustEnum,
};
