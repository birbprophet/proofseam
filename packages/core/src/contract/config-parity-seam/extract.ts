import * as Result from "effect/Result";

import { cmpOps as Cmp } from "./compare.ts";
import { jsonOps, type PathSegment } from "./json-extract.ts";
import { leanOps } from "./lean-extract.ts";
import { type ExtractionError, lexOps } from "./lex-common.ts";
import { rustOps } from "./rust-extract.ts";
import * as Sch from "./schema.ts";
import { tsOps } from "./ts-extract.ts";
import { wireFailure } from "./ts-values.ts";
import { wireEnumOps } from "./wire-enum.ts";

const { FORBIDDEN_KEYS, MAX_CONFIG_PARITY_VALUE_DEPTH } = Sch;
const { sCode } = Sch.schOps;
const { extFail } = lexOps;
const { stringEnum, tsWireEnum } = wireEnumOps;

const canonicalSelectorIdentity = (
  extractor: Sch.ConfigParityExtractorKind,
  selector: string
): string => Cmp.canonicalSelectorIdentity(extractor, selector, onSelKey);

const isRustBlk = (c: number, src: string, i: number) => {
  if (i >= 0) {
    if (c === 0x2f && sCode(src, i + 1) === 0x2a) {
      return true;
    }
  }
  return false;
};

const onSelKey = (
  key: string,
  ch: string | undefined,
  segs: Array<PathSegment>,
  i: number
): Result.Result<
  { readonly nextI: number; readonly bracket: boolean },
  ExtractionError
> => {
  for (let step = 0; step < 1; step += 1) {
    if (ch === ".") {
      if (FORBIDDEN_KEYS.has(key))
        return extFail(
          "invalid-selector",
          `Forbidden prototype key in selector: ${key}`
        );
      segs.push({ kind: "key", key });
      i += key.length;
      continue;
    }
    if (ch === "[") {
      return Result.succeed({ nextI: i, bracket: true });
    }
  }
  return Result.succeed({ nextI: i, bracket: false });
};

const chkLeanAmb = (matches: ReadonlyArray<unknown>, selector: string) => {
  if (matches.length > 1)
    return extFail(
      "ambiguous-definition",
      `Lean constant defined ${String(matches.length)} times: ${selector}`
    );
  return Result.succeed(undefined);
};

const chkRustAmb = (matches: ReadonlyArray<unknown>, selector: string) => {
  if (matches.length > 1)
    return extFail(
      "ambiguous-definition",
      `Rust const defined ${String(matches.length)} times: ${selector}`
    );
  return Result.succeed(undefined);
};

const isRustPay = (
  nextTok: { readonly kind: string; readonly text: string } | undefined
) => {
  for (let k = 0; k < 1; k += 1) {
    if (
      nextTok?.kind === "symbol" &&
      (nextTok.text === "(" || nextTok.text === "{")
    )
      return true;
  }
  return false;
};

const isUnsafeTsInt = (
  signedNum: number,
  parsedInt: { readonly success: bigint }
) => {
  for (let k = 0; k < 1; k += 1) {
    if (
      !Number.isSafeInteger(signedNum) ||
      BigInt(signedNum) !== parsedInt.success
    )
      return true;
  }
  return false;
};

const extractBindingValue = (
  extractor: Sch.ConfigParityExtractorKind,
  source: string,
  selector: string,
  ordered: boolean,
  wireEnum: boolean
): Result.Result<Sch.ExtractedBinding, ExtractionError> => {
  if (wireEnum && extractor !== "ts:export" && extractor !== "json:jsonpath")
    return wireFailure("Unsupported wire enum extractor");
  switch (extractor) {
    case "lean:Const":
      return leanOps.extractLeanConst(source, selector, ordered, {
        isNestedBlockOpen: (src, i) => {
          if (sCode(src, i) === 0x2f && sCode(src, i + 1) === 0x2d) {
            return true;
          }
          return false;
        },
        isWhereStop: (rhsStop) => {
          if (rhsStop?.kind === "ident" && rhsStop.text === "where")
            return true;
          return false;
        },
        checkAmbiguous: chkLeanAmb,
      });
    case "rust:const":
      return rustOps.extractRustConst(source, selector, {
        isBlockCommentStart: isRustBlk,
        checkAmbiguous: (matches) => chkRustAmb(matches, selector),
      });
    case "rust:enum":
      return rustOps.extractRustEnum(source, selector, {
        isBlockCommentStart: isRustBlk,
        isPayloadTok: isRustPay,
      });
    case "ts:export":
      return tsOps.extractTsExport(source, selector, ordered, wireEnum, {
        tsWireEnum,
        isNonConstDecl: (decl) => {
          if (decl["kind"] !== "const") {
            return true;
          }
          return false;
        },
        isUnsafeTsInt,
        isComputedProp: (prop) => {
          if (prop["computed"] === true) return true;
          return false;
        },
      });
    case "json:jsonpath": {
      const checkDupJsonKey = (seen: ReadonlySet<string>, key: string) => {
        if (seen.has(key))
          return extFail(
            "ambiguous-definition",
            `Duplicate key in JSON source: ${key}`
          );
        return Result.succeed(undefined);
      };
      return jsonOps.extractJsonPath(source, selector, ordered, wireEnum, {
        isDepthExceeded: (depth) => depth > MAX_CONFIG_PARITY_VALUE_DEPTH,
        checkDupJsonKey,
        handleSelectorKey: onSelKey,
        stringEnum,
      });
    }
  }
};

export const extractOps = { canonicalSelectorIdentity, extractBindingValue };
