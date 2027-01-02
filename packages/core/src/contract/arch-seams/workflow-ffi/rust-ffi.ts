import * as Arr from "effect/Array";
import * as R from "effect/Result";

import {
  rustLexOps,
  type RustToken,
} from "../../config-parity-seam/rust-lex.ts";
import { analyzeRustScopes } from "../../config-parity-seam/rust-scope.ts";
import {
  type ExtractedFfiSignature,
  mapRustFfiType,
  rustFfiTokenOps,
  validateRustDelimiterBalance,
} from "./rust-ffi-tokens.ts";

const {
  advanceToItemTerminator,
  findBalancedEndInRange,
  isRustIdent,
  isRustSym,
  parseRustFfiParams,
} = rustFfiTokenOps;

export const extractRustFfiFunctions = (
  source: string
): R.Result<ReadonlyMap<string, ExtractedFfiSignature>, string> => {
  const tokRes = rustLexOps.tokenizeRust(
    source,
    (c, src, idx) => c === 0x2f && src.charCodeAt(idx + 1) === 0x2a
  );
  if (R.isFailure(tokRes)) return R.fail(tokRes.failure.message);
  const tokens = tokRes.success;
  const balRes = validateRustDelimiterBalance(tokens);
  if (R.isFailure(balRes)) return R.fail(balRes.failure);
  const scopeRes = analyzeRustScopes(tokens);
  if (R.isFailure(scopeRes)) return R.fail(scopeRes.failure.message);
  const scopes = scopeRes.success;

  const map = new Map<string, ExtractedFfiSignature>();

  const parseExternCFn = (
    fnStart: number,
    end: number,
    requireSemicolon: boolean
  ): R.Result<number, string> => {
    let idx = fnStart;
    if (scopes[idx]?.hasCfg === true) {
      return R.fail("Rust FFI function uses conditional compilation #[cfg]");
    }
    const nameTok = tokens[idx];
    if (nameTok === undefined || nameTok.kind !== "ident") {
      return R.fail("Expected function name after 'fn' in Rust FFI binding");
    }
    const fnName = nameTok.text;
    idx += 1;
    if (isRustSym(tokens, idx, "<")) {
      return R.fail(`Generic Rust FFI function '${fnName}' is unsupported`);
    }
    if (!isRustSym(tokens, idx, "(")) {
      return R.fail(
        `Expected parameter list '(' for Rust FFI function '${fnName}'`
      );
    }
    const paramsEnd = findBalancedEndInRange(tokens, idx, end);
    if (paramsEnd === undefined) {
      return R.fail(
        `Unterminated parameter list for Rust FFI function '${fnName}'`
      );
    }
    const paramsRes = parseRustFfiParams(
      tokens.slice(idx + 1, paramsEnd - 1),
      fnName
    );
    if (R.isFailure(paramsRes)) return R.fail(paramsRes.failure);
    idx = paramsEnd;

    const retToks: Array<RustToken> = [];
    if (isRustSym(tokens, idx, "-") && isRustSym(tokens, idx + 1, ">")) {
      idx += 2;
      while (idx < end) {
        if (isRustSym(tokens, idx, "{") || isRustSym(tokens, idx, ";")) break;
        if (isRustIdent(tokens, idx, "where")) {
          return R.fail(
            `Generic where clause unsupported on Rust FFI function '${fnName}'`
          );
        }
        const curTok = tokens[idx];
        if (curTok === undefined) break;
        if (
          curTok.kind === "symbol" &&
          (curTok.text === "(" || curTok.text === "[")
        ) {
          const grpEnd = findBalancedEndInRange(tokens, idx, end);
          if (grpEnd === undefined) {
            return R.fail(
              `Unterminated return type in Rust FFI function '${fnName}'`
            );
          }
          for (let k = idx; k < grpEnd; k += 1) {
            const gTok = tokens[k];
            if (gTok !== undefined) retToks.push(gTok);
          }
          idx = grpEnd;
          continue;
        }
        retToks.push(curTok);
        idx += 1;
      }
      if (retToks.length === 0) {
        return R.fail(
          `Missing return type after '->' in Rust FFI function '${fnName}'`
        );
      }
    }

    let nextIdx: number;
    if (requireSemicolon) {
      if (!isRustSym(tokens, idx, ";")) {
        return R.fail(
          `Expected ';' after extern Rust FFI declaration '${fnName}'`
        );
      }
      nextIdx = idx + 1;
    } else {
      if (!isRustSym(tokens, idx, "{")) {
        return R.fail(`Expected '{' body for Rust FFI function '${fnName}'`);
      }
      const bodyEnd = findBalancedEndInRange(tokens, idx, end);
      if (bodyEnd === undefined) {
        return R.fail(`Unterminated body for Rust FFI function '${fnName}'`);
      }
      nextIdx = bodyEnd;
    }

    if (map.has(fnName)) {
      return R.fail(`Duplicate Rust FFI symbol '${fnName}'`);
    }
    const rawRet = Arr.join(
      Arr.map(retToks, (t) => t.text),
      ""
    );
    map.set(fnName, {
      name: fnName,
      params: paramsRes.success,
      returns: mapRustFfiType(rawRet),
    });
    return R.succeed(nextIdx);
  };

  const parseRegularFn = (
    fnStart: number,
    end: number
  ): R.Result<number, string> => {
    let idx = fnStart;
    if (!isRustIdent(tokens, idx)) {
      return R.fail("Expected function name after 'fn' in Rust FFI binding");
    }
    idx += 1;
    while (idx < end && !isRustSym(tokens, idx, "(")) {
      if (isRustSym(tokens, idx, "{") || isRustSym(tokens, idx, ";")) {
        return R.fail("Malformed Rust function header in FFI binding");
      }
      idx += 1;
    }
    if (!isRustSym(tokens, idx, "(")) {
      return R.fail("Missing parameter list in Rust function");
    }
    const paramsEnd = findBalancedEndInRange(tokens, idx, end);
    if (paramsEnd === undefined) {
      return R.fail("Unterminated parameter list in Rust function");
    }
    idx = paramsEnd;
    while (idx < end && !isRustSym(tokens, idx, "{")) {
      if (isRustSym(tokens, idx, ";")) {
        return R.fail(
          "Unexpected ';' instead of function body in Rust FFI binding"
        );
      }
      if (isRustSym(tokens, idx, "(") || isRustSym(tokens, idx, "[")) {
        const grpEnd = findBalancedEndInRange(tokens, idx, end);
        if (grpEnd === undefined) {
          return R.fail("Unterminated delimiter in Rust function signature");
        }
        idx = grpEnd;
        continue;
      }
      idx += 1;
    }
    if (!isRustSym(tokens, idx, "{")) {
      return R.fail("Missing '{' body in Rust function");
    }
    const bodyEnd = findBalancedEndInRange(tokens, idx, end);
    if (bodyEnd === undefined) {
      return R.fail("Unterminated Rust function body");
    }
    return R.succeed(bodyEnd);
  };

  const parseItems = (
    start: number,
    end: number,
    inExternCBlock: boolean
  ): R.Result<void, string> => {
    let i = start;
    while (i < end) {
      if (isRustSym(tokens, i, ";")) {
        i += 1;
        continue;
      }
      while (i < end && isRustSym(tokens, i, "#")) {
        let j = i + 1;
        if (isRustSym(tokens, j, "!")) j += 1;
        if (!isRustSym(tokens, j, "[")) {
          return R.fail("Malformed Rust attribute in FFI binding");
        }
        const attrEnd = findBalancedEndInRange(tokens, j, end);
        if (attrEnd === undefined) {
          return R.fail("Unterminated Rust attribute in FFI binding");
        }
        i = attrEnd;
      }
      if (i >= end) break;

      if (isRustIdent(tokens, i, "pub")) {
        i += 1;
        if (isRustSym(tokens, i, "(")) {
          const visEnd = findBalancedEndInRange(tokens, i, end);
          if (visEnd === undefined) {
            return R.fail("Unterminated Rust visibility modifier");
          }
          i = visEnd;
        }
      }

      while (i < end) {
        if (
          isRustIdent(tokens, i, "default") ||
          isRustIdent(tokens, i, "async") ||
          isRustIdent(tokens, i, "unsafe")
        ) {
          i += 1;
          continue;
        }
        if (
          isRustIdent(tokens, i, "const") &&
          (isRustIdent(tokens, i + 1, "fn") ||
            isRustIdent(tokens, i + 1, "unsafe") ||
            isRustIdent(tokens, i + 1, "extern"))
        ) {
          i += 1;
          continue;
        }
        break;
      }
      if (i >= end) {
        return R.fail("Dangling Rust item modifiers at end of FFI binding");
      }

      if (inExternCBlock) {
        if (isRustIdent(tokens, i, "fn")) {
          const next = parseExternCFn(i + 1, end, true);
          if (R.isFailure(next)) return R.fail(next.failure);
          i = next.success;
          continue;
        }
        if (
          isRustIdent(tokens, i, "static") ||
          isRustIdent(tokens, i, "type")
        ) {
          const next = advanceToItemTerminator(tokens, i + 1, end, false);
          if (R.isFailure(next)) return R.fail(next.failure);
          i = next.success;
          continue;
        }
        return R.fail(
          `Unexpected token '${tokens[i]?.text ?? ""}' inside Rust extern block`
        );
      }

      if (isRustIdent(tokens, i, "extern")) {
        i += 1;
        if (isRustIdent(tokens, i, "crate")) {
          const next = advanceToItemTerminator(tokens, i + 1, end, false);
          if (R.isFailure(next)) return R.fail(next.failure);
          i = next.success;
          continue;
        }
        let abi = "C";
        const abiTok = tokens[i];
        if (abiTok?.kind === "string") {
          abi = abiTok.text;
          i += 1;
        }
        if (isRustSym(tokens, i, "{")) {
          const blockEnd = findBalancedEndInRange(tokens, i, end);
          if (blockEnd === undefined) {
            return R.fail("Unterminated Rust extern block");
          }
          if (abi === "C") {
            const inner = parseItems(i + 1, blockEnd - 1, true);
            if (R.isFailure(inner)) return inner;
          }
          i = blockEnd;
          continue;
        }
        if (isRustIdent(tokens, i, "fn")) {
          const next =
            abi === "C"
              ? parseExternCFn(i + 1, end, false)
              : parseRegularFn(i + 1, end);
          if (R.isFailure(next)) return R.fail(next.failure);
          i = next.success;
          continue;
        }
        return R.fail("Invalid Rust extern item in FFI binding");
      }

      if (isRustIdent(tokens, i, "fn")) {
        const next = parseRegularFn(i + 1, end);
        if (R.isFailure(next)) return R.fail(next.failure);
        i = next.success;
        continue;
      }

      if (isRustIdent(tokens, i, "mod")) {
        if (!isRustIdent(tokens, i + 1)) {
          return R.fail("Expected module name after 'mod' in Rust FFI binding");
        }
        if (isRustSym(tokens, i + 2, ";")) {
          i += 3;
          continue;
        }
        if (isRustSym(tokens, i + 2, "{")) {
          const modEnd = findBalancedEndInRange(tokens, i + 2, end);
          if (modEnd === undefined) {
            return R.fail("Unterminated Rust module block");
          }
          const inner = parseItems(i + 3, modEnd - 1, false);
          if (R.isFailure(inner)) return inner;
          i = modEnd;
          continue;
        }
        return R.fail("Expected ';' or '{' after Rust module declaration");
      }

      if (
        isRustIdent(tokens, i, "use") ||
        isRustIdent(tokens, i, "type") ||
        isRustIdent(tokens, i, "const") ||
        isRustIdent(tokens, i, "static")
      ) {
        const next = advanceToItemTerminator(tokens, i + 1, end, false);
        if (R.isFailure(next)) return R.fail(next.failure);
        i = next.success;
        continue;
      }

      if (
        isRustIdent(tokens, i, "struct") ||
        isRustIdent(tokens, i, "enum") ||
        isRustIdent(tokens, i, "union") ||
        isRustIdent(tokens, i, "trait") ||
        isRustIdent(tokens, i, "impl")
      ) {
        const next = advanceToItemTerminator(tokens, i + 1, end, true);
        if (R.isFailure(next)) return R.fail(next.failure);
        i = next.success;
        continue;
      }

      if (
        isRustIdent(tokens, i) &&
        isRustSym(tokens, i + 1, "!") &&
        (isRustSym(tokens, i + 2, "(") ||
          isRustSym(tokens, i + 2, "[") ||
          isRustSym(tokens, i + 2, "{") ||
          (isRustIdent(tokens, i, "macro_rules") &&
            isRustIdent(tokens, i + 2) &&
            (isRustSym(tokens, i + 3, "(") ||
              isRustSym(tokens, i + 3, "[") ||
              isRustSym(tokens, i + 3, "{"))))
      ) {
        const delimIdx =
          isRustIdent(tokens, i, "macro_rules") && isRustIdent(tokens, i + 2)
            ? i + 3
            : i + 2;
        const macEnd = findBalancedEndInRange(tokens, delimIdx, end);
        if (macEnd === undefined) {
          return R.fail("Unterminated Rust macro item in FFI binding");
        }
        if (tokens[delimIdx]?.text !== "{") {
          if (!isRustSym(tokens, macEnd, ";")) {
            return R.fail("Expected ';' after Rust macro invocation");
          }
          i = macEnd + 1;
        } else {
          i = macEnd;
        }
        continue;
      }

      return R.fail(
        `Unexpected top-level Rust token '${tokens[i]?.text ?? ""}' in FFI binding`
      );
    }
    return R.void;
  };

  const parsedItems = parseItems(0, tokens.length, false);
  if (R.isFailure(parsedItems)) return R.fail(parsedItems.failure);
  return R.succeed(map);
};
