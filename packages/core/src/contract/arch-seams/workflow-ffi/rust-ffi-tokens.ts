import * as Arr from "effect/Array";
import * as Num from "effect/Number";
import * as R from "effect/Result";
import * as Str from "effect/String";

import type { RustToken } from "../../config-parity-seam/rust-lex.ts";
import { rustScopeOps } from "../../config-parity-seam/rust-scope.ts";

export interface ExtractedFfiSignature {
  readonly name: string;
  readonly params: ReadonlyArray<string>;
  readonly returns: string;
}

export const mapRustFfiType = (raw: string): string => {
  const t = Str.replace(/\s+/gu, "")(raw);
  if (t === "" || t === "()") return "void";
  if (t === "bool") return "bool";
  if (
    t === "u8" ||
    t === "i8" ||
    t === "u16" ||
    t === "i16" ||
    t === "u32" ||
    t === "i32" ||
    t === "u64" ||
    t === "i64" ||
    t === "usize" ||
    t === "isize" ||
    t === "f32" ||
    t === "f64"
  )
    return t;
  if (t === "*constc_char" || t === "*mutc_char" || t === "&str") return "utf8";
  if (t === "&[u8]" || t === "Vec<u8>") return "bytes";
  if (Str.startsWith("*const")(t) || Str.startsWith("*mut")(t)) return "ptr";
  return t;
};

const isRustSym = (
  tokens: ReadonlyArray<RustToken>,
  idx: number,
  text: string
): boolean => {
  const tok = tokens[idx];
  return tok?.kind === "symbol" && tok.text === text;
};

const isRustIdent = (
  tokens: ReadonlyArray<RustToken>,
  idx: number,
  text?: string
): boolean => {
  const tok = tokens[idx];
  return tok?.kind === "ident" && (text === undefined || tok.text === text);
};

const findBalancedEndInRange = (
  tokens: ReadonlyArray<RustToken>,
  openIdx: number,
  end: number
): number | undefined => {
  const found = rustScopeOps.findBalancedRustDelimiterEnd(tokens, openIdx);
  return Num.between(found, { minimum: 0, maximum: end }) ? found : undefined;
};

export const validateRustDelimiterBalance = (
  tokens: ReadonlyArray<RustToken>
): R.Result<void, string> => {
  const stack: Array<string> = [];
  for (const tok of tokens) {
    if (tok.kind !== "symbol") continue;
    if (tok.text === "(") stack.push(")");
    else if (tok.text === "[") stack.push("]");
    else if (tok.text === "{") stack.push("}");
    else if (tok.text === ")" || tok.text === "]" || tok.text === "}") {
      const expected = stack.pop();
      if (expected !== tok.text) {
        return R.fail(`Unmatched Rust delimiter '${tok.text}'`);
      }
    }
  }
  if (stack.length > 0) {
    return R.fail(
      `Unterminated Rust delimiter, expected '${stack[stack.length - 1] ?? ""}'`
    );
  }
  return R.void;
};

const parseRustFfiParams = (
  paramTokens: ReadonlyArray<RustToken>,
  fnName: string
): R.Result<ReadonlyArray<string>, string> => {
  if (paramTokens.length === 0) return R.succeed([]);
  const groups: Array<Array<RustToken>> = [];
  let cur: Array<RustToken> = [];
  let depth = 0;
  let angle = 0;
  for (const tok of paramTokens) {
    if (tok.kind === "symbol") {
      if (tok.text === "(" || tok.text === "[" || tok.text === "{") depth += 1;
      else if (
        (tok.text === ")" || tok.text === "]" || tok.text === "}") &&
        depth > 0
      )
        depth -= 1;
      else if (tok.text === "<" && depth === 0) angle += 1;
      else if (tok.text === ">" && depth === 0 && angle > 0) angle -= 1;
      else if (tok.text === "," && depth === 0 && angle === 0) {
        groups.push(cur);
        cur = [];
        continue;
      }
    }
    cur.push(tok);
  }
  if (cur.length > 0) groups.push(cur);

  const params: Array<string> = [];
  for (const group of groups) {
    if (group.length === 0) {
      return R.fail(`Empty Rust FFI parameter in '${fnName}'`);
    }
    let idx = 0;
    while (idx < group.length && isRustSym(group, idx, "#")) {
      if (!isRustSym(group, idx + 1, "[")) {
        return R.fail(
          `Malformed attribute on Rust FFI parameter in '${fnName}'`
        );
      }
      const attrEnd = findBalancedEndInRange(group, idx + 1, group.length);
      if (attrEnd === undefined) {
        return R.fail(
          `Unterminated attribute on Rust FFI parameter in '${fnName}'`
        );
      }
      idx = attrEnd;
    }
    if (isRustIdent(group, idx, "mut")) idx += 1;
    if (!isRustIdent(group, idx)) {
      return R.fail(
        `Unparseable Rust FFI parameter in '${fnName}': ${Arr.join(
          Arr.map(group, (t) => t.text),
          " "
        )}`
      );
    }
    idx += 1;
    if (!isRustSym(group, idx, ":")) {
      return R.fail(
        `Missing type annotation in Rust FFI parameter for '${fnName}'`
      );
    }
    const typeToks = group.slice(idx + 1);
    if (typeToks.length === 0) {
      return R.fail(`Empty parameter type in Rust FFI function '${fnName}'`);
    }
    params.push(
      mapRustFfiType(
        Arr.join(
          Arr.map(typeToks, (t) => t.text),
          ""
        )
      )
    );
  }
  return R.succeed(params);
};

const advanceToItemTerminator = (
  tokens: ReadonlyArray<RustToken>,
  start: number,
  end: number,
  allowBrace: boolean
): R.Result<number, string> => {
  let i = start;
  while (i < end) {
    const tok = tokens[i];
    if (tok === undefined) break;
    if (tok.kind === "symbol") {
      if (tok.text === ";") return R.succeed(i + 1);
      if (tok.text === "{") {
        const blockEnd = findBalancedEndInRange(tokens, i, end);
        if (blockEnd === undefined) {
          return R.fail("Unterminated Rust block in FFI binding");
        }
        if (allowBrace) return R.succeed(blockEnd);
        i = blockEnd;
        continue;
      }
      if (tok.text === "(" || tok.text === "[") {
        const grpEnd = findBalancedEndInRange(tokens, i, end);
        if (grpEnd === undefined) {
          return R.fail("Unterminated Rust delimiter group in FFI binding");
        }
        i = grpEnd;
        continue;
      }
    }
    i += 1;
  }
  return R.fail("Unterminated Rust item in FFI binding");
};

export const rustFfiTokenOps = {
  isRustSym,
  isRustIdent,
  findBalancedEndInRange,
  parseRustFfiParams,
  advanceToItemTerminator,
} as const;
