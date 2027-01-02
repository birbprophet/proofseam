import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { isBoundedLeanOption, isSafeLeanOption } from "../lean-driver.ts";
import { badAx } from "../types.ts";
import {
  StatementInspectErrorCode,
  StatementInspectParseError,
} from "./schema.ts";

const parseErr = (code: StatementInspectErrorCode, message: string) =>
  StatementInspectParseError.make({ code, message });
export const scanOps = { parseErr };
const FORBIDDEN_TOKENS = new Set([
  "sorry",
  "admit",
  "unsafe",
  "partial",
  "opaque",
  "meta",
  "native_decide",
  "bv_decide",
  "bv_decide?",
  "bv_decide_push",
  "bv_check",
  "include_str",
  "dbg_trace",
  "run_tac",
  "run_meta",
  "run_elab",
  "run_cmd",
  "elab",
  "elab_rules",
  "macro",
  "macro_rules",
  "syntax",
  "notation",
  "infix",
  "infixl",
  "infixr",
  "prefix",
  "postfix",
  "initialize",
  "builtin_initialize",
  "implemented_by",
  "extern",
  "set_option",
  "println!",
  "panic!",
  "assert!",
  "debug_assert!",
  "unreachable!",
  "#eval",
  "#print",
  "#check",
]);
const FORBIDDEN_IDENTS = new Set([
  "sorry",
  "sorryAx",
  "IO",
  "BaseIO",
  "EIO",
  "EST",
  "System",
  "Lean",
  "Lake",
  "Macro",
  "dbgTrace",
  "dbgTraceVal",
  "dbgTraceIfShared",
  "dbgStackTrace",
  "dbgStackTraceIf",
  "dbgSleep",
  "unsafeIO",
  "unsafeBaseIO",
  "unsafeEIO",
  "unsafeCast",
  "println",
  "panic",
  "ofReduceBool",
  "ofReduceNat",
  "trustCompiler",
  "native",
]);
const isIdentStart = (ch: string) => /[\p{L}_#]/u.test(ch);
const isIdentCont = (ch: string) => /[\p{L}\p{N}_'!?]/u.test(ch);
const GUIL_IDENT_RE = /^[\p{L}_][\p{L}\p{N}_'!?]*$/u;
const checkIdentToken = (
  tok: string,
  path: string
): StatementInspectParseError | undefined => {
  const parts = Str.split(".")(tok);
  let code: StatementInspectErrorCode | undefined;
  if (tok === "opaque") code = "opaque-declaration";
  else if (
    FORBIDDEN_TOKENS.has(tok) ||
    Arr.some(parts, (x) => FORBIDDEN_IDENTS.has(x))
  )
    code = "forbidden-syntax";
  else if (Arr.some(parts, badAx)) code = "unexpected-axiom";
  return code === undefined
    ? undefined
    : parseErr(code, `Forbidden identifier ${tok} in ${path}`);
};
const TRIVIA_RE = /[ \t\r\n]+|--[^\n]*/y;
const OPTION_NAME_RE = /[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*/y;
const OPTION_VALUE_RE = /(?:true|false)(?![\p{L}\p{N}_'!?.«])/uy;
const OPTION_NUMBER_RE = /[0-9]+(?![\p{L}\p{N}_'!?.«])/uy;
const matchAt = (r: RegExp, raw: string, at: number) => {
  r.lastIndex = at;
  return r.exec(raw)?.[0];
};
const skipTrivia = (raw: string, from: number): number => {
  let i = from;
  for (;;) {
    const plain = matchAt(TRIVIA_RE, raw, i);
    if (plain !== undefined) i += plain.length;
    else if (Str.startsWith("/-")(Str.slice(i, i + 2)(raw))) {
      let depth = 0;
      do {
        const pair = Str.slice(i, i + 2)(raw);
        if (pair === "") return i;
        if (pair === "/-") depth += 1;
        else if (pair === "-/") depth -= 1;
        i += pair === "/-" || pair === "-/" ? 2 : 1;
      } while (depth > 0);
    } else return i;
  }
};
const safeOptionEnd = (raw: string, from: number): number | undefined => {
  const nameAt = skipTrivia(raw, from);
  const name = matchAt(OPTION_NAME_RE, raw, nameAt);
  if (name === undefined) return undefined;
  const nameEnd = nameAt + name.length;
  const valueAt = skipTrivia(raw, nameEnd);
  const digits = matchAt(OPTION_NUMBER_RE, raw, valueAt);
  if (digits !== undefined)
    return isBoundedLeanOption({ name, digits })
      ? valueAt + digits.length
      : undefined;
  const value = matchAt(OPTION_VALUE_RE, raw, valueAt);
  if (value === undefined || valueAt === nameEnd) return undefined;
  return isSafeLeanOption({ name, value: value === "true" })
    ? valueAt + value.length
    : undefined;
};
export const scanStatementSource = ({
  raw,
  path,
}: {
  readonly raw: string;
  readonly path: string;
}): Result.Result<void, StatementInspectParseError> => {
  if (raw.length > 1_048_576 || Str.includes("\0")(raw))
    return Result.fail(parseErr("invalid-input", `Invalid file: ${path}`));
  let i = 0;
  let prevWasIdent = false;
  while (i < raw.length) {
    const [ch, nx] = [raw[i] ?? "", raw[i + 1] ?? ""];
    if (ch === " " || ch === "\t" || ch === "\r" || ch === "\n") {
      i += 1;
      prevWasIdent = false;
      continue;
    }
    if (ch === "-" && nx === "-") {
      while (i < raw.length && raw[i] !== "\n") i += 1;
      prevWasIdent = false;
      continue;
    }
    if (ch === "/" && nx === "-") {
      let depth = 1;
      i += 2;
      while (i < raw.length && depth > 0) {
        const [c0, c1] = [raw[i] ?? "", raw[i + 1] ?? ""];
        if (c0 === "/" && c1 === "-") {
          depth += 1;
          i += 2;
        } else if (c0 === "-" && c1 === "/") {
          depth -= 1;
          i += 2;
        } else i += 1;
      }
      if (depth > 0)
        return Result.fail(
          parseErr("forbidden-syntax", `Unterminated block comment in ${path}`)
        );
      prevWasIdent = false;
      continue;
    }
    if (ch === "r" && !prevWasIdent) {
      let hashes = 0;
      let j = i + 1;
      while (j < raw.length && raw[j] === "#") {
        hashes += 1;
        j += 1;
      }
      if (raw[j] === '"') {
        const closer = `"${Str.repeat(hashes)("#")}`;
        const relEnd = Str.indexOf(closer)(Str.slice(j + 1)(raw));
        if (Option.isNone(relEnd))
          return Result.fail(
            parseErr("forbidden-syntax", `Unterminated raw string in ${path}`)
          );
        i = j + 1 + relEnd.value + closer.length;
        prevWasIdent = false;
        continue;
      }
    }
    if (ch === '"') {
      i += 1;
      let closed = false;
      while (i < raw.length) {
        const sc = raw[i] ?? "";
        if (sc === "\\") {
          i += 2;
          continue;
        }
        i += 1;
        if (sc === '"') {
          closed = true;
          break;
        }
      }
      if (!closed)
        return Result.fail(
          parseErr("forbidden-syntax", `Unterminated string literal in ${path}`)
        );
      prevWasIdent = false;
      continue;
    }
    if (ch === "'" && !prevWasIdent) {
      i += 1;
      while (i < raw.length) {
        const cc = raw[i] ?? "";
        if (cc === "\\") {
          i += 2;
          continue;
        }
        i += 1;
        if (cc === "'") break;
      }
      prevWasIdent = false;
      continue;
    }
    if (ch === "«") {
      const rel = Str.indexOf("»")(Str.slice(i + 1)(raw));
      const close = Option.isNone(rel) ? -1 : i + 1 + rel.value;
      const body = close < 0 ? "" : Str.slice(i + 1, close)(raw);
      if (close < 0 || !GUIL_IDENT_RE.test(body))
        return Result.fail(
          parseErr("forbidden-syntax", `Forbidden guillemet in ${path}`)
        );
      const err = checkIdentToken(body, path);
      if (err !== undefined) return Result.fail(err);
      i = close + 1;
      prevWasIdent = true;
      continue;
    }
    if (ch === "»")
      return Result.fail(
        parseErr("forbidden-syntax", `Guillemet forbidden in ${path}`)
      );
    if (isIdentStart(ch)) {
      const start = i;
      i += 1;
      while (i < raw.length) {
        const cc = raw[i] ?? "";
        if (isIdentCont(cc)) i += 1;
        else if (cc === "." && isIdentStart(raw[i + 1] ?? "")) i += 2;
        else break;
      }
      const tok = Str.slice(start, i)(raw);
      const optionEnd =
        tok === "set_option" ? safeOptionEnd(raw, i) : undefined;
      if (optionEnd !== undefined) {
        i = optionEnd;
        prevWasIdent = true;
        continue;
      }
      const err = checkIdentToken(tok, path);
      if (err !== undefined) return Result.fail(err);
      prevWasIdent = true;
      continue;
    }
    i += 1;
    prevWasIdent = false;
  }
  return Result.void;
};
