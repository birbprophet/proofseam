import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { STANDARD_KERNEL_AXIOMS } from "../receipt.ts";
import { isNonBlankWellFormed } from "../seam-value.ts";
import { Sha256Digest as H, Nat } from "../text.ts";

export const HOST_PREMISE_WITNESS_SCHEMA_VERSION =
  "host-premise-witness-seam/1" as const;

export const MAX_HOST_PREMISE_SYMBOL_LENGTH = 512;
export const MAX_HOST_PREMISE_SOURCE_PATH_LENGTH = 1024;
export const MAX_HOST_PREMISE_SOURCE_CHARS = 1_048_576;
export const MAX_HOST_PREMISE_RAW_ITEMS = 256;
export const MAX_HOST_PREMISE_SOURCES = 64;
export const MAX_HOST_PREMISE_DECIMAL_CHARS = 128;
export const MAX_HOST_PREMISE_JSON_DEPTH = 32;

export const ZERO_SHA256: H = `sha256:${Str.repeat(64)("0")}`;
export const FORBIDDEN_KEYS: ReadonlySet<string> = new Set([
  "__proto__",
  "constructor",
  "prototype",
]);
export const STANDARD_AXIOM_SET: ReadonlySet<string> = new Set(
  STANDARD_KERNEL_AXIOMS
);
export const DECIMAL_RE = /^(-?)(0|[1-9]\d*)(?:\.(\d+))?$/u;
export const RATIONAL_RE = /^(-?)(0|[1-9]\d*)\/([1-9]\d*)$/u;
export const PATH_PART = /^(?!\.{1,2}$)[A-Za-z0-9_@.+-]+$/u;
export const VIEW_EXPR_RE =
  /(?<![\p{L}\p{M}\p{N}_'!?.])view\s+([A-Za-z_][A-Za-z0-9_']*)\s+(after|before)(?![\p{L}\p{M}\p{N}_'!?.])/gu;
export const STRICT_VIEW_EXPR_RE =
  /^view\s+([A-Za-z_][A-Za-z0-9_']*)\s+(after|before)$/u;
export const STRICT_VIEW_DROPPED_RE = /^view\s+([A-Za-z_][A-Za-z0-9_']*)$/u;
export const STRICT_OBS_EXPR_RE =
  /^([A-Za-z_][A-Za-z0-9_']*)\s+([A-Za-z_][A-Za-z0-9_']*)\s+(after|before)$/u;
const LEAN_IDENT_SEG = "[\\p{L}\\p{M}\\p{N}_'!?]+";
export const LEAN_QUALIFIED_NAME_RE = new RegExp(
  `^(${LEAN_IDENT_SEG}(?:\\.${LEAN_IDENT_SEG})*)(?![\\p{L}\\p{M}\\p{N}_'!?.])`,
  "u"
);
export const LEAN_SORRY_RE =
  /(?<![\p{L}\p{M}\p{N}_'!?])(?:sorry|admit|sorryAx)(?![\p{L}\p{M}\p{N}_'!?])/u;
export const LEAN_MODIFIERS: ReadonlySet<string> = new Set([
  "private",
  "protected",
  "noncomputable",
  "partial",
  "unsafe",
  "nonrec",
  "local",
  "scoped",
  "meta",
]);
export const LEAN_PROOF_DECL_KINDS: ReadonlySet<string> = new Set([
  "theorem",
  "lemma",
]);
export const LEAN_IDENT_CHAR_RE = /[\p{L}\p{M}\p{N}_'!?]/u;
export const LEAN_NON_PROOF_DECL_KINDS: ReadonlySet<string> = new Set([
  "axiom",
  "def",
  "abbrev",
  "opaque",
  "inductive",
  "structure",
  "class",
  "instance",
  "example",
  "constant",
  "mutual",
  "variable",
  "variables",
  "universe",
  "universes",
  "import",
  "attribute",
  "deriving",
  "syntax",
  "macro",
  "elab",
  "notation",
  "infix",
  "infixl",
  "infixr",
  "prefix",
  "postfix",
  "declare_syntax_cat",
  "initialize",
  "builtin_initialize",
]);
export const ASSUMED_CMP_RE =
  /^([A-Za-z_][A-Za-z0-9_.-]*)\s*(==|>=|>|<=|<)\s*(.+)$/u;
export const ASSUMED_CHAINED_RANGE_RE =
  /^(\S+)\s*(<=|<)\s*([A-Za-z_][A-Za-z0-9_.-]*)\s*(<=|<)\s*(\S+)$/u;
export const ASSUMED_IN_RE =
  /^([A-Za-z_][A-Za-z0-9_.-]*)\s+in\s+([([{])([\s\S]*)([)\]}])$/u;
export const BARE_SCALAR_STR_RE = /^[A-Za-z0-9_.:/@+-]+$/u;
export const SCHEMA_INDEX_RE = /\[\d+\]/gu;
export const SOURCE_ENTRY_INDEX_RE = /Source entry \d+/gu;

export interface ExactRational {
  readonly num: bigint;
  readonly den: bigint;
}

export const absBigInt = (n: bigint): bigint => (n < 0n ? -n : n);

const gcdBigInt = (a: bigint, b: bigint): bigint => {
  let x = absBigInt(a);
  let y = absBigInt(b);
  while (y !== 0n) {
    const r = x % y;
    x = y;
    y = r;
  }
  return x === 0n ? 1n : x;
};

const reduceRational = (num: bigint, den: bigint): ExactRational => {
  if (den === 0n) return { num: 0n, den: 1n };
  if (num === 0n) return { num: 0n, den: 1n };
  const sign = den < 0n ? -1n : 1n;
  const n = num * sign;
  const d = den * sign;
  const g = gcdBigInt(n, d);
  return { num: n / g, den: d / g };
};

export const pow10 = (exp: number): bigint => {
  let out = 1n;
  for (let i = 0; i < exp; i += 1) out *= 10n;
  return out;
};

export const parseRationalSlash = (raw: string): ExactRational | null => {
  const rat = RATIONAL_RE.exec(raw);
  if (rat === null) return null;
  const sign = rat[1] === "-" ? -1n : 1n;
  const num = BigInt(rat[2] ?? "0");
  const den = BigInt(rat[3] ?? "1");
  if (den === 0n || (num === 0n && sign < 0n)) return null;
  return reduceRational(sign * num, den);
};

export const canonicalRationalKey = (r: ExactRational): string =>
  `${String(r.num)}/${String(r.den)}`;

export const sortStrings = (xs: ReadonlyArray<string>): ReadonlyArray<string> =>
  Arr.sort(xs, Order.String);

export const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "count cannot be -0")
);

export const normalizeWs = (s: string): string => {
  const out: Array<string> = [];
  let quote: string | null = null;
  let pendingSpace = false;
  let emitted = false;
  let prevIdent = false;
  for (let i = 0; i < s.length; i += 1) {
    const ch = s[i] ?? "";
    if (quote !== null) {
      out.push(ch);
      if (ch === "\\" && i + 1 < s.length) {
        out.push(s[i + 1] ?? "");
        i += 1;
        continue;
      }
      if (ch === quote) {
        quote = null;
        prevIdent = false;
      }
      continue;
    }
    if (/\s/u.test(ch)) {
      if (emitted) pendingSpace = true;
      prevIdent = false;
      continue;
    }
    if (pendingSpace) {
      out.push(" ");
      pendingSpace = false;
    }
    emitted = true;
    out.push(ch);
    if (ch === '"' || (ch === "'" && !prevIdent)) {
      quote = ch;
      prevIdent = false;
    } else {
      prevIdent = LEAN_IDENT_CHAR_RE.test(ch);
    }
  }
  return Arr.join(out, "");
};

export const stripBalancedOuterParens = (raw: string): string => {
  let s = normalizeWs(raw);
  while (s.length >= 2 && s[0] === "(" && s[s.length - 1] === ")") {
    let depth = 0;
    let wrapped = true;
    let quote: string | null = null;
    let prevIdent = false;
    for (let i = 0; i < s.length - 1; i += 1) {
      const ch = s[i] ?? "";
      if (quote !== null) {
        if (ch === "\\" && i + 1 < s.length) {
          i += 1;
          continue;
        }
        if (ch === quote) {
          quote = null;
          prevIdent = false;
        }
        continue;
      }
      if (ch === '"' || (ch === "'" && !prevIdent)) {
        quote = ch;
        prevIdent = false;
        continue;
      }
      if (ch === "(") {
        depth += 1;
        prevIdent = false;
      } else if (ch === ")") {
        depth -= 1;
        prevIdent = false;
        if (depth === 0) {
          wrapped = false;
          break;
        }
      } else {
        prevIdent = LEAN_IDENT_CHAR_RE.test(ch);
      }
    }
    if (!wrapped || quote !== null) break;
    s = normalizeWs(Str.slice(1, s.length - 1)(s));
  }
  return s;
};

export const splitCommaRespectingQuotes = (
  raw: string
): ReadonlyArray<string> | null => {
  const trimmed = normalizeWs(raw);
  if (trimmed.length === 0) return null;
  const parts: Array<string> = [];
  let start = 0;
  let quote: string | null = null;
  for (let i = 0; i < trimmed.length; i += 1) {
    const ch = trimmed[i];
    if (quote !== null) {
      if (ch === "\\" && i + 1 < trimmed.length) {
        i += 1;
        continue;
      }
      if (ch === quote) quote = null;
      continue;
    }
    if (ch === '"' || ch === "'") {
      quote = ch;
      continue;
    }
    if (ch === ",") {
      const item = normalizeWs(Str.slice(start, i)(trimmed));
      if (item.length === 0) return null;
      parts.push(item);
      start = i + 1;
    }
  }
  if (quote !== null) return null;
  const tail = normalizeWs(Str.slice(start)(trimmed));
  if (tail.length === 0) return null;
  parts.push(tail);
  return parts;
};

const parseQuotedStringScalar = (
  token: string,
  quote: '"' | "'"
): string | null => {
  const out: Array<string> = [];
  for (let i = 1; i < token.length; i += 1) {
    const ch = token[i] ?? "";
    if (ch === "\\") {
      if (i + 1 >= token.length) return null;
      const esc = token[i + 1] ?? "";
      if (esc === quote) out.push(quote);
      else if (esc === "\\") out.push("\\");
      else if (esc === "n") out.push("\n");
      else if (esc === "t") out.push("\t");
      else if (esc === "r") out.push("\r");
      else return null;
      i += 1;
      continue;
    }
    if (ch === quote) {
      if (Str.trim(Str.slice(i + 1)(token)).length > 0) return null;
      const decoded = Arr.join(out, "");
      return isNonBlankWellFormed(decoded) ? decoded : null;
    }
    out.push(ch);
  }
  return null;
};

const splitTopLevelEquality = (
  sig: string,
  norm: (s: string) => string = normalizeWs
): readonly [string, string] | null => {
  let depth = 0;
  let eqIndex = -1;
  for (let i = 0; i < sig.length; i += 1) {
    const ch = sig[i];
    if (ch === "(" || ch === "[" || ch === "{") depth += 1;
    else if (ch === ")" || ch === "]" || ch === "}")
      depth = Math.max(0, depth - 1);
    else if (
      ch === "=" &&
      depth === 0 &&
      sig[i - 1] !== "=" &&
      sig[i + 1] !== "=" &&
      sig[i - 1] !== "!" &&
      sig[i - 1] !== "<" &&
      sig[i - 1] !== ">" &&
      sig[i - 1] !== ":"
    ) {
      if (eqIndex >= 0) return null;
      eqIndex = i;
    }
  }
  if (eqIndex < 0) return null;
  const lhs = norm(Str.slice(0, eqIndex)(sig));
  const rhs = norm(Str.slice(eqIndex + 1)(sig));
  if (lhs.length === 0 || rhs.length === 0) return null;
  return [lhs, rhs];
};

export const extractViewMatches = (
  text: string
): ReadonlyArray<{ readonly variable: string; readonly phase: string }> => {
  const matches: Array<{ readonly variable: string; readonly phase: string }> =
    [];
  const re = new RegExp(VIEW_EXPR_RE.source, VIEW_EXPR_RE.flags);
  let m: RegExpExecArray | null = re.exec(text);
  while (m !== null) {
    matches.push({ variable: m[1] ?? "", phase: m[2] ?? "" });
    m = re.exec(text);
  }
  return matches;
};

const isHexDigit = (ch: string): boolean => /^[0-9A-Fa-f]$/u.test(ch);

const tryConsumeLeanCharLiteral = (
  content: string,
  start: number
): number => {
  const n = content.length;
  if (start + 2 >= n || content[start] !== "'") return -1;
  const first = content[start + 1];
  if (first === undefined || first === "\n" || first === "\r" || first === "'")
    return -1;
  if (first === "\\") {
    const esc = content[start + 2];
    if (esc === undefined) return -1;
    if (
      esc === "\\" ||
      esc === '"' ||
      esc === "'" ||
      esc === "n" ||
      esc === "t" ||
      esc === "r" ||
      esc === "0"
    ) {
      return start + 3 < n && content[start + 3] === "'" ? start + 4 : -1;
    }
    let hexLen = 0;
    if (esc === "x") hexLen = 2;
    else if (esc === "u") hexLen = 4;
    else if (esc === "U") hexLen = 8;
    else return -1;
    const endHex = start + 3 + hexLen;
    if (endHex >= n) return -1;
    for (let k = start + 3; k < endHex; k += 1) {
      const h = content[k];
      if (h === undefined || !isHexDigit(h)) return -1;
    }
    return content[endHex] === "'" ? endHex + 1 : -1;
  }
  const cpOpt = Str.codePointAt(start + 1)(content);
  if (Option.isNone(cpOpt)) return -1;
  const step = cpOpt.value > 0xffff ? 2 : 1;
  const closeIdx = start + 1 + step;
  return closeIdx < n && content[closeIdx] === "'" ? closeIdx + 1 : -1;
};

export const hasLeanProofBody = (body: string): boolean => {
  let parenDepth = 0;
  let bracketDepth = 0;
  let braceDepth = 0;
  let seenBar = false;
  const n = body.length;
  let i = 0;
  while (i < n) {
    const ch = body[i];
    const next = body[i + 1];
    if (ch === "(") {
      parenDepth += 1;
      i += 1;
      continue;
    }
    if (ch === ")") {
      if (parenDepth > 0) parenDepth -= 1;
      i += 1;
      continue;
    }
    if (ch === "[") {
      bracketDepth += 1;
      i += 1;
      continue;
    }
    if (ch === "]") {
      if (bracketDepth > 0) bracketDepth -= 1;
      i += 1;
      continue;
    }
    if (ch === "{") {
      braceDepth += 1;
      i += 1;
      continue;
    }
    if (ch === "}") {
      if (braceDepth > 0) braceDepth -= 1;
      i += 1;
      continue;
    }
    if (parenDepth === 0 && bracketDepth === 0 && braceDepth === 0) {
      if (ch === ":" && next === "=") {
        const tail = Str.trim(Str.slice(i + 2)(body));
        return tail.length > 0 && tail !== "by";
      }
      if (ch === "|") {
        if (next === "|" || next === ">") {
          i += 2;
          continue;
        }
        if (i > 0 && body[i - 1] === "<") {
          i += 1;
          continue;
        }
        seenBar = true;
        i += 1;
        continue;
      }
      if (seenBar && ch === "=" && next === ">") {
        const tail = Str.trim(Str.slice(i + 2)(body));
        return tail.length > 0 && tail !== "by";
      }
    }
    i += 1;
  }
  return false;
};

export const stripLeanAttributesAndModifiers = (line: string): string => {
  let rest = Str.trimStart(line);
  while (rest.length > 0) {
    if (Str.startsWith("@[")(rest)) {
      let depth = 0;
      let idx = 1;
      while (idx < rest.length) {
        const ch = rest[idx];
        if (ch === "[") depth += 1;
        else if (ch === "]") {
          depth -= 1;
          if (depth === 0) {
            idx += 1;
            break;
          }
        }
        idx += 1;
      }
      if (depth !== 0) break;
      rest = Str.trimStart(Str.slice(idx)(rest));
      continue;
    }
    const kwMatch = /^([A-Za-z_]+)(?![\p{L}\p{M}\p{N}_'!?.])/u.exec(rest);
    if (kwMatch === null) break;
    const kw = kwMatch[1] ?? "";
    if (!LEAN_MODIFIERS.has(kw)) break;
    rest = Str.trimStart(Str.slice(kw.length)(rest));
  }
  return rest;
};

export const constantOps = {
  gcdBigInt,
  parseQuotedStringScalar,
  reduceRational,
  splitTopLevelEquality,
  tryConsumeLeanCharLiteral,
};
