import * as Arr from "effect/Array";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Predicate from "effect/Predicate";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import { parseStrictJson } from "./strict-json.ts";
import { isAttributionToken } from "./targeted-mutation.ts";
import {
  digestOf,
  Sha256Digest as H,
  kit,
  Nat,
  WellFormedString as NE,
  WellFormedText as Txt,
  strict,
} from "./text.ts";

export const FAULT_STRENGTH_DIFF_SCHEMA_VERSION =
  "fault-strength-diff/1" as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;
const { Boolean: B, Record: R, NullOr: Null } = S;

const GLOB = /[*?[\]{}!#]/u;
const FORBIDDEN_KEYS = new Set(["__proto__", "constructor", "prototype"]);
const PLACEHOLDER_SIGNERS = new Set([
  "todo",
  "tbd",
  "none",
  "n/a",
  "na",
  "auto",
  "unknown",
  "bot",
  "placeholder",
  "anonymous",
]);

const isRepoFile = (p: string): boolean =>
  p.length > 0 &&
  p.isWellFormed() &&
  !Str.startsWith("/")(p) &&
  !Str.includes("\\")(p) &&
  !Str.includes("\0")(p) &&
  !/^[A-Za-z]:/u.test(p) &&
  !GLOB.test(p) &&
  Arr.every(
    Str.split("/")(p),
    (part) => part !== "" && part !== "." && part !== ".."
  );

const RepoFile = NE.check(
  S.makeFilter(
    (p: string) => isRepoFile(p) || "path must be a normalized repo file"
  )
);

const SafeText = Txt.check(
  S.makeFilter((s: string) => !Str.includes("\0")(s) || "NUL byte disallowed")
);

const NonBlankText = NE.check(
  S.makeFilter(
    (s: string) =>
      (!Str.includes("\0")(s) && Str.trim(s) !== "") ||
      "string must be non-blank and free of NUL"
  )
);

const AttributionToken = NE.check(
  S.makeFilter(
    (s: string) =>
      isAttributionToken(s) ||
      "expectedInvariantId/expectedErrorCode must be a non-blank token without whitespace, control chars, or wildcards"
  )
);

export const PlantedFault = St({
  file: SafeText,
  find: SafeText,
  replace: SafeText,
  expectCompileError: Opt(B),
  killedBy: Opt(NonBlankText),
  expectedInvariantId: Opt(AttributionToken),
  expectedErrorCode: Opt(AttributionToken),
});
export type PlantedFault = typeof PlantedFault.Type;

const Json = S.Json;

export const FaultStrengthSuite = S.StructWithRest(
  St({
    covers: Opt(A(SafeText)),
    breaks: A(PlantedFault),
    tests: Opt(A(SafeText)),
  }),
  [R(S.String, Json)]
);
export type FaultStrengthSuite = typeof FaultStrengthSuite.Type;

const ModelSpec = S.StructWithRest(St({ covers: Opt(A(SafeText)) }), [
  R(S.String, Json),
]);

export const FaultStrengthSpecsManifest = St({
  critical: Opt(A(SafeText)),
  arithmetic: Opt(A(SafeText)),
  specs: Opt(R(S.String, ModelSpec)),
  kani: Opt(R(S.String, ModelSpec)),
  proofs: Opt(R(S.String, FaultStrengthSuite)),
  mbt: Opt(R(S.String, FaultStrengthSuite)),
  security: Opt(R(S.String, FaultStrengthSuite)),
});
export type FaultStrengthSpecsManifest = typeof FaultStrengthSpecsManifest.Type;

export const FaultStrengthWaiver = St({
  suite: SafeText,
  file: SafeText,
  baseFind: SafeText,
  baseReplace: SafeText,
  baseExpectCompileError: Opt(B),
  headFind: Null(SafeText),
  headReplace: Null(SafeText),
  headExpectCompileError: Opt(Null(B)),
  reason: SafeText,
  signedOffBy: SafeText,
  faultPinDigest: SafeText,
});
export type FaultStrengthWaiver = typeof FaultStrengthWaiver.Type;

export const FaultStrengthDiffInput = St({
  schemaVersion: L(FAULT_STRENGTH_DIFF_SCHEMA_VERSION),
  baseSpecs: FaultStrengthSpecsManifest,
  headSpecs: FaultStrengthSpecsManifest,
  waivers: Opt(A(FaultStrengthWaiver)),
});
export type FaultStrengthDiffInput = typeof FaultStrengthDiffInput.Type;

export const FaultStrengthViolationCode = Lit([
  "invalid-input",
  "vacuous-baseline",
  "vacuous-head",
  "suite-removed",
  "fault-removed",
  "fault-collapsed",
  "fault-weakened",
  "find-selectivity-weakened",
  "duplicate-fault",
  "malformed-fault",
  "invalid-waiver",
  "forged-waiver",
  "duplicate-waiver",
  "stale-waiver",
]);
export type FaultStrengthViolationCode = typeof FaultStrengthViolationCode.Type;

export const FaultStrengthFinding = St({
  suite: NE,
  file: NE,
  baseFind: Null(Txt),
  baseReplace: Null(Txt),
  headFind: Null(Txt),
  headReplace: Null(Txt),
  strengthDelta: S.Int,
  code: FaultStrengthViolationCode,
  message: NE,
});
export type FaultStrengthFinding = typeof FaultStrengthFinding.Type;

export const FaultStrengthDiffVerdict = St({
  schemaVersion: L(FAULT_STRENGTH_DIFF_SCHEMA_VERSION),
  accepted: B,
  baseFaultCount: Nat,
  headFaultCount: Nat,
  checkedSuites: A(NE),
  waivedFaultCount: Nat,
  findings: A(FaultStrengthFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.findings.length === 0)
      ? undefined
      : "accepted iff zero findings"
  )
);
export type FaultStrengthDiffVerdict = typeof FaultStrengthDiffVerdict.Type;

export const FaultStrengthKind = Lit([
  "compile-error-only",
  "unconditional-crash",
  "unconditional-deletion",
  "coarse-constant",
  "narrow-clause-deletion",
  "targeted-expression",
  "targeted-literal",
  "targeted-conditional",
  "single-conjunct-or-guard",
  "boundary-operator",
]);
export type FaultStrengthKind = typeof FaultStrengthKind.Type;

export interface FaultStrengthProfile {
  readonly kind: FaultStrengthKind;
  readonly tier: number;
  readonly selectivity: number;
  readonly preservedRatioPct: number;
  readonly preservedConjuncts: number;
  readonly score: number;
}

const CODE_TOKEN =
  /'(?:\\.|[^'\\])*'|"(?:\\.|[^"\\])*"|`(?:\\.|[^`\\])*`|===|!==|==|!=|<=|>=|&&|\|\||=>|\?\?|\.\.\.|[A-Za-z_$][\w$]*|\d+(?:_\d+)*(?:\.\d+(?:_\d+)*)?|[!<>()[\]{},.;:?+\-*/%&|^~]/gu;

const tokenize = (text: string): ReadonlyArray<string> =>
  Option.getOrElse(Str.match(CODE_TOKEN)(text), () => []);

const COARSE_CONSTANTS = new Set([
  "true",
  "false",
  "null",
  "undefined",
  "0",
  "1",
  "-1",
  '""',
  "''",
  "``",
  "[]",
  "{}",
  "void 0",
  "NaN",
]);

const CRASH_PATTERN =
  /\b(?:throw|panic|unreachable|unimplemented|todo)\b|process\.exit\s*\(/u;

const CONTROL_PATTERN =
  /\b(?:if|else|while|for|switch|match|return|fn|function)\b/u;
const COMPARISON_OPS = new Set([
  "===",
  "!==",
  "==",
  "!=",
  "<=",
  ">=",
  "<",
  ">",
]);
const BOUNDARY_PAIRS = new Set([
  "<=:<",
  "<:<=",
  ">=:>",
  ">:>=",
  "+ 1:+ 0",
  "- 1:- 0",
  "> 0:>= 0",
  ">= 0:> 0",
  "< 0:<= 0",
  "<= 0:< 0",
]);
const LOGICAL_OPS = new Set(["&&", "||"]);

const STRING_OR_NUM =
  /^(?:'(?:\\.|[^'\\])*'|"(?:\\.|[^"\\])*"|`(?:\\.|[^`\\])*`|-?\d+(?:_\d+)*(?:\.\d+(?:_\d+)*)?)$/u;

const hasConditionalStructure = (
  text: string,
  tokens: ReadonlyArray<string>
): boolean =>
  CONTROL_PATTERN.test(text) ||
  Arr.some(
    tokens,
    (t) =>
      COMPARISON_OPS.has(t) ||
      LOGICAL_OPS.has(t) ||
      t === "?" ||
      t === "!" ||
      t === "??"
  );

const countConjuncts = (tokens: ReadonlyArray<string>): number => {
  const ops = Arr.filter(tokens, (t) => LOGICAL_OPS.has(t)).length;
  return ops > 0 ? ops + 1 : 0;
};

const isNarrowClauseFragment = (
  find: string,
  tokens: ReadonlyArray<string>
): boolean => {
  const trimmed = Str.trim(find);
  if (CONTROL_PATTERN.test(trimmed)) return false;
  if (Str.includes("{")(trimmed) && Str.includes("}")(trimmed)) return false;
  if (
    Str.startsWith("&&")(trimmed) ||
    Str.endsWith("&&")(trimmed) ||
    Str.startsWith("||")(trimmed) ||
    Str.endsWith("||")(trimmed)
  )
    return true;
  if (Str.startsWith("...")(trimmed)) return true;
  return tokens.length <= 6 && !Str.includes(";")(trimmed);
};

const isCoarseConstantExpr = (text: string): boolean => {
  const trimmed = Str.trim(text);
  if (COARSE_CONSTANTS.has(trimmed)) return true;
  if (/^(?:;|void\s+0\s*;?|return\s*;?|\{\s*\})$/u.test(trimmed)) return true;
  if (/^!+(?:true|false|0|1)$/u.test(trimmed)) return true;
  if (
    /^(?:-?\d+|true|false|null|undefined|"[^"]*"|'[^']*')\s*(?:===|!==|==|!=|<=|>=|<|>)\s*(?:-?\d+|true|false|null|undefined|"[^"]*"|'[^']*')$/u.test(
      trimmed
    )
  )
    return true;
  if (
    /^(?:if|while)\s*\(\s*(?:!*(?:true|false|0|1|null|undefined)|(?:-?\d+|true|false)\s*(?:===|!==|==|!=|<=|>=|<|>)\s*(?:-?\d+|true|false))\s*\)/u.test(
      trimmed
    )
  )
    return true;
  if (/^(?:if|while)\s*\([^)]*\)\s*\{\s*\}$/u.test(trimmed)) return true;
  if (
    /^return\s+(?:!*(?:true|false|0|1|-1)|null|undefined|""|''|\[\]|\{\})\s*;?$/u.test(
      trimmed
    )
  )
    return true;
  return false;
};

const COMPLEMENT_CMP = new Map<string, string>([
  ["===", "!=="],
  ["!==", "==="],
  ["==", "!="],
  ["!=", "=="],
  ["<", ">="],
  [">=", "<"],
  ["<=", ">"],
  [">", "<="],
]);

const FLIPPED_CMP = new Map<string, string>([
  ["===", "==="],
  ["!==", "!=="],
  ["==", "=="],
  ["!=", "!="],
  ["<", ">"],
  [">", "<"],
  ["<=", ">="],
  [">=", "<="],
]);

const BINARY_BARRIERS = new Set([
  "+",
  "-",
  "*",
  "/",
  "%",
  "&",
  "|",
  "^",
  "??",
  "?",
  ":",
  "=",
  "=>",
  ",",
  ";",
]);

const SPAN_DELIMITERS = new Set([";", "{", "}", ",", "=>", "?", ":", "="]);

const LEADING_SPAN_KEYWORDS = new Set([
  "if",
  "else",
  "while",
  "for",
  "return",
  "const",
  "let",
  "var",
  "case",
  "throw",
  "yield",
  "await",
]);

const PURE_LITERAL_RE =
  /^(?:true|false|null|undefined|-?\d+(?:_\d+)*(?:\.\d+(?:_\d+)*)?|'(?:\\.|[^'\\])*'|"(?:\\.|[^"\\])*"|`(?:\\.|[^`\\])*`)$/u;

const stripOuterParens = (
  tokens: ReadonlyArray<string>
): ReadonlyArray<string> => {
  let cur = tokens;
  while (cur.length >= 2 && cur[0] === "(" && cur[cur.length - 1] === ")") {
    let depth = 0;
    let wrapsAll = true;
    for (let i = 0; i < cur.length; i += 1) {
      const tok = cur[i];
      if (tok === "(") depth += 1;
      else if (tok === ")") depth -= 1;
      if (depth === 0 && i < cur.length - 1) {
        wrapsAll = false;
        break;
      }
    }
    if (!wrapsAll || depth !== 0) break;
    cur = cur.slice(1, cur.length - 1);
  }
  return cur;
};

const splitTopLevel = (
  tokens: ReadonlyArray<string>,
  op: string
): ReadonlyArray<ReadonlyArray<string>> => {
  const parts: Array<ReadonlyArray<string>> = [];
  let p = 0;
  let b = 0;
  let c = 0;
  let start = 0;
  for (let i = 0; i < tokens.length; i += 1) {
    const tok = tokens[i];
    if (tok === "(") p += 1;
    else if (tok === ")") p -= 1;
    else if (tok === "[") b += 1;
    else if (tok === "]") b -= 1;
    else if (tok === "{") c += 1;
    else if (tok === "}") c -= 1;
    else if (p === 0 && b === 0 && c === 0 && tok === op) {
      parts.push(tokens.slice(start, i));
      start = i + 1;
    }
  }
  parts.push(tokens.slice(start));
  return parts;
};

const findTopLevelComparison = (
  tokens: ReadonlyArray<string>
): { readonly idx: number; readonly op: string } | undefined => {
  let p = 0;
  let b = 0;
  let c = 0;
  let found: { readonly idx: number; readonly op: string } | undefined =
    undefined;
  for (let i = 0; i < tokens.length; i += 1) {
    const tok = tokens[i] ?? "";
    if (tok === "(") p += 1;
    else if (tok === ")") p -= 1;
    else if (tok === "[") b += 1;
    else if (tok === "]") b -= 1;
    else if (tok === "{") c += 1;
    else if (tok === "}") c -= 1;
    else if (p === 0 && b === 0 && c === 0) {
      if (COMPARISON_OPS.has(tok)) {
        if (found !== undefined) return undefined;
        found = { idx: i, op: tok };
      } else if (SPAN_DELIMITERS.has(tok) || LOGICAL_OPS.has(tok)) {
        return undefined;
      }
    }
  }
  return found;
};

const hasTopLevelBarrier = (tokens: ReadonlyArray<string>): boolean => {
  let p = 0;
  let b = 0;
  let c = 0;
  for (const tok of tokens) {
    if (tok === "(") p += 1;
    else if (tok === ")") p -= 1;
    else if (tok === "[") b += 1;
    else if (tok === "]") b -= 1;
    else if (tok === "{") c += 1;
    else if (tok === "}") c -= 1;
    else if (
      p === 0 &&
      b === 0 &&
      c === 0 &&
      (BINARY_BARRIERS.has(tok) ||
        COMPARISON_OPS.has(tok) ||
        LOGICAL_OPS.has(tok))
    )
      return true;
  }
  return false;
};

const isPureLiteralTokens = (tokens: ReadonlyArray<string>): boolean => {
  const t = stripOuterParens(tokens);
  if (t.length === 1) return PURE_LITERAL_RE.test(t[0] ?? "");
  if (t.length === 2 && t[0] === "-")
    return /^\d+(?:_\d+)*(?:\.\d+(?:_\d+)*)?$/u.test(t[1] ?? "");
  return false;
};

interface AnalyzedExpr {
  readonly norm: string;
  readonly negated: boolean;
  readonly baseNorm: string;
  readonly flatOp?: "||" | "&&";
  readonly flatItems?: ReadonlyArray<AnalyzedExpr>;
  readonly cmp?: {
    readonly op: string;
    readonly lhs: string;
    readonly rhs: string;
  };
  readonly constant: boolean | undefined;
  readonly taut: boolean;
}

const canonicalCmpKey = (op: string, lhs: string, rhs: string): string =>
  lhs <= rhs
    ? `${lhs} ${op} ${rhs}`
    : `${rhs} ${FLIPPED_CMP.get(op) ?? op} ${lhs}`;

const hasTopLevelSpanDelimiter = (tokens: ReadonlyArray<string>): boolean => {
  let p = 0;
  let b = 0;
  let c = 0;
  for (const tok of tokens) {
    if (tok === "(") p += 1;
    else if (tok === ")") p -= 1;
    else if (tok === "[") b += 1;
    else if (tok === "]") b -= 1;
    else if (tok === "{") c += 1;
    else if (tok === "}") c -= 1;
    else if (p === 0 && b === 0 && c === 0 && SPAN_DELIMITERS.has(tok))
      return true;
  }
  return false;
};

const withoutFlat = (e: AnalyzedExpr): AnalyzedExpr => ({
  norm: e.norm,
  negated: e.negated,
  baseNorm: e.baseNorm,
  ...(e.cmp === undefined ? {} : { cmp: e.cmp }),
  constant: e.constant,
  taut: e.taut,
});

const negateAnalyzed = (inner: AnalyzedExpr): AnalyzedExpr => {
  const constant = inner.constant === undefined ? undefined : !inner.constant;
  const negated = !inner.negated;
  const norm = negated ? `!${inner.baseNorm}` : inner.baseNorm;
  const cmp =
    inner.cmp !== undefined
      ? {
          op: COMPLEMENT_CMP.get(inner.cmp.op) ?? inner.cmp.op,
          lhs: inner.cmp.lhs,
          rhs: inner.cmp.rhs,
        }
      : undefined;
  let flatOp: "||" | "&&" | undefined = undefined;
  if (inner.flatOp === "||") flatOp = "&&";
  else if (inner.flatOp === "&&") flatOp = "||";
  const flatItems =
    inner.flatItems === undefined
      ? undefined
      : Arr.map(inner.flatItems, negateAnalyzed);
  return {
    norm,
    negated,
    baseNorm: inner.baseNorm,
    ...(flatOp === undefined ? {} : { flatOp }),
    ...(flatItems === undefined ? {} : { flatItems }),
    ...(cmp === undefined ? {} : { cmp }),
    constant,
    taut: inner.taut,
  };
};

const analyzeExpr = (
  rawTokens: ReadonlyArray<string>,
  depth = 0
): AnalyzedExpr => {
  const empty: AnalyzedExpr = {
    norm: "",
    negated: false,
    baseNorm: "",
    constant: undefined,
    taut: false,
  };
  if (depth > 32) return empty;
  const tokens = stripOuterParens(rawTokens);
  if (tokens.length === 0) return empty;

  if (hasTopLevelSpanDelimiter(tokens)) {
    let nestedTaut = false;
    let p = 0;
    let b = 0;
    let c = 0;
    let start = 0;
    for (let i = 0; i <= tokens.length; i += 1) {
      const tok = tokens[i] ?? "";
      if (i < tokens.length) {
        if (tok === "(") p += 1;
        else if (tok === ")") p -= 1;
        else if (tok === "[") b += 1;
        else if (tok === "]") b -= 1;
        else if (tok === "{") c += 1;
        else if (tok === "}") c -= 1;
      }
      if (
        i === tokens.length ||
        (p === 0 && b === 0 && c === 0 && SPAN_DELIMITERS.has(tok))
      ) {
        if (i > start) {
          const sub = analyzeExpr(tokens.slice(start, i), depth + 1);
          if (sub.taut) nestedTaut = true;
        }
        start = i + 1;
      }
    }
    const norm = Arr.join(tokens, " ");
    return {
      norm,
      negated: false,
      baseNorm: norm,
      constant: undefined,
      taut: nestedTaut,
    };
  }

  for (const logicOp of ["||", "&&"] as const) {
    const parts = splitTopLevel(tokens, logicOp);
    if (parts.length >= 2) {
      const children: Array<AnalyzedExpr> = [];
      const flatItems: Array<AnalyzedExpr> = [];
      let taut = false;
      const posAtoms = new Set<string>();
      const negAtoms = new Set<string>();
      const cmpKeys = new Set<string>();
      const recordItem = (child: AnalyzedExpr): void => {
        if (child.taut || child.constant !== undefined) taut = true;
        if (child.baseNorm !== "") {
          if (child.negated) {
            if (posAtoms.has(child.baseNorm)) taut = true;
            negAtoms.add(child.baseNorm);
          } else {
            if (negAtoms.has(child.baseNorm)) taut = true;
            posAtoms.add(child.baseNorm);
          }
        }
        if (child.cmp !== undefined) {
          const k = canonicalCmpKey(child.cmp.op, child.cmp.lhs, child.cmp.rhs);
          const compOp = COMPLEMENT_CMP.get(child.cmp.op);
          if (compOp !== undefined) {
            const compK = canonicalCmpKey(compOp, child.cmp.lhs, child.cmp.rhs);
            if (cmpKeys.has(compK)) taut = true;
          }
          cmpKeys.add(k);
        }
      };
      for (const part of parts) {
        if (part.length === 0) continue;
        const child = analyzeExpr(part, depth + 1);
        children.push(child);
        recordItem(child);
        if (child.flatOp === logicOp && child.flatItems !== undefined) {
          flatItems.push(withoutFlat(child));
          for (const nested of child.flatItems) {
            flatItems.push(nested);
            recordItem(nested);
          }
        } else {
          flatItems.push(child);
        }
      }
      const norm = Arr.join(
        Arr.map(children, (ch) => ch.norm),
        ` ${logicOp} `
      );
      return {
        norm,
        negated: false,
        baseNorm: norm,
        flatOp: logicOp,
        flatItems,
        constant: undefined,
        taut,
      };
    }
  }

  const cmpHit = findTopLevelComparison(tokens);
  if (
    cmpHit !== undefined &&
    cmpHit.idx > 0 &&
    cmpHit.idx < tokens.length - 1
  ) {
    const lhsTokens = tokens.slice(0, cmpHit.idx);
    const rhsTokens = tokens.slice(cmpHit.idx + 1);
    const lhs = analyzeExpr(lhsTokens, depth + 1);
    const rhs = analyzeExpr(rhsTokens, depth + 1);
    const reflexive = lhs.norm !== "" && lhs.norm === rhs.norm;
    const bothLit =
      isPureLiteralTokens(lhsTokens) && isPureLiteralTokens(rhsTokens);
    const taut = lhs.taut || rhs.taut || reflexive || bothLit;
    const norm = `${lhs.norm} ${cmpHit.op} ${rhs.norm}`;
    let cmpConst: boolean | undefined = undefined;
    if (reflexive)
      cmpConst =
        cmpHit.op === "===" ||
        cmpHit.op === "==" ||
        cmpHit.op === "<=" ||
        cmpHit.op === ">=";
    else if (bothLit) cmpConst = true;
    return {
      norm,
      negated: false,
      baseNorm: norm,
      cmp: { op: cmpHit.op, lhs: lhs.norm, rhs: rhs.norm },
      constant: cmpConst,
      taut,
    };
  }

  if (tokens[0] === "!") {
    let bangCount = 0;
    while (bangCount < tokens.length && tokens[bangCount] === "!")
      bangCount += 1;
    const rest = tokens.slice(bangCount);
    if (rest.length > 0 && !hasTopLevelBarrier(rest)) {
      const inner = analyzeExpr(rest, depth + 1);
      const odd = bangCount % 2 === 1;
      return odd ? negateAnalyzed(inner) : inner;
    }
  }

  if (tokens.length === 1 && (tokens[0] === "true" || tokens[0] === "false")) {
    const val = tokens[0] === "true";
    return {
      norm: tokens[0],
      negated: false,
      baseNorm: tokens[0],
      constant: val,
      taut: false,
    };
  }

  let nestedTaut = false;
  for (let i = 0; i < tokens.length; i += 1) {
    const open = tokens[i];
    if (open !== "(" && open !== "[") continue;
    const close = open === "(" ? ")" : "]";
    let d = 1;
    let j = i + 1;
    while (j < tokens.length && d > 0) {
      if (tokens[j] === open) d += 1;
      else if (tokens[j] === close) d -= 1;
      j += 1;
    }
    if (d === 0 && j - 1 > i + 1) {
      const inner = tokens.slice(i + 1, j - 1);
      for (const arg of splitTopLevel(inner, ",")) {
        if (analyzeExpr(arg, depth + 1).taut) nestedTaut = true;
      }
      i = j - 1;
    }
  }

  const norm = Arr.join(tokens, " ");
  return {
    norm,
    negated: false,
    baseNorm: norm,
    constant: undefined,
    taut: nestedTaut,
  };
};

const containsPropositionalTautologyOrContradiction = (
  text: string
): boolean => {
  const tokens = tokenize(text);
  if (tokens.length === 0) return false;

  for (let i = 0; i < tokens.length - 1; i += 1) {
    if (
      (tokens[i] === "if" || tokens[i] === "while") &&
      tokens[i + 1] === "("
    ) {
      let d = 1;
      let j = i + 2;
      while (j < tokens.length && d > 0) {
        if (tokens[j] === "(") d += 1;
        else if (tokens[j] === ")") d -= 1;
        j += 1;
      }
      if (d === 0) {
        const cond = analyzeExpr(tokens.slice(i + 2, j - 1));
        if (cond.taut || cond.constant !== undefined) return true;
      }
    }
  }

  const spans: Array<ReadonlyArray<string>> = [];
  let p = 0;
  let b = 0;
  let c = 0;
  let start = 0;
  for (let i = 0; i < tokens.length; i += 1) {
    const tok = tokens[i] ?? "";
    if (tok === "(") p += 1;
    else if (tok === ")") p -= 1;
    else if (tok === "[") b += 1;
    else if (tok === "]") b -= 1;
    else if (tok === "{") {
      if (p === 0 && b === 0 && c === 0 && i > start)
        spans.push(tokens.slice(start, i));
      c += 1;
      if (p === 0 && b === 0 && c === 1) start = i + 1;
    } else if (tok === "}") {
      if (p === 0 && b === 0 && c === 1 && i > start)
        spans.push(tokens.slice(start, i));
      c -= 1;
      if (p === 0 && b === 0 && c === 0) start = i + 1;
    } else if (p === 0 && b === 0 && c === 0 && SPAN_DELIMITERS.has(tok)) {
      if (i > start) spans.push(tokens.slice(start, i));
      start = i + 1;
    }
  }
  if (start < tokens.length) spans.push(tokens.slice(start));

  for (const rawSpan of spans) {
    let s = 0;
    let e = rawSpan.length;
    while (
      s < e &&
      (LEADING_SPAN_KEYWORDS.has(rawSpan[s] ?? "") ||
        LOGICAL_OPS.has(rawSpan[s] ?? ""))
    )
      s += 1;
    while (e > s && LOGICAL_OPS.has(rawSpan[e - 1] ?? "")) e -= 1;
    if (s >= e) continue;
    const analyzed = analyzeExpr(rawSpan.slice(s, e));
    if (analyzed.taut) return true;
  }

  return false;
};

const introducesTautologyOrContradiction = (
  find: string,
  replace: string
): boolean =>
  containsPropositionalTautologyOrContradiction(replace) &&
  !containsPropositionalTautologyOrContradiction(find);

const introducesCoarseConstantInSlot = (
  findTokens: ReadonlyArray<string>,
  replaceTokens: ReadonlyArray<string>,
  find: string,
  replace: string
): boolean => {
  if (isCoarseConstantExpr(replace) && !isCoarseConstantExpr(find)) return true;
  if (introducesTautologyOrContradiction(find, replace)) return true;
  const trimmedRep = Str.trim(replace);
  if (
    /\b(?:true|false|null|undefined)\b/u.test(trimmedRep) &&
    !/\b(?:true|false|null|undefined)\b/u.test(find) &&
    replaceTokens.length + 2 <= findTokens.length
  )
    return true;
  return false;
};

const tokenMultisetOverlap = (
  a: ReadonlyArray<string>,
  b: ReadonlyArray<string>
): number => {
  if (a.length === 0 || b.length === 0) return 0;
  const counts = new Map<string, number>();
  for (const t of b) counts.set(t, (counts.get(t) ?? 0) + 1);
  let shared = 0;
  for (const t of a) {
    const c = counts.get(t) ?? 0;
    if (c > 0) {
      shared += 1;
      counts.set(t, c - 1);
    }
  }
  return shared;
};

const diffTokens = (
  findTokens: ReadonlyArray<string>,
  replaceTokens: ReadonlyArray<string>
): {
  readonly removed: ReadonlyArray<string>;
  readonly added: ReadonlyArray<string>;
} => {
  let prefix = 0;
  while (
    prefix < findTokens.length &&
    prefix < replaceTokens.length &&
    findTokens[prefix] === replaceTokens[prefix]
  )
    prefix += 1;
  let suffix = 0;
  while (
    suffix < findTokens.length - prefix &&
    suffix < replaceTokens.length - prefix &&
    findTokens[findTokens.length - 1 - suffix] ===
      replaceTokens[replaceTokens.length - 1 - suffix]
  )
    suffix += 1;
  return {
    removed: findTokens.slice(prefix, findTokens.length - suffix),
    added: replaceTokens.slice(prefix, replaceTokens.length - suffix),
  };
};

const isBoundaryMutation = (
  removed: ReadonlyArray<string>,
  added: ReadonlyArray<string>
): boolean => {
  const key = `${Arr.join(removed, " ")}:${Arr.join(added, " ")}`;
  return BOUNDARY_PAIRS.has(key);
};

const isSingleOperatorOrConjunctMutation = (
  findTokens: ReadonlyArray<string>,
  replaceTokens: ReadonlyArray<string>,
  removed: ReadonlyArray<string>,
  added: ReadonlyArray<string>
): boolean => {
  if (removed.length === 1 && added.length === 1) {
    const r = removed[0] ?? "";
    const a = added[0] ?? "";
    if (COMPARISON_OPS.has(r) && COMPARISON_OPS.has(a)) return true;
    if (LOGICAL_OPS.has(r) && LOGICAL_OPS.has(a)) return true;
  }
  const baseConj = countConjuncts(findTokens);
  const headConj = countConjuncts(replaceTokens);
  if (
    baseConj >= 2 &&
    replaceTokens.length > 0 &&
    ((headConj === baseConj - 1 && baseConj >= 3) ||
      (baseConj === 2 &&
        headConj === 0 &&
        !isCoarseConstantExpr(Arr.join(replaceTokens, " "))))
  )
    return true;
  if (
    (removed.length === 1 && removed[0] === "!" && added.length === 0) ||
    (added.length === 1 && added[0] === "!" && removed.length === 0)
  )
    return true;
  return false;
};

const isTargetedLiteralSwap = (
  removed: ReadonlyArray<string>,
  added: ReadonlyArray<string>
): boolean => {
  if (removed.length !== 1 || added.length !== 1) return false;
  const r = removed[0] ?? "";
  const a = added[0] ?? "";
  if (!STRING_OR_NUM.test(r) || !STRING_OR_NUM.test(a)) return false;
  return !COARSE_CONSTANTS.has(a) || COARSE_CONSTANTS.has(r);
};

const computeSelectivity = (
  find: string,
  tokens: ReadonlyArray<string>
): number => {
  const distinct = new Set(tokens).size;
  const identCount = Arr.filter(tokens, (t) =>
    /^[A-Za-z_$][\w$]*$/u.test(t)
  ).length;
  const raw =
    tokens.length * 4 +
    distinct * 3 +
    identCount * 5 +
    Math.min(Str.trim(find).length, 80);
  return Math.min(raw, 250);
};

export const classifyPlantedFaultStrength = (
  fault: Pick<PlantedFault, "find" | "replace" | "expectCompileError">
): FaultStrengthProfile => {
  const findTokens = tokenize(fault.find);
  const replaceTokens = tokenize(fault.replace);
  const selectivity = computeSelectivity(fault.find, findTokens);
  const shared = tokenMultisetOverlap(findTokens, replaceTokens);
  const preservedRatioPct =
    findTokens.length === 0
      ? 0
      : Math.floor((shared * 100) / findTokens.length);

  let kind: FaultStrengthKind;
  let tier: number;

  if (fault.expectCompileError === true) {
    kind = "compile-error-only";
    tier = 0;
  } else if (
    CRASH_PATTERN.test(fault.replace) &&
    !CRASH_PATTERN.test(fault.find)
  ) {
    kind = "unconditional-crash";
    tier = 1;
  } else if (Str.trim(fault.replace) === "") {
    if (isNarrowClauseFragment(fault.find, findTokens)) {
      kind = "narrow-clause-deletion";
      tier = 4;
    } else {
      kind = "unconditional-deletion";
      tier = 2;
    }
  } else if (
    introducesCoarseConstantInSlot(
      findTokens,
      replaceTokens,
      fault.find,
      fault.replace
    )
  ) {
    kind = "coarse-constant";
    tier = 2;
  } else {
    const { removed, added } = diffTokens(findTokens, replaceTokens);
    const conditional = hasConditionalStructure(fault.find, findTokens);
    if (isBoundaryMutation(removed, added)) {
      kind = "boundary-operator";
      tier = 7;
    } else if (
      isSingleOperatorOrConjunctMutation(
        findTokens,
        replaceTokens,
        removed,
        added
      )
    ) {
      kind = "single-conjunct-or-guard";
      tier = 6;
    } else if (isTargetedLiteralSwap(removed, added)) {
      kind = "targeted-literal";
      tier = 5;
    } else if (conditional) {
      kind = "targeted-conditional";
      tier = 5;
    } else {
      kind = "targeted-expression";
      tier = 4;
    }
  }

  const preservedConjuncts = tier <= 2 ? 0 : countConjuncts(replaceTokens);
  const score =
    tier * 1000 +
    Math.min(selectivity, 250) +
    Math.min(preservedRatioPct, 100) * 2 +
    preservedConjuncts * 25;

  return {
    kind,
    tier,
    selectivity,
    preservedRatioPct,
    preservedConjuncts,
    score,
  };
};

export const computeFaultWaiverPin = (pin: {
  readonly suite: string;
  readonly file: string;
  readonly baseFind: string;
  readonly baseReplace: string;
  readonly baseExpectCompileError?: boolean;
  readonly headFind: string | null;
  readonly headReplace: string | null;
  readonly headExpectCompileError?: boolean | null;
}): H =>
  digestOf("fault-strength-waiver-pin/1", [
    pin.suite,
    pin.file,
    pin.baseFind,
    pin.baseReplace,
    pin.baseExpectCompileError ?? false,
    pin.headFind,
    pin.headReplace,
    pin.headFind === null ? null : (pin.headExpectCompileError ?? false),
  ]);

const findingKey = (f: FaultStrengthFinding): string =>
  canonicalJson([
    f.code,
    f.suite,
    f.file,
    f.baseFind,
    f.baseReplace,
    f.headFind,
    f.headReplace,
    f.strengthDelta,
    f.message,
  ]);

const sortedStrings = (xs: Iterable<string>): ReadonlyArray<string> =>
  Arr.sort(Arr.dedupe([...xs]), Order.String);

const buildVerdict = (input: {
  readonly baseFaultCount: number;
  readonly headFaultCount: number;
  readonly checkedSuites: ReadonlyArray<string>;
  readonly waivedFaultCount: number;
  readonly findings: ReadonlyArray<FaultStrengthFinding>;
}): FaultStrengthDiffVerdict => {
  const checkedSuites = sortedStrings(input.checkedSuites);
  const findings = kit.sortBy(input.findings, findingKey);
  const accepted = findings.length === 0;
  return {
    schemaVersion: FAULT_STRENGTH_DIFF_SCHEMA_VERSION,
    accepted,
    baseFaultCount: input.baseFaultCount,
    headFaultCount: input.headFaultCount,
    checkedSuites,
    waivedFaultCount: input.waivedFaultCount,
    findings,
    verdictDigest: digestOf("fault-strength-diff-verdict/1", [
      FAULT_STRENGTH_DIFF_SCHEMA_VERSION,
      accepted,
      input.baseFaultCount,
      input.headFaultCount,
      [...checkedSuites],
      input.waivedFaultCount,
      Arr.map(findings, (f) => [
        f.code,
        f.suite,
        f.file,
        f.baseFind,
        f.baseReplace,
        f.headFind,
        f.headReplace,
        f.strengthDelta,
        f.message,
      ]),
    ]),
  };
};

const refuse = (message: string): FaultStrengthDiffVerdict =>
  buildVerdict({
    baseFaultCount: 0,
    headFaultCount: 0,
    checkedSuites: [],
    waivedFaultCount: 0,
    findings: [
      {
        suite: "<input>",
        file: "<input>",
        baseFind: null,
        baseReplace: null,
        headFind: null,
        headReplace: null,
        strengthDelta: 0,
        code: "invalid-input",
        message,
      },
    ],
  });

const hasForbiddenKeyDeep = (value: unknown, depth = 0): string | undefined => {
  if (depth > 64 || value === null || typeof value !== "object")
    return undefined;
  if (Arr.isArray(value)) {
    for (const item of value) {
      const hit = hasForbiddenKeyDeep(item, depth + 1);
      if (hit !== undefined) return hit;
    }
    return undefined;
  }
  if (!Predicate.isObject(value)) return undefined;
  for (const [key, child] of Rec.toEntries(value)) {
    if (FORBIDDEN_KEYS.has(key)) return key;
    const hit = hasForbiddenKeyDeep(child, depth + 1);
    if (hit !== undefined) return hit;
  }
  return undefined;
};

interface IndexedFault {
  readonly suite: string;
  readonly fault: PlantedFault;
  readonly profile: FaultStrengthProfile;
}

const baseExactKey = (b: PlantedFault): string =>
  canonicalJson([b.file, b.find, b.replace, b.expectCompileError ?? false]);

const exactKey = (b: PlantedFault): string => {
  const base = baseExactKey(b);
  if (b.expectedInvariantId === undefined && b.expectedErrorCode === undefined)
    return base;
  return canonicalJson([
    base,
    b.expectedInvariantId ?? null,
    b.expectedErrorCode ?? null,
  ]);
};

const tripleKey = (b: PlantedFault): string =>
  canonicalJson([b.file, b.find, b.replace]);

const validateFaultEntry = (
  suite: string,
  side: "base" | "head",
  b: PlantedFault
): FaultStrengthFinding | undefined => {
  const mk = (message: string): FaultStrengthFinding => ({
    suite: suite || "<suite>",
    file: b.file || "<file>",
    baseFind: side === "base" ? b.find : null,
    baseReplace: side === "base" ? b.replace : null,
    headFind: side === "head" ? b.find : null,
    headReplace: side === "head" ? b.replace : null,
    strengthDelta: 0,
    code: "malformed-fault",
    message,
  });
  if (!isRepoFile(b.file))
    return mk(`Malformed ${side} fault file path: ${canonicalJson(b.file)}`);
  if (Str.trim(b.find) === "")
    return mk(`Malformed ${side} fault in ${b.file}: find is empty or blank`);
  if (b.find === b.replace || Str.trim(b.find) === Str.trim(b.replace))
    return mk(
      `Malformed ${side} fault in ${b.file}: find and replace are identical or whitespace-equivalent`
    );
  if (
    b.replace !== "" &&
    Str.trim(b.replace) === "" &&
    !Str.startsWith(b.replace)(b.find) &&
    !Str.endsWith(b.replace)(b.find)
  )
    return mk(
      `Malformed ${side} fault in ${b.file}: replace is whitespace-only without matching boundary delimiter in find`
    );
  return undefined;
};

const extractSuites = (
  manifest: FaultStrengthSpecsManifest,
  side: "base" | "head",
  findings: Array<FaultStrengthFinding>
): ReadonlyMap<string, ReadonlyArray<IndexedFault>> => {
  const suites = new Map<string, ReadonlyArray<IndexedFault>>();
  const groups = [
    ["mbt", manifest.mbt],
    ["security", manifest.security],
    ["proofs", manifest.proofs],
  ] as const;
  for (const [, group] of groups) {
    if (group === undefined) continue;
    for (const suite of sortedStrings(Rec.keys(group))) {
      const entry = group[suite];
      if (entry === undefined) continue;
      if (!isRepoFile(suite)) {
        findings.push({
          suite: suite || "<suite>",
          file: "<suite>",
          baseFind: null,
          baseReplace: null,
          headFind: null,
          headReplace: null,
          strengthDelta: 0,
          code: "malformed-fault",
          message: `Malformed ${side} suite path: ${canonicalJson(suite)}`,
        });
        continue;
      }
      if (suites.has(suite)) {
        findings.push({
          suite,
          file: "<suite>",
          baseFind: null,
          baseReplace: null,
          headFind: null,
          headReplace: null,
          strengthDelta: 0,
          code: "duplicate-fault",
          message: `Suite ${suite} is declared in multiple ${side} groups`,
        });
        continue;
      }
      if (entry.breaks.length === 0) {
        findings.push({
          suite,
          file: "<suite>",
          baseFind: null,
          baseReplace: null,
          headFind: null,
          headReplace: null,
          strengthDelta: 0,
          code: "malformed-fault",
          message: `Suite ${suite} in ${side} declares zero planted faults`,
        });
      }
      const indexed: Array<IndexedFault> = [];
      for (const b of entry.breaks) {
        const bad = validateFaultEntry(suite, side, b);
        if (bad !== undefined) findings.push(bad);
        let cached: FaultStrengthProfile | undefined;
        indexed.push({
          suite,
          fault: b,
          get profile() {
            cached ??= classifyPlantedFaultStrength(b);
            return cached;
          },
        });
      }
      suites.set(suite, indexed);
    }
  }
  return suites;
};

const SEMANTIC_IDENT = /^[A-Za-z_$][\w$]*$/u;
const BOILERPLATE_KEYWORDS = new Set([
  "if",
  "else",
  "return",
  "const",
  "let",
  "var",
  "fn",
  "function",
  "while",
  "for",
  "match",
  "switch",
  "case",
  "true",
  "false",
  "null",
  "undefined",
]);

const semanticTokens = (text: string): ReadonlyArray<string> =>
  Arr.filter(
    tokenize(text),
    (t) => SEMANTIC_IDENT.test(t) && !BOILERPLATE_KEYWORDS.has(t)
  );

const pairSimilarity = (a: IndexedFault, b: IndexedFault): number => {
  if (a.fault.find === b.fault.find) return 10_000;
  const aTrim = Str.trim(a.fault.find);
  const bTrim = Str.trim(b.fault.find);
  if (aTrim !== "" && bTrim !== "") {
    if (Str.includes(bTrim)(aTrim))
      return 6_000 + Math.floor((bTrim.length * 1000) / aTrim.length);
    if (Str.includes(aTrim)(bTrim))
      return 6_000 + Math.floor((aTrim.length * 1000) / bTrim.length);
  }
  const ta = semanticTokens(a.fault.find);
  const tb = semanticTokens(b.fault.find);
  const shared = tokenMultisetOverlap(ta, tb);
  if (shared === 0) return 0;
  const union = ta.length + tb.length - shared;
  if (union === 0) return 0;
  const jaccard = Math.floor((shared * 1000) / union);
  return jaccard >= 400 ? 2_000 + jaccard : 0;
};

interface ValidatedWaiver {
  readonly waiver: FaultStrengthWaiver;
  readonly key: string;
  used: boolean;
}

const waiverIdentityKey = (w: {
  readonly suite: string;
  readonly file: string;
  readonly baseFind: string;
  readonly baseReplace: string;
  readonly baseExpectCompileError?: boolean;
  readonly headFind: string | null;
  readonly headReplace: string | null;
  readonly headExpectCompileError?: boolean | null;
}): string =>
  canonicalJson([
    w.suite,
    w.file,
    w.baseFind,
    w.baseReplace,
    w.baseExpectCompileError ?? false,
    w.headFind,
    w.headReplace,
    w.headFind === null ? null : (w.headExpectCompileError ?? false),
  ]);

const isAsciiCtrl = Num.between({ minimum: 0x0000, maximum: 0x001f });
const isZeroWidth = Num.between({ minimum: 0x200b, maximum: 0x200f });
const isBidiCtrl = Num.between({ minimum: 0x202a, maximum: 0x202e });
const isInvisibleOp = Num.between({ minimum: 0x2060, maximum: 0x206f });

const hasInvisibleOrControl = (text: string): boolean => {
  for (let i = 0; i < text.length; i += 1) {
    const code = Option.getOrElse(Str.charCodeAt(i)(text), () => -1);
    if (
      isAsciiCtrl(code) ||
      code === 0x007f ||
      isZeroWidth(code) ||
      isBidiCtrl(code) ||
      isInvisibleOp(code) ||
      code === 0xfeff
    )
      return true;
  }
  return false;
};

const validateWaivers = (
  waivers: ReadonlyArray<FaultStrengthWaiver>,
  findings: Array<FaultStrengthFinding>
): ReadonlyMap<string, ValidatedWaiver> => {
  const out = new Map<string, ValidatedWaiver>();
  const shaRe = /^sha256:[0-9a-f]{64}$/u;
  const ordered = kit.sortBy(waivers, (w) =>
    canonicalJson([
      w.suite,
      w.file,
      w.baseFind,
      w.baseReplace,
      w.baseExpectCompileError ?? false,
      w.headFind,
      w.headReplace,
      w.headFind === null ? null : (w.headExpectCompileError ?? false),
      w.reason,
      w.signedOffBy,
      w.faultPinDigest,
    ])
  );
  for (const w of ordered) {
    const fail = (code: FaultStrengthViolationCode, message: string) =>
      findings.push({
        suite: w.suite || "<waiver>",
        file: w.file || "<waiver>",
        baseFind: w.baseFind,
        baseReplace: w.baseReplace,
        headFind: w.headFind,
        headReplace: w.headReplace,
        strengthDelta: 0,
        code,
        message,
      });
    if (!isRepoFile(w.suite) || !isRepoFile(w.file)) {
      fail(
        "invalid-waiver",
        "Waiver suite and file must be exact normalized repo paths without wildcards"
      );
      continue;
    }
    if (Str.trim(w.baseFind) === "") {
      fail("invalid-waiver", "Waiver baseFind must be non-blank");
      continue;
    }
    if ((w.headFind === null) !== (w.headReplace === null)) {
      fail(
        "invalid-waiver",
        "Waiver headFind and headReplace must either both be null (removal) or both be strings (modification)"
      );
      continue;
    }
    if (
      w.headFind === null &&
      w.headExpectCompileError !== undefined &&
      w.headExpectCompileError !== null
    ) {
      fail(
        "invalid-waiver",
        "Removal waiver must not specify a boolean headExpectCompileError"
      );
      continue;
    }
    if (w.headFind !== null && w.headExpectCompileError === null) {
      fail(
        "invalid-waiver",
        "Modification waiver must not set headExpectCompileError to null"
      );
      continue;
    }
    if (w.headFind !== null && Str.trim(w.headFind) === "") {
      fail("invalid-waiver", "Waiver headFind must be non-blank when set");
      continue;
    }
    if (
      hasInvisibleOrControl(w.reason) ||
      hasInvisibleOrControl(w.signedOffBy)
    ) {
      fail(
        "invalid-waiver",
        "Waiver reason and signedOffBy must not contain control or invisible formatting characters"
      );
      continue;
    }
    const reasonTrim = Str.trim(w.reason);
    if (reasonTrim.length < 8) {
      fail(
        "invalid-waiver",
        "Waiver reason must be non-blank and at least 8 characters after trimming"
      );
      continue;
    }
    const signerTrim = Str.trim(w.signedOffBy);
    if (
      signerTrim.length < 2 ||
      PLACEHOLDER_SIGNERS.has(Str.toLowerCase(signerTrim))
    ) {
      fail(
        "invalid-waiver",
        "Waiver signedOffBy must name a real non-placeholder approver"
      );
      continue;
    }
    if (w.reason !== reasonTrim || w.signedOffBy !== signerTrim) {
      fail(
        "invalid-waiver",
        "Waiver reason and signedOffBy must not contain leading or trailing whitespace padding"
      );
      continue;
    }
    if (!shaRe.test(w.faultPinDigest)) {
      fail(
        "forged-waiver",
        "Waiver faultPinDigest must be a valid sha256 digest"
      );
      continue;
    }
    const expectedPin = computeFaultWaiverPin(w);
    if (w.faultPinDigest !== expectedPin) {
      fail(
        "forged-waiver",
        `Waiver faultPinDigest mismatch: expected ${expectedPin}`
      );
      continue;
    }
    const key = waiverIdentityKey(w);
    if (out.has(key)) {
      fail("duplicate-waiver", "Duplicate waiver for the same pinned fault");
      continue;
    }
    out.set(key, { waiver: w, key, used: false });
  }
  return out;
};

const isSelectivityWeakened = (
  base: IndexedFault,
  head: IndexedFault
): boolean => {
  if (base.fault.find === head.fault.find) return false;
  const baseTrim = Str.trim(base.fault.find);
  const headTrim = Str.trim(head.fault.find);
  if (Str.includes(headTrim)(baseTrim) && headTrim.length < baseTrim.length)
    return true;
  return head.profile.selectivity < base.profile.selectivity;
};

const isStrengthWeakened = (
  base: IndexedFault,
  head: IndexedFault
): boolean => {
  if (
    base.fault.expectedInvariantId !== undefined &&
    head.fault.expectedInvariantId !== base.fault.expectedInvariantId
  )
    return true;
  if (
    base.fault.expectedErrorCode !== undefined &&
    head.fault.expectedErrorCode !== base.fault.expectedErrorCode
  )
    return true;
  if (head.profile.tier < base.profile.tier) return true;
  if (
    base.fault.find === head.fault.find &&
    (head.profile.score < base.profile.score ||
      (base.profile.preservedConjuncts > 0 &&
        head.profile.preservedConjuncts < base.profile.preservedConjuncts &&
        head.profile.tier <= base.profile.tier))
  )
    return true;
  if (
    head.profile.tier <= base.profile.tier &&
    head.profile.preservedRatioPct + 15 < base.profile.preservedRatioPct &&
    !isSelectivityWeakened(base, head)
  )
    return true;
  return false;
};

const checkDuplicateTriples = (
  suites: ReadonlyMap<string, ReadonlyArray<IndexedFault>>,
  side: "base" | "head",
  findings: Array<FaultStrengthFinding>
): void => {
  const seenTriples = new Map<string, string>();
  for (const suite of sortedStrings(suites.keys())) {
    const faults = suites.get(suite) ?? [];
    for (const entry of faults) {
      const tk = tripleKey(entry.fault);
      const prevSuite = seenTriples.get(tk);
      if (prevSuite !== undefined) {
        findings.push({
          suite,
          file: entry.fault.file || "<file>",
          baseFind: side === "base" ? entry.fault.find : null,
          baseReplace: side === "base" ? entry.fault.replace : null,
          headFind: side === "head" ? entry.fault.find : null,
          headReplace: side === "head" ? entry.fault.replace : null,
          strengthDelta: 0,
          code: "duplicate-fault",
          message: `Duplicate ${side} planted fault triple in ${suite} (already declared in ${prevSuite})`,
        });
      } else seenTriples.set(tk, suite);
    }
  }
};

const evaluateDecodedFaultStrengthDiff = (
  input: FaultStrengthDiffInput
): FaultStrengthDiffVerdict => {
  const findings: Array<FaultStrengthFinding> = [];

  const baseSuites = extractSuites(input.baseSpecs, "base", findings);
  const headSuites = extractSuites(input.headSpecs, "head", findings);
  const validatedWaivers = validateWaivers(input.waivers ?? [], findings);

  let baseFaultCount = 0;
  for (const faults of baseSuites.values()) baseFaultCount += faults.length;
  let headFaultCount = 0;
  for (const faults of headSuites.values()) headFaultCount += faults.length;

  if (baseFaultCount === 0)
    findings.push({
      suite: "<base>",
      file: "<base>",
      baseFind: null,
      baseReplace: null,
      headFind: null,
      headReplace: null,
      strengthDelta: 0,
      code: "vacuous-baseline",
      message: "Base specs manifest declares zero planted faults",
    });

  if (headFaultCount === 0)
    findings.push({
      suite: "<head>",
      file: "<head>",
      baseFind: null,
      baseReplace: null,
      headFind: null,
      headReplace: null,
      strengthDelta: -baseFaultCount,
      code: "vacuous-head",
      message: "Head specs manifest declares zero planted faults",
    });

  checkDuplicateTriples(baseSuites, "base", findings);
  checkDuplicateTriples(headSuites, "head", findings);

  let waivedFaultCount = 0;
  const tryConsumeWaiver = (pin: {
    readonly suite: string;
    readonly file: string;
    readonly baseFind: string;
    readonly baseReplace: string;
    readonly baseExpectCompileError: boolean;
    readonly headFind: string | null;
    readonly headReplace: string | null;
    readonly headExpectCompileError: boolean | null;
  }): boolean => {
    const hit = validatedWaivers.get(waiverIdentityKey(pin));
    if (hit === undefined || hit.used) return false;
    hit.used = true;
    waivedFaultCount += 1;
    return true;
  };

  for (const suite of sortedStrings(baseSuites.keys())) {
    const baseFaults = baseSuites.get(suite) ?? [];
    const headFaults = headSuites.get(suite);
    if (headFaults === undefined) {
      let unwaivedInSuite = 0;
      for (const b of baseFaults) {
        const waived = tryConsumeWaiver({
          suite,
          file: b.fault.file,
          baseFind: b.fault.find,
          baseReplace: b.fault.replace,
          baseExpectCompileError: b.fault.expectCompileError ?? false,
          headFind: null,
          headReplace: null,
          headExpectCompileError: null,
        });
        if (!waived) {
          unwaivedInSuite += 1;
          findings.push({
            suite,
            file: b.fault.file || "<file>",
            baseFind: b.fault.find,
            baseReplace: b.fault.replace,
            headFind: null,
            headReplace: null,
            strengthDelta: -b.profile.score,
            code: "fault-removed",
            message: `Baseline planted fault in removed suite ${suite} was deleted without signed-off waiver`,
          });
        }
      }
      if (unwaivedInSuite > 0 || baseFaults.length === 0) {
        const firstFile = baseFaults[0]?.fault.file ?? "";
        findings.push({
          suite,
          file: firstFile !== "" ? firstFile : "<suite>",
          baseFind: null,
          baseReplace: null,
          headFind: null,
          headReplace: null,
          strengthDelta: -baseFaults.length,
          code: "suite-removed",
          message: `Baseline suite ${suite} was removed without waiving all planted faults`,
        });
      }
      continue;
    }

    const baseByFile = new Map<string, Array<IndexedFault>>();
    const headByFile = new Map<string, Array<IndexedFault>>();
    for (const b of baseFaults) {
      const list = baseByFile.get(b.fault.file) ?? [];
      list.push(b);
      baseByFile.set(b.fault.file, list);
    }
    for (const h of headFaults) {
      const list = headByFile.get(h.fault.file) ?? [];
      list.push(h);
      headByFile.set(h.fault.file, list);
    }

    for (const file of sortedStrings(baseByFile.keys())) {
      const baseList = kit.sortBy(baseByFile.get(file) ?? [], (x) =>
        exactKey(x.fault)
      );
      const headList = kit.sortBy(headByFile.get(file) ?? [], (x) =>
        exactKey(x.fault)
      );

      const headUsed = new Set<number>();
      const baseMatched = new Set<number>();
      const headByExact = new Map<string, Array<number>>();
      for (let hi = 0; hi < headList.length; hi += 1) {
        const h = headList[hi];
        if (h === undefined) continue;
        const hk = exactKey(h.fault);
        const bucket = headByExact.get(hk);
        if (bucket === undefined) headByExact.set(hk, [hi]);
        else bucket.push(hi);
      }

      for (let bi = 0; bi < baseList.length; bi += 1) {
        const b = baseList[bi];
        if (b === undefined) continue;
        const bucket = headByExact.get(exactKey(b.fault));
        const hi = bucket?.shift();
        if (hi !== undefined) {
          baseMatched.add(bi);
          headUsed.add(hi);
        }
      }

      if (baseMatched.size === baseList.length) continue;

      interface PairCandidate {
        readonly bi: number;
        readonly hi: number;
        readonly sim: number;
      }
      const candidates: Array<PairCandidate> = [];
      for (let bi = 0; bi < baseList.length; bi += 1) {
        if (baseMatched.has(bi)) continue;
        const b = baseList[bi];
        if (b === undefined) continue;
        for (let hi = 0; hi < headList.length; hi += 1) {
          if (headUsed.has(hi)) continue;
          const h = headList[hi];
          if (h === undefined) continue;
          const sim = pairSimilarity(b, h);
          if (sim > 0) candidates.push({ bi, hi, sim });
        }
      }

      const orderedCandidates = Arr.sort(
        candidates,
        Order.make<PairCandidate>((x, y) => {
          if (x.sim !== y.sim) return x.sim > y.sim ? -1 : 1;
          if (x.bi !== y.bi) return x.bi < y.bi ? -1 : 1;
          if (x.hi !== y.hi) return x.hi < y.hi ? -1 : 1;
          return 0;
        })
      );

      const paired = new Map<number, number>();
      for (const c of orderedCandidates) {
        if (baseMatched.has(c.bi) || headUsed.has(c.hi)) continue;
        baseMatched.add(c.bi);
        headUsed.add(c.hi);
        paired.set(c.bi, c.hi);
      }

      for (const [bi, hi] of paired) {
        const b = baseList[bi];
        const h = headList[hi];
        if (b === undefined || h === undefined) continue;
        const strengthDelta = h.profile.score - b.profile.score;
        const weakened = isStrengthWeakened(b, h);
        const selWeakened = isSelectivityWeakened(b, h);
        const findChanged = b.fault.find !== h.fault.find;
        if (!weakened && !selWeakened && !findChanged) continue;
        const waived =
          tryConsumeWaiver({
            suite,
            file,
            baseFind: b.fault.find,
            baseReplace: b.fault.replace,
            baseExpectCompileError: b.fault.expectCompileError ?? false,
            headFind: h.fault.find,
            headReplace: h.fault.replace,
            headExpectCompileError: h.fault.expectCompileError ?? false,
          }) ||
          (findChanged &&
            tryConsumeWaiver({
              suite,
              file,
              baseFind: b.fault.find,
              baseReplace: b.fault.replace,
              baseExpectCompileError: b.fault.expectCompileError ?? false,
              headFind: null,
              headReplace: null,
              headExpectCompileError: null,
            }));
        if (waived) continue;
        if (weakened) {
          findings.push({
            suite,
            file,
            baseFind: b.fault.find,
            baseReplace: b.fault.replace,
            headFind: h.fault.find,
            headReplace: h.fault.replace,
            strengthDelta:
              strengthDelta < 0
                ? strengthDelta
                : -Math.max(1, b.profile.score - h.profile.score),
            code: "fault-weakened",
            message: `Planted fault weakened from ${b.profile.kind} (tier ${String(b.profile.tier)}) to ${h.profile.kind} (tier ${String(h.profile.tier)}) without signed-off waiver`,
          });
        } else if (selWeakened) {
          const selDelta = h.profile.selectivity - b.profile.selectivity;
          findings.push({
            suite,
            file,
            baseFind: b.fault.find,
            baseReplace: b.fault.replace,
            headFind: h.fault.find,
            headReplace: h.fault.replace,
            strengthDelta: selDelta < 0 ? selDelta : -1,
            code: "find-selectivity-weakened",
            message: `Planted fault find selectivity weakened (${String(b.profile.selectivity)} -> ${String(h.profile.selectivity)}) without signed-off waiver`,
          });
        } else {
          findings.push({
            suite,
            file,
            baseFind: b.fault.find,
            baseReplace: b.fault.replace,
            headFind: h.fault.find,
            headReplace: h.fault.replace,
            strengthDelta: -b.profile.score,
            code: "fault-removed",
            message: `Baseline planted fault target find in ${file} was replaced with a different find expression without signed-off waiver`,
          });
        }
      }

      for (let bi = 0; bi < baseList.length; bi += 1) {
        if (baseMatched.has(bi)) continue;
        const b = baseList[bi];
        if (b === undefined) continue;
        const waived = tryConsumeWaiver({
          suite,
          file,
          baseFind: b.fault.find,
          baseReplace: b.fault.replace,
          baseExpectCompileError: b.fault.expectCompileError ?? false,
          headFind: null,
          headReplace: null,
          headExpectCompileError: null,
        });
        if (waived) continue;
        const collapsedInto = Arr.findFirst(
          headList,
          (h) => pairSimilarity(b, h) > 0
        );
        if (collapsedInto._tag === "Some") {
          findings.push({
            suite,
            file,
            baseFind: b.fault.find,
            baseReplace: b.fault.replace,
            headFind: collapsedInto.value.fault.find,
            headReplace: collapsedInto.value.fault.replace,
            strengthDelta: -b.profile.score,
            code: "fault-collapsed",
            message: `Baseline planted fault in ${file} was collapsed without signed-off waiver`,
          });
        } else {
          findings.push({
            suite,
            file,
            baseFind: b.fault.find,
            baseReplace: b.fault.replace,
            headFind: null,
            headReplace: null,
            strengthDelta: -b.profile.score,
            code: "fault-removed",
            message: `Baseline planted fault in ${file} was removed without signed-off waiver`,
          });
        }
      }
    }
  }

  for (const v of validatedWaivers.values()) {
    if (v.used) continue;
    findings.push({
      suite: v.waiver.suite,
      file: v.waiver.file,
      baseFind: v.waiver.baseFind,
      baseReplace: v.waiver.baseReplace,
      headFind: v.waiver.headFind,
      headReplace: v.waiver.headReplace,
      strengthDelta: 0,
      code: "stale-waiver",
      message: "Signed-off waiver matches no removed or weakened planted fault",
    });
  }

  return buildVerdict({
    baseFaultCount,
    headFaultCount,
    checkedSuites: [...baseSuites.keys(), ...headSuites.keys()],
    waivedFaultCount,
    findings,
  });
};

const decodeDiffInput = S.decodeResult(FaultStrengthDiffInput);
const decodeUnknownDiffInput = S.decodeUnknownResult(FaultStrengthDiffInput);
const decodeUnknownSpecsManifest = S.decodeUnknownResult(
  FaultStrengthSpecsManifest
);
const decodeWaivers = S.decodeResult(S.Array(FaultStrengthWaiver));

export const evaluateFaultStrengthDiff = (
  raw: FaultStrengthDiffInput
): FaultStrengthDiffVerdict => {
  const forbidden = hasForbiddenKeyDeep(raw);
  if (forbidden !== undefined)
    return refuse(`Disallowed prototype key in input: ${forbidden}`);
  const decoded = decodeDiffInput(raw, strict);
  if (Result.isFailure(decoded)) return refuse(decoded.failure.message);
  return evaluateDecodedFaultStrengthDiff(decoded.success);
};

export const decodeFaultStrengthSpecsJson = (
  raw: string
): Result.Result<FaultStrengthSpecsManifest, string> => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  const forbidden = hasForbiddenKeyDeep(parsed.success);
  if (forbidden !== undefined)
    return Result.fail(`Disallowed prototype key in specs JSON: ${forbidden}`);
  const decoded = decodeUnknownSpecsManifest(parsed.success, strict);
  return Result.isFailure(decoded)
    ? Result.fail(`Invalid specs manifest JSON: ${decoded.failure.message}`)
    : Result.succeed(decoded.success);
};

export const evaluateFaultStrengthDiffJson = (
  raw: string
): FaultStrengthDiffVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return refuse(parsed.failure.message);
  const forbidden = hasForbiddenKeyDeep(parsed.success);
  if (forbidden !== undefined)
    return refuse(`Disallowed prototype key in input JSON: ${forbidden}`);
  const decoded = decodeUnknownDiffInput(parsed.success, strict);
  return Result.isFailure(decoded)
    ? refuse(`Invalid fault-strength-diff input: ${decoded.failure.message}`)
    : evaluateDecodedFaultStrengthDiff(decoded.success);
};

export const evaluateFaultStrengthDiffSpecsJson = (input: {
  readonly baseSpecsJson: string;
  readonly headSpecsJson: string;
  readonly waivers?: ReadonlyArray<FaultStrengthWaiver>;
}): FaultStrengthDiffVerdict => {
  const base = decodeFaultStrengthSpecsJson(input.baseSpecsJson);
  if (Result.isFailure(base)) return refuse(`baseSpecsJson: ${base.failure}`);
  const head = decodeFaultStrengthSpecsJson(input.headSpecsJson);
  if (Result.isFailure(head)) return refuse(`headSpecsJson: ${head.failure}`);
  if (input.waivers !== undefined) {
    const forbidden = hasForbiddenKeyDeep(input.waivers);
    if (forbidden !== undefined)
      return refuse(`Disallowed prototype key in input: ${forbidden}`);
    const decodedWaivers = decodeWaivers(input.waivers, strict);
    if (Result.isFailure(decodedWaivers))
      return refuse(decodedWaivers.failure.message);
    return evaluateDecodedFaultStrengthDiff({
      schemaVersion: FAULT_STRENGTH_DIFF_SCHEMA_VERSION,
      baseSpecs: base.success,
      headSpecs: head.success,
      waivers: decodedWaivers.success,
    });
  }
  return evaluateDecodedFaultStrengthDiff({
    schemaVersion: FAULT_STRENGTH_DIFF_SCHEMA_VERSION,
    baseSpecs: base.success,
    headSpecs: head.success,
  });
};

export const FaultStrengthRepoFile = RepoFile;
export const FaultStrengthNonBlankText = NonBlankText;
