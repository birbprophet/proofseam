import * as A from "effect/Array";

import { rustStdExprOps } from "./rust-std-analyze-expr.ts";
import { rustStdScopeUtils } from "./rust-std-analyze-scope-utils.ts";
import {
  type RustPathHit,
  rustStdConst,
  type RustStdFinding,
  type RustToken,
  type ScopeTable,
  type UseContext,
} from "./rust-std-analyze-types.ts";

const { FLOAT_HAZARD_CONSTS, SERIALIZE_FNS } = rustStdConst;
const {
  findMatchingClose,
  hasHashField,
  hasWildcard,
  isHashVar,
  scopeCtx,
} = rustStdScopeUtils;
const {
  isDefiniteNonFloatExpr,
  isDirectHashAnnotatedLet,
  isFloatZeroLiteral,
  isHashTypePath,
  readPathAt,
  resolvePath,
  splitTopLevelCommas,
} = rustStdExprOps;

type RecordFn = (finding: RustStdFinding) => void;

const scanSerializeStructBody = (
  tokens: ReadonlyArray<RustToken>,
  attrEnd: number,
  scopes: ScopeTable,
  filename: string,
  record: RecordFn
): void => {
  let cursor = attrEnd + 1;
  while (
    cursor < tokens.length &&
    tokens[cursor]?.kind === "punct" &&
    tokens[cursor]?.text === "#"
  ) {
    const nextAttrEnd = findMatchingClose(tokens, cursor + 1, "[", "]");
    if (nextAttrEnd < 0) break;
    cursor = nextAttrEnd + 1;
  }
  while (
    cursor < tokens.length &&
    tokens[cursor]?.kind === "ident" &&
    tokens[cursor]?.text !== "struct" &&
    tokens[cursor]?.text !== "enum" &&
    tokens[cursor]?.text !== "fn"
  ) {
    if (
      tokens[cursor]?.text === "pub" &&
      tokens[cursor + 1]?.kind === "punct" &&
      tokens[cursor + 1]?.text === "("
    ) {
      const pEnd = findMatchingClose(tokens, cursor + 1, "(", ")");
      cursor = pEnd >= 0 ? pEnd + 1 : cursor + 1;
    } else cursor += 1;
  }
  if (
    tokens[cursor]?.kind === "ident" &&
    (tokens[cursor]?.text === "struct" || tokens[cursor]?.text === "enum")
  ) {
    let openBrace = cursor + 1;
    while (
      openBrace < tokens.length &&
      !(
        tokens[openBrace]?.kind === "punct" && tokens[openBrace]?.text === "{"
      ) &&
      !(tokens[openBrace]?.kind === "punct" && tokens[openBrace]?.text === ";")
    ) {
      openBrace += 1;
    }
    if (tokens[openBrace]?.text === "{") {
      const closeBrace = findMatchingClose(tokens, openBrace, "{", "}");
      if (closeBrace > openBrace) {
        for (let f = openBrace + 1; f < closeBrace; f += 1) {
          if (tokens[f]?.kind !== "ident") continue;
          const fp = readPathAt(tokens, f);
          if (fp === undefined) continue;
          const fCtx = scopeCtx(scopes, f);
          const resolved = resolvePath(fp.segments, fCtx);
          if (isHashTypePath(resolved, fCtx)) {
            record({
              kind: "hashmap-nondeterminism",
              code: "PROOFSEAM_NONDETERMINISM",
              file: filename,
              line: fp.line,
              column: fp.column,
              symbol: `Serialize:${resolved[resolved.length - 1] ?? "HashMap"}`,
              message: `[rust:hashmap-nondeterminism] Serializing ${resolved[resolved.length - 1] ?? "HashMap"} emits keys in nondeterministic RandomState order; use BTreeMap/BTreeSet`,
            });
            f = fp.end;
          }
        }
      }
    }
  }
};

const checkForInHash = (
  tokens: ReadonlyArray<RustToken>,
  i: number,
  tok: RustToken,
  ctx: UseContext,
  filename: string,
  record: RecordFn
): void => {
  if (tokens[i + 1]?.kind === "punct" && tokens[i + 1]?.text === "<") return;
  let inIdx = i + 1;
  while (
    inIdx < tokens.length &&
    !(tokens[inIdx]?.kind === "ident" && tokens[inIdx]?.text === "in") &&
    !(
      tokens[inIdx]?.kind === "punct" &&
      (tokens[inIdx]?.text === "{" || tokens[inIdx]?.text === ";")
    )
  ) {
    inIdx += 1;
  }
  if (tokens[inIdx]?.kind === "ident" && tokens[inIdx]?.text === "in") {
    let targetIdx = inIdx + 1;
    while (
      targetIdx < tokens.length &&
      ((tokens[targetIdx]?.kind === "punct" &&
        (tokens[targetIdx]?.text === "&" || tokens[targetIdx]?.text === "*")) ||
        (tokens[targetIdx]?.kind === "ident" &&
          tokens[targetIdx]?.text === "mut"))
    ) {
      targetIdx += 1;
    }
    const t0 = tokens[targetIdx];
    let matchedName: string | undefined;
    if (t0?.kind === "ident" && isHashVar(ctx, t0.text)) {
      matchedName = t0.text;
    } else if (
      t0?.kind === "ident" &&
      tokens[targetIdx + 1]?.kind === "punct" &&
      tokens[targetIdx + 1]?.text === "." &&
      tokens[targetIdx + 2]?.kind === "ident" &&
      hasHashField(ctx, tokens[targetIdx + 2]?.text ?? "")
    ) {
      matchedName = `${t0.text}.${tokens[targetIdx + 2]?.text ?? ""}`;
    }
    if (matchedName !== undefined) {
      record({
        kind: "hashmap-nondeterminism",
        code: "PROOFSEAM_NONDETERMINISM",
        file: filename,
        line: tok.line,
        column: tok.column,
        symbol: `for-in:${matchedName}`,
        message: `[rust:hashmap-nondeterminism] Direct iteration over HashMap/HashSet ${matchedName} has nondeterministic RandomState order; use BTreeMap/BTreeSet or sort keys`,
      });
    }
  }
};

const checkCollectHash = (
  tokens: ReadonlyArray<RustToken>,
  i: number,
  tok: RustToken,
  ctx: UseContext,
  filename: string,
  record: RecordFn
): void => {
  if (
    tokens[i + 2]?.kind === "punct" &&
    tokens[i + 2]?.text === "::" &&
    tokens[i + 3]?.kind === "punct" &&
    tokens[i + 3]?.text === "<"
  ) {
    const tp = readPathAt(tokens, i + 4);
    if (tp !== undefined) {
      const resolved = resolvePath(tp.segments, ctx);
      if (isHashTypePath(resolved, ctx)) {
        const container = resolved[resolved.length - 1] ?? "HashMap";
        record({
          kind: "hashmap-nondeterminism",
          code: "PROOFSEAM_NONDETERMINISM",
          file: filename,
          line: tokens[i + 1]?.line ?? tok.line,
          column: tokens[i + 1]?.column ?? tok.column,
          symbol: `collect::<${container}>`,
          message: `[rust:hashmap-nondeterminism] Collecting into ${container} uses nondeterministic RandomState hashing; use BTreeMap/BTreeSet`,
        });
      }
    }
  } else if (tokens[i + 2]?.kind === "punct" && tokens[i + 2]?.text === "(") {
    const nm = isDirectHashAnnotatedLet(tokens, i, ctx);
    if (nm !== undefined) {
      record({
        kind: "hashmap-nondeterminism",
        code: "PROOFSEAM_NONDETERMINISM",
        file: filename,
        line: tokens[i + 1]?.line ?? tok.line,
        column: tokens[i + 1]?.column ?? tok.column,
        symbol: `collect:${nm}`,
        message: `[rust:hashmap-nondeterminism] Collecting into HashMap/HashSet ${nm} uses nondeterministic RandomState hashing; use BTreeMap/BTreeSet`,
      });
    }
  }
};

const checkDivByFloatZero = (
  tokens: ReadonlyArray<RustToken>,
  i: number,
  tok: RustToken,
  filename: string,
  record: RecordFn
): void => {
  const next = tokens[i + 1];
  const zeroTok =
    next?.kind === "punct" && next.text === "-" ? tokens[i + 2] : next;
  if (zeroTok !== undefined && isFloatZeroLiteral(zeroTok)) {
    record({
      kind: "float-equality-or-nan",
      code: "PROOFSEAM_UNSAFE_CODE",
      file: filename,
      line: tok.line,
      column: tok.column,
      symbol: "div-by-float-zero",
      message: `[rust:float-equality-or-nan] Division by float zero literal produces NaN or INFINITY`,
    });
  }
};

const checkQualifiedPartialCmp = (
  tokens: ReadonlyArray<RustToken>,
  pathHit: RustPathHit,
  last: string,
  prevSeg: string | undefined,
  nextTok: RustToken | undefined,
  ctx: UseContext,
  filename: string,
  record: RecordFn
): void => {
  if (
    last === "partial_cmp" &&
    (prevSeg === "PartialOrd" || prevSeg === "f64" || prevSeg === "f32") &&
    nextTok?.kind === "punct" &&
    nextTok.text === "("
  ) {
    const closeArgs = findMatchingClose(tokens, pathHit.end + 1, "(", ")");
    if (
      closeArgs > pathHit.end + 1 &&
      tokens[closeArgs + 1]?.kind === "punct" &&
      tokens[closeArgs + 1]?.text === "." &&
      tokens[closeArgs + 2]?.kind === "ident" &&
      (tokens[closeArgs + 2]?.text === "unwrap" ||
        tokens[closeArgs + 2]?.text === "expect") &&
      tokens[closeArgs + 3]?.kind === "punct" &&
      tokens[closeArgs + 3]?.text === "("
    ) {
      const args = splitTopLevelCommas(
        tokens.slice(pathHit.end + 2, closeArgs)
      );
      const isKnownNonFloatCall =
        prevSeg === "PartialOrd" &&
        args.length > 0 &&
        A.every(args, (arg) => isDefiniteNonFloatExpr(arg, ctx, true));
      if (!isKnownNonFloatCall) {
        const unwrapName = tokens[closeArgs + 2]?.text ?? "unwrap";
        record({
          kind: "float-equality-or-nan",
          code: "PROOFSEAM_UNSAFE_CODE",
          file: filename,
          line: pathHit.line,
          column: pathHit.column,
          symbol: `${prevSeg}::partial_cmp.${unwrapName}`,
          message: `[rust:float-equality-or-nan] ${prevSeg}::partial_cmp(...).${unwrapName}() panics on NaN; use total_cmp`,
        });
      }
    }
  }
};

const checkWildcardFloatConst = (
  resolved: ReadonlyArray<string>,
  last: string,
  ctx: UseContext,
  pathHit: RustPathHit,
  filename: string,
  record: RecordFn
): void => {
  if (
    resolved.length === 1 &&
    FLOAT_HAZARD_CONSTS.has(last) &&
    (hasWildcard(ctx, "std::f64") ||
      hasWildcard(ctx, "std::f32") ||
      hasWildcard(ctx, "core::f64") ||
      hasWildcard(ctx, "core::f32"))
  ) {
    record({
      kind: "float-equality-or-nan",
      code: "PROOFSEAM_UNSAFE_CODE",
      file: filename,
      line: pathHit.line,
      column: pathHit.column,
      symbol: last,
      message: `[rust:float-equality-or-nan] Unguarded floating-point ${last} constant propagates non-finite values`,
    });
  }
};

const checkDefaultRandomStateAndSerialize = (
  tokens: ReadonlyArray<RustToken>,
  i: number,
  pathHit: RustPathHit,
  joined: string,
  last: string,
  prevSeg: string | undefined,
  nextTok: RustToken | undefined,
  ctx: UseContext,
  filename: string,
  record: RecordFn
): void => {
  if (prevSeg === "Default" && last === "default") {
    const nm = isDirectHashAnnotatedLet(tokens, i, ctx);
    if (nm !== undefined) {
      record({
        kind: "hashmap-nondeterminism",
        code: "PROOFSEAM_NONDETERMINISM",
        file: filename,
        line: pathHit.line,
        column: pathHit.column,
        symbol: `Default::default:${nm}`,
        message: `[rust:hashmap-nondeterminism] Default-initializing HashMap/HashSet ${nm} uses nondeterministic RandomState hashing; use BTreeMap/BTreeSet`,
      });
    }
  }
  if (prevSeg === "RandomState" && (last === "new" || last === "default")) {
    record({
      kind: "hashmap-nondeterminism",
      code: "PROOFSEAM_NONDETERMINISM",
      file: filename,
      line: pathHit.line,
      column: pathHit.column,
      symbol: `RandomState::${last}`,
      message: `[rust:hashmap-nondeterminism] RandomState::${last} seeds hashing with OS randomness; use a deterministic hasher or BTreeMap/BTreeSet`,
    });
  }
  if (
    SERIALIZE_FNS.has(last) &&
    nextTok?.kind === "punct" &&
    nextTok.text === "("
  ) {
    const closeArgs = findMatchingClose(tokens, pathHit.end + 1, "(", ")");
    if (closeArgs > pathHit.end + 1) {
      for (let a = pathHit.end + 2; a < closeArgs; a += 1) {
        const at = tokens[a];
        if (at?.kind === "ident" && isHashVar(ctx, at.text)) {
          record({
            kind: "hashmap-nondeterminism",
            code: "PROOFSEAM_NONDETERMINISM",
            file: filename,
            line: pathHit.line,
            column: pathHit.column,
            symbol: `${joined}(${at.text})`,
            message: `[rust:hashmap-nondeterminism] Serializing HashMap/HashSet ${at.text} via ${joined} emits nondeterministic key order; use BTreeMap/BTreeSet`,
          });
          break;
        }
      }
    }
  }
};

const classifyWallClockAndOsRng = (
  resolved: ReadonlyArray<string>,
  last: string,
  prevSeg: string | undefined,
  prev: RustToken | undefined,
  nextTok: RustToken | undefined,
  isCallOrPath: boolean,
  ctx: UseContext
): { readonly isWallClock: boolean; readonly isOsRng: boolean } => {
  const isTypeAnnotation =
    prev?.kind === "punct" && (prev.text === "->" || prev.text === ":");
  const isWallClock =
    (last === "SystemTime" &&
      !isTypeAnnotation &&
      (resolved.length === 1 || prevSeg === "time")) ||
    (prevSeg === "SystemTime" &&
      last !== "UNIX_EPOCH" &&
      (resolved.length === 2 || resolved[resolved.length - 3] === "time")) ||
    (last === "Instant" && (resolved.length === 1 || prevSeg === "time")) ||
    (prevSeg === "Instant" &&
      (resolved.length === 2 || resolved[resolved.length - 3] === "time"));

  const isOsRng =
    (last === "thread_rng" && isCallOrPath) ||
    last === "ThreadRng" ||
    last === "OsRng" ||
    prevSeg === "OsRng" ||
    last === "from_entropy" ||
    last === "from_os_rng" ||
    last === "try_from_os_rng" ||
    (prevSeg === "rand" &&
      isCallOrPath &&
      (last === "rng" ||
        last === "random" ||
        last === "random_bool" ||
        last === "random_range" ||
        last === "random_iter")) ||
    (resolved.length === 1 &&
      (last === "rng" ||
        last === "random" ||
        last === "random_bool" ||
        last === "random_range" ||
        last === "random_iter") &&
      hasWildcard(ctx, "rand") &&
      nextTok?.kind === "punct" &&
      (nextTok.text === "(" || nextTok.text === "::")) ||
    (prevSeg === "getrandom" && isCallOrPath) ||
    (last === "getrandom" &&
      nextTok?.kind === "punct" &&
      (nextTok.text === "(" || nextTok.text === "::"));

  return { isWallClock, isOsRng };
};

export const rustStdPassOps = {
  checkCollectHash,
  checkDefaultRandomStateAndSerialize,
  checkDivByFloatZero,
  checkForInHash,
  checkQualifiedPartialCmp,
  checkWildcardFloatConst,
  classifyWallClockAndOsRng,
  scanSerializeStructBody,
};
