import { rustStdExprOps } from "./rust-std-analyze-expr.ts";
import { rustStdScopeUtils } from "./rust-std-analyze-scope-utils.ts";
import type {
  RustPathHit,
  RustStdFinding,
  RustToken,
  UseContext,
} from "./rust-std-analyze-types.ts";

const { findMatchingClose } = rustStdScopeUtils;
const { extractLhsOperand, isDefiniteNonFloatExpr } = rustStdExprOps;

type RecordFn = (finding: RustStdFinding) => void;

const recordStaticMut = (
  tokens: ReadonlyArray<RustToken>,
  i: number,
  tok: RustToken,
  filename: string,
  record: RecordFn
): void => {
  const name =
    tokens[i + 2]?.kind === "ident" ? tokens[i + 2]?.text : "static mut";
  record({
    kind: "global-mutable-state",
    code: "PROOFSEAM_UNSAFE_CODE",
    file: filename,
    line: tok.line,
    column: tok.column,
    symbol: `static mut ${name}`,
    message: `[rust:global-mutable-state] Mutable global static mut ${name} introduces cross-module shared mutable state`,
  });
};

const recordStaticInteriorMut = (
  tok: RustToken,
  name: string,
  filename: string,
  record: RecordFn
): void => {
  record({
    kind: "global-mutable-state",
    code: "PROOFSEAM_UNSAFE_CODE",
    file: filename,
    line: tok.line,
    column: tok.column,
    symbol: `static ${name}`,
    message: `[rust:global-mutable-state] Global static ${name} wraps interior mutable state (Mutex/RwLock/RefCell/Atomic*)`,
  });
};

const recordMacroStaticMut = (
  tokens: ReadonlyArray<RustToken>,
  k: number,
  tok: RustToken,
  filename: string,
  record: RecordFn
): void => {
  const nm = tokens[k + 2]?.kind === "ident" ? tokens[k + 2]?.text : "mut";
  record({
    kind: "global-mutable-state",
    code: "PROOFSEAM_UNSAFE_CODE",
    file: filename,
    line: tokens[k]?.line ?? tok.line,
    column: tokens[k]?.column ?? tok.column,
    symbol: `${tok.text}! static mut ${nm}`,
    message: `[rust:global-mutable-state] Global ${tok.text}! declares mutable static ${nm}`,
  });
};

const recordMacroInteriorMut = (
  tokens: ReadonlyArray<RustToken>,
  k: number,
  tok: RustToken,
  nm: string,
  filename: string,
  record: RecordFn
): void => {
  record({
    kind: "global-mutable-state",
    code: "PROOFSEAM_UNSAFE_CODE",
    file: filename,
    line: tokens[k]?.line ?? tok.line,
    column: tokens[k]?.column ?? tok.column,
    symbol: `${tok.text}! ${nm}`,
    message: `[rust:global-mutable-state] Global ${tok.text}! ${nm} holds mutable state (Mutex/RwLock/RefCell/Cell/Atomic*)`,
  });
};

const checkMethodPartialCmpUnwrap = (
  tokens: ReadonlyArray<RustToken>,
  i: number,
  tok: RustToken,
  ctx: UseContext,
  filename: string,
  record: RecordFn
): void => {
  const closeArgs = findMatchingClose(tokens, i + 2, "(", ")");
  if (
    closeArgs > i + 2 &&
    tokens[closeArgs + 1]?.kind === "punct" &&
    tokens[closeArgs + 1]?.text === "." &&
    tokens[closeArgs + 2]?.kind === "ident" &&
    (tokens[closeArgs + 2]?.text === "unwrap" ||
      tokens[closeArgs + 2]?.text === "expect") &&
    tokens[closeArgs + 3]?.kind === "punct" &&
    tokens[closeArgs + 3]?.text === "("
  ) {
    const recv = extractLhsOperand(tokens, i);
    if (!isDefiniteNonFloatExpr(recv, ctx, true)) {
      const unwrapName = tokens[closeArgs + 2]?.text ?? "unwrap";
      record({
        kind: "float-equality-or-nan",
        code: "PROOFSEAM_UNSAFE_CODE",
        file: filename,
        line: tokens[i + 1]?.line ?? tok.line,
        column: tokens[i + 1]?.column ?? tok.column,
        symbol: `partial_cmp.${unwrapName}`,
        message: `[rust:float-equality-or-nan] .partial_cmp(...).${unwrapName}() panics on NaN; use .total_cmp(...) or handle None explicitly`,
      });
    }
  }
};

const recordHashIter = (
  tokens: ReadonlyArray<RustToken>,
  i: number,
  tok: RustToken,
  recvName: string,
  filename: string,
  record: RecordFn
): void => {
  const method = tokens[i + 1]?.text ?? "iter";
  record({
    kind: "hashmap-nondeterminism",
    code: "PROOFSEAM_NONDETERMINISM",
    file: filename,
    line: tokens[i + 1]?.line ?? tok.line,
    column: tokens[i + 1]?.column ?? tok.column,
    symbol: `${recvName}.${method}`,
    message: `[rust:hashmap-nondeterminism] Unsorted HashMap/HashSet iteration ${recvName}.${method}() depends on RandomState hash order; use BTreeMap/BTreeSet or sort keys`,
  });
};

const recordFloatEq = (
  tok: RustToken,
  filename: string,
  record: RecordFn
): void => {
  record({
    kind: "float-equality-or-nan",
    code: "PROOFSEAM_UNSAFE_CODE",
    file: filename,
    line: tok.line,
    column: tok.column,
    symbol: `float ${tok.text}`,
    message: `[rust:float-equality-or-nan] Direct floating-point ${tok.text} comparison is NaN-unsafe and precision-fragile; use total_cmp, to_bits, or bounded epsilon`,
  });
};

const recordFloatConst = (
  prevSeg: string,
  last: string,
  pathHit: RustPathHit,
  filename: string,
  record: RecordFn
): void => {
  record({
    kind: "float-equality-or-nan",
    code: "PROOFSEAM_UNSAFE_CODE",
    file: filename,
    line: pathHit.line,
    column: pathHit.column,
    symbol: `${prevSeg}::${last}`,
    message: `[rust:float-equality-or-nan] Unguarded floating-point ${prevSeg}::${last} constant propagates non-finite values`,
  });
};

const recordHashCtor = (
  container: string,
  last: string,
  pathHit: RustPathHit,
  filename: string,
  withRandomState: boolean,
  record: RecordFn
): void => {
  record({
    kind: "hashmap-nondeterminism",
    code: "PROOFSEAM_NONDETERMINISM",
    file: filename,
    line: pathHit.line,
    column: pathHit.column,
    symbol: `${container}::${last}`,
    message: withRandomState
      ? `[rust:hashmap-nondeterminism] ${container}::${last} with RandomState produces nondeterministic iteration order; use BTreeMap/BTreeSet`
      : `[rust:hashmap-nondeterminism] ${container}::${last} uses nondeterministic RandomState hashing; use BTreeMap/BTreeSet`,
  });
};

const recordWallClockOrOsRng = (
  tokens: ReadonlyArray<RustToken>,
  i: number,
  pathHit: RustPathHit,
  joined: string,
  filename: string,
  record: RecordFn
): void => {
  const prevIdent = tokens[i - 1];
  const isDeclName =
    prevIdent?.kind === "ident" &&
    (prevIdent.text === "fn" ||
      prevIdent.text === "struct" ||
      prevIdent.text === "enum" ||
      prevIdent.text === "trait" ||
      prevIdent.text === "mod");
  if (!isDeclName) {
    record({
      kind: "wall-clock-or-os-rng",
      code: "PROOFSEAM_NONDETERMINISM",
      file: filename,
      line: pathHit.line,
      column: pathHit.column,
      symbol: joined,
      message: `[rust:wall-clock-or-os-rng] Nondeterministic wall-clock or OS RNG source ${joined}; inject deterministic clock or seeded PRNG`,
    });
  }
};

export const rustStdFindingOps = {
  checkMethodPartialCmpUnwrap,
  recordFloatConst,
  recordFloatEq,
  recordHashCtor,
  recordHashIter,
  recordMacroInteriorMut,
  recordMacroStaticMut,
  recordStaticInteriorMut,
  recordStaticMut,
  recordWallClockOrOsRng,
};
