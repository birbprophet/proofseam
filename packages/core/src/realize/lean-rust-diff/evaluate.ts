import { MAX_ROUNDING_TOLERANCE_UNITS } from "../rust-ir.ts";
import {
  type ArithDiffMismatch,
  type ArithDiffMismatchKind,
  type ArithDiffMode,
  type ArithDiffOp,
  type ArithDiffVector,
  type ArithDiffWidth,
  isDecimal,
  isValidArithToken,
  type LeanRustArithDiffReport,
  MAX_U64,
  maxForWidth,
} from "./types.ts";

const absDiffBigInt = (a: bigint, b: bigint): bigint =>
  a >= b ? a - b : b - a;

const classifyMismatch = (i: {
  readonly vector: ArithDiffVector;
  readonly leanValue: string;
  readonly rustValue: string;
  readonly toleranceUnits: number;
}): { readonly kind: ArithDiffMismatchKind; readonly delta?: string } => {
  const { vector, leanValue, rustValue, toleranceUnits } = i;
  const max = maxForWidth(vector.width);
  const leanIsDec = isDecimal(leanValue);
  const rustIsDec = isDecimal(rustValue);
  if (
    (leanIsDec && BigInt(leanValue) > max) ||
    (rustIsDec && BigInt(rustValue) > max)
  )
    return {
      kind: "overflow-nat-vs-u64",
      ...(leanIsDec && rustIsDec
        ? { delta: String(absDiffBigInt(BigInt(leanValue), BigInt(rustValue))) }
        : {}),
    };
  if (vector.op === "sub" && BigInt(vector.b) > BigInt(vector.a))
    return {
      kind: "underflow-nat-vs-u64",
      ...(leanIsDec && rustIsDec
        ? { delta: String(absDiffBigInt(BigInt(leanValue), BigInt(rustValue))) }
        : {}),
    };
  if ((vector.op === "div" || vector.op === "ceil_div") && vector.b === "0")
    return { kind: "div-by-zero-mismatch" };
  if (leanValue === "panic" || rustValue === "panic")
    return { kind: "panic-mismatch" };
  if (leanValue === "none" || rustValue === "none")
    return { kind: "none-vs-some" };
  const delta = String(absDiffBigInt(BigInt(leanValue), BigInt(rustValue)));
  return {
    kind: toleranceUnits > 0 ? "tolerance-exceeded" : "value-mismatch",
    delta,
  };
};

export const evaluateArithDiff = (i: {
  readonly vectors: ReadonlyArray<ArithDiffVector>;
  readonly leanRows: ReadonlyArray<string>;
  readonly rustRows: ReadonlyArray<string>;
  readonly toleranceUnits?: number | undefined;
}): LeanRustArithDiffReport => {
  const toleranceUnits = i.toleranceUnits ?? 0;
  const failReport = (error: string): LeanRustArithDiffReport => ({
    ok: false,
    totalVectors: i.vectors.length,
    matchedVectors: 0,
    toleranceUnits,
    overflowDivergences: 0,
    mismatches: [],
    error,
  });
  if (
    !Number.isSafeInteger(toleranceUnits) ||
    toleranceUnits < 0 ||
    toleranceUnits > MAX_ROUNDING_TOLERANCE_UNITS
  )
    return failReport(
      `Invalid toleranceUnits: must be integer in 0..${String(MAX_ROUNDING_TOLERANCE_UNITS)}`
    );
  if (i.vectors.length === 0)
    return failReport("Differential execution requires at least one vector");
  if (
    i.leanRows.length !== i.vectors.length ||
    i.rustRows.length !== i.vectors.length
  )
    return failReport(
      `Output length mismatch: vectors=${String(i.vectors.length)} lean=${String(i.leanRows.length)} rust=${String(i.rustRows.length)}`
    );
  const tol = BigInt(toleranceUnits);
  const mismatches: Array<ArithDiffMismatch> = [];
  let matchedVectors = 0;
  let overflowDivergences = 0;
  for (let idx = 0; idx < i.vectors.length; idx += 1) {
    const vector = i.vectors[idx];
    const leanValue = i.leanRows[idx] ?? "";
    const rustValue = i.rustRows[idx] ?? "";
    if (!vector) continue;
    if (!isValidArithToken(leanValue) || !isValidArithToken(rustValue))
      return failReport(
        `Invalid arithmetic output token at index ${String(idx)}: lean=${leanValue} rust=${rustValue}`
      );
    const max = maxForWidth(vector.width);
    const leanInRange = !isDecimal(leanValue) || BigInt(leanValue) <= max;
    const rustInRange = !isDecimal(rustValue) || BigInt(rustValue) <= max;
    const bothInRange = leanInRange && rustInRange;
    const exactMatch = bothInRange && leanValue === rustValue;
    const boundedMatch =
      bothInRange &&
      !exactMatch &&
      toleranceUnits > 0 &&
      isDecimal(leanValue) &&
      isDecimal(rustValue) &&
      absDiffBigInt(BigInt(leanValue), BigInt(rustValue)) <= tol;
    if (exactMatch || boundedMatch) {
      matchedVectors += 1;
      continue;
    }
    const classified = classifyMismatch({
      vector,
      leanValue,
      rustValue,
      toleranceUnits,
    });
    if (classified.kind === "overflow-nat-vs-u64") overflowDivergences += 1;
    mismatches.push({
      index: idx,
      vector,
      leanValue,
      rustValue,
      kind: classified.kind,
      ...(classified.delta === undefined ? {} : { delta: classified.delta }),
    });
  }
  return {
    ok: mismatches.length === 0,
    totalVectors: i.vectors.length,
    matchedVectors,
    toleranceUnits,
    overflowDivergences,
    mismatches,
  };
};

const stepXorShift64 = (state: bigint): bigint => {
  const mask = MAX_U64;
  let x = state & mask;
  x = (x ^ ((x << 13n) & mask)) & mask;
  x = (x ^ (x >> 7n)) & mask;
  x = (x ^ ((x << 17n) & mask)) & mask;
  return x === 0n ? 0x9e3779b97f4a7c15n : x;
};

export const buildBoundaryArithVectors = (i: {
  readonly ops: ReadonlyArray<ArithDiffOp>;
  readonly modes: ReadonlyArray<ArithDiffMode>;
  readonly widths: ReadonlyArray<ArithDiffWidth>;
  readonly randomCount?: number | undefined;
  readonly seed?: bigint | undefined;
}): ReadonlyArray<ArithDiffVector> => {
  const out: Array<ArithDiffVector> = [];
  const edges64 = [
    0n,
    1n,
    2n,
    999n,
    4_999n,
    5_000n,
    10_000n,
    10_001n,
    MAX_U64 >> 1n,
    1n << 63n,
    MAX_U64 - 1n,
    MAX_U64,
  ];
  let rng = i.seed ?? 0x243f6a8885a308d3n;
  for (const op of i.ops) {
    const fixedPointOp =
      op === "ceil_div" ||
      op === "bps_floor" ||
      op === "bps_ceil" ||
      op === "bps_round";
    for (const mode of i.modes) {
      if (fixedPointOp && mode !== "chk") continue;
      for (const width of i.widths) {
        if (fixedPointOp && width !== 64) continue;
        if (width === 2) {
          for (let a = 0; a <= 3; a += 1)
            for (let b = 0; b <= 3; b += 1)
              out.push({ op, mode, width, a: String(a), b: String(b) });
        } else if (width === 4) {
          for (const a of [0, 1, 7, 8, 14, 15])
            for (const b of [0, 1, 7, 8, 14, 15])
              out.push({ op, mode, width, a: String(a), b: String(b) });
        } else {
          for (const a of edges64)
            for (const b of edges64)
              out.push({ op, mode, width, a: String(a), b: String(b) });
          const n = i.randomCount ?? 0;
          for (let k = 0; k < n; k += 1) {
            rng = stepXorShift64(rng);
            const a = rng;
            rng = stepXorShift64(rng);
            const b = rng;
            out.push({ op, mode, width, a: String(a), b: String(b) });
          }
        }
      }
    }
  }
  return out;
};
