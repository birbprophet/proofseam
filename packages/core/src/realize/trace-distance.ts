import * as A from "effect/Array";

import type { Field } from "./trace-declaration.ts";

const scale = 1n << 1074n;
const magnitude = (n: bigint) => (n < 0n ? -n : n);
const binary = (value: number) => {
  const bytes = new DataView(new ArrayBuffer(8));
  bytes.setFloat64(0, Math.abs(value));
  const bits = bytes.getBigUint64(0);
  const exponent = bits >> 52n;
  const fraction = bits & ((1n << 52n) - 1n);
  const units =
    exponent === 0n ? fraction : ((1n << 52n) | fraction) << (exponent - 1n);
  return value < 0 ? -units : units;
};
const square = (x: bigint) => x * x;
const squaredNorm = (q: ReadonlyArray<bigint>) =>
  A.reduce(q, 0n, (sum, x) => sum + square(x));

export const normTolerance = 1e-6;
export const withinNorm = (v: ReadonlyArray<number>) => {
  const n = squaredNorm(A.map(v, binary));
  const tolerance = binary(normTolerance);
  return square(scale - tolerance) <= n && n <= square(scale + tolerance);
};

const rotation = (a: ReadonlyArray<number>, b: ReadonlyArray<number>) => {
  const x = A.map(a, binary);
  const y = A.map(b, binary);
  const product = squaredNorm(x) * squaredNorm(y);
  const dot = A.reduce(
    A.zipWith(x, y, (u, v) => u * v),
    0n,
    (s, v) => s + v
  );
  return { product, projected: square(dot) };
};

const withinAngle = (
  { product, projected }: ReturnType<typeof rotation>,
  epsilon: number
) => {
  if (epsilon === 0) return projected === product;
  if (projected === product) return true;
  const cosine = 2n * projected - product;
  const units = binary(epsilon);
  const common = units & -units;
  const numerator = square(units / common);
  const denominator = square(scale / common);
  let sum = 1n;
  let term = 1n;
  let divisor = 1n;
  for (let k = 1n; ; k += 1n) {
    const step = denominator * (2n * k - 1n) * (2n * k);
    divisor *= step;
    term *= -numerator;
    sum = sum * step + term;
    const difference = cosine * divisor - product * sum;
    if (term < 0n && difference <= 0n) return false;
    if (term > 0n && difference >= 0n) return true;
  }
};

const scaledRoot = (n: bigint) => {
  const shift = Math.max(0, Math.floor(n.toString(2).length / 2) - 32);
  return (
    Math.sqrt(Number(n >> BigInt(2 * shift))) * 2 ** (shift - 2 * 1074 + 512)
  );
};
const angle = ({ product, projected }: ReturnType<typeof rotation>) =>
  2 * Math.atan2(scaledRoot(product - projected), scaledRoot(projected));

export const measure = ({
  f,
  a,
  b,
}: {
  readonly f: Field;
  readonly a: unknown;
  readonly b: unknown;
}) => {
  if (a === b) return { equal: true, delta: 0 };
  const epsilon = f.epsilon ?? 0;
  if (typeof a === "number" && typeof b === "number") {
    const delta = Math.abs(a - b);
    const exact = magnitude(binary(a) - binary(b));
    if (f.comparator === "rel") {
      const bound =
        binary(epsilon) * binary(Math.max(Math.abs(a), Math.abs(b)));
      return {
        equal: exact * scale <= bound,
        delta: delta / Math.max(Math.abs(a), Math.abs(b)),
      };
    }
    return { equal: exact <= binary(epsilon), delta };
  }
  if (
    A.isArray(a) &&
    A.isArray(b) &&
    A.every(a, (x): x is number => typeof x === "number") &&
    A.every(b, (x): x is number => typeof x === "number")
  ) {
    if (f.comparator === "angle") {
      const q = rotation(a, b);
      return { equal: withinAngle(q, epsilon), delta: angle(q) };
    }
    const delta = A.reduce(
      A.zipWith(a, b, (x, y) => Math.abs(x - y)),
      0,
      Math.max
    );
    return {
      equal: A.every(
        A.zipWith(a, b, (x, y) => x === y),
        Boolean
      ),
      delta,
    };
  }
  if (
    (f.type === "i64" || f.type === "u64") &&
    typeof a === "string" &&
    typeof b === "string"
  ) {
    const delta = magnitude(BigInt(a) - BigInt(b));
    return {
      equal:
        f.comparator === "abs" &&
        Number.isSafeInteger(epsilon) &&
        epsilon >= 0 &&
        delta <= BigInt(epsilon),
      delta,
    };
  }
  return { equal: false, delta: 1 };
};
