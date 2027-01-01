import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  Nat,
  Sha256Digest,
  WellFormedString,
  WellFormedText,
  sha256Digest,
} from "./text.ts";

export const MAX_SEAM_VALUE_DEPTH = 64;

const { Struct: St, Literal: L, Literals: Lit, Union: U, optionalKey: Opt } = S;

export const isNonBlankWellFormed = (v: unknown): v is string =>
  typeof v === "string" &&
  v.length > 0 &&
  Str.trim(v) !== "" &&
  v.isWellFormed() &&
  !Str.includes("\0")(v);

export const NonBlankWellFormedString = WellFormedString.check(
  S.makeFilter(
    (s: string) =>
      (Str.trim(s) !== "" && !Str.includes("\0")(s)) ||
      "must be non-blank well-formed text without NUL"
  )
);
export type NonBlankWellFormedString = typeof NonBlankWellFormedString.Type;

export const isSafeNat = (v: unknown): v is number =>
  typeof v === "number" &&
  Number.isSafeInteger(v) &&
  v >= 0 &&
  !Object.is(v, -0);

export const isSafePos = (v: unknown): v is number =>
  typeof v === "number" && Number.isSafeInteger(v) && v >= 1;

export const isSafeSeed = (v: unknown): v is SeamSeed =>
  (typeof v === "number" && Number.isSafeInteger(v) && !Object.is(v, -0)) ||
  isNonBlankWellFormed(v);

export const SeamSeed = U([
  S.Int.check(
    S.makeFilter(
      (n: number) =>
        (Number.isSafeInteger(n) && !Object.is(n, -0)) ||
        "seed must be a safe integer (not -0) or non-blank string"
    )
  ),
  NonBlankWellFormedString,
]);
export type SeamSeed = typeof SeamSeed.Type;

export type SeamRecValue =
  | undefined
  | null
  | boolean
  | number
  | string
  | bigint
  | symbol
  | Date
  | RegExp
  | Error
  | ((...args: ReadonlyArray<never>) => unknown)
  | ReadonlyArray<SeamRecValue>
  | { readonly [key: string]: SeamRecValue };
export type SeamRec = Record<string, SeamRecValue>;

export const isPlainRecord = (v: unknown): v is SeamRec => {
  if (typeof v !== "object" || v === null || Arr.isArray(v)) return false;
  const proto: unknown = Object.getPrototypeOf(v);
  return proto === Object.prototype || proto === null;
};

export const ownKeysSorted = <K extends string, V>(
  obj: Readonly<Record<K, V>>
): ReadonlyArray<string> => Arr.sort(Rec.keys(obj), Order.String);

const WILDCARD_FIELD_RE = /[*?[\]{}]/u;

export const isExactFieldKey = (v: unknown): boolean =>
  isNonBlankWellFormed(v) && Str.trim(v) === v && !WILDCARD_FIELD_RE.test(v);

export const ExactSeamFieldKey = NonBlankWellFormedString.check(
  S.makeFilter(
    (s: string) =>
      isExactFieldKey(s) ||
      "field policy key must be an exact field name without wildcards or surrounding whitespace"
  )
);
export type ExactSeamFieldKey = typeof ExactSeamFieldKey.Type;

export const SeamFloatPrecision = Lit(["f64", "f32"]);
export type SeamFloatPrecision = typeof SeamFloatPrecision.Type;

const F64_HEX_RE = /^[0-9a-f]{16}$/u;
const F32_HEX_RE = /^[0-9a-f]{8}$/u;

export const Ieee754BitsF64 = St({
  kind: L("f64"),
  bits: WellFormedString.check(S.isPattern(F64_HEX_RE)),
  display: Opt(WellFormedText),
});
export type Ieee754BitsF64 = typeof Ieee754BitsF64.Type;

export const Ieee754BitsF32 = St({
  kind: L("f32"),
  bits: WellFormedString.check(S.isPattern(F32_HEX_RE)),
  display: Opt(WellFormedText),
});
export type Ieee754BitsF32 = typeof Ieee754BitsF32.Type;

export const Ieee754Bits = U([Ieee754BitsF64, Ieee754BitsF32]);
export type Ieee754Bits = typeof Ieee754Bits.Type;

export const Ieee754Class = Lit([
  "nan",
  "pos-inf",
  "neg-inf",
  "pos-zero",
  "neg-zero",
  "finite",
]);
export type Ieee754Class = typeof Ieee754Class.Type;

const ALLOWED_IEEE754_KEYS = new Set<string>(["kind", "bits", "display"]);

export const isIeee754BitsTag = (v: unknown): boolean =>
  isPlainRecord(v) &&
  Rec.has(v, "kind") &&
  (v["kind"] === "f64" || v["kind"] === "f32");

export const decodeIeee754Bits = (
  raw: unknown
): Result.Result<Ieee754Bits, string> => {
  if (!isPlainRecord(raw))
    return Result.fail("IEEE-754 value must be a plain object");
  for (const key of Rec.keys(raw)) {
    if (!ALLOWED_IEEE754_KEYS.has(key))
      return Result.fail(`IEEE-754 value has unknown property ${key}`);
  }
  const kind = Rec.has(raw, "kind") ? raw["kind"] : undefined;
  const bits = Rec.has(raw, "bits") ? raw["bits"] : undefined;
  const display = Rec.has(raw, "display") ? raw["display"] : undefined;
  if (display !== undefined) {
    if (
      typeof display !== "string" ||
      !display.isWellFormed() ||
      Str.includes("\0")(display)
    )
      return Result.fail("IEEE-754 display must be well-formed text");
  }
  if (kind === "f64") {
    if (typeof bits !== "string" || !F64_HEX_RE.test(bits))
      return Result.fail("f64 bits must be exactly 16 lowercase hex digits");
    return Result.succeed(
      display === undefined
        ? { kind: "f64", bits }
        : { kind: "f64", bits, display }
    );
  }
  if (kind === "f32") {
    if (typeof bits !== "string" || !F32_HEX_RE.test(bits))
      return Result.fail("f32 bits must be exactly 8 lowercase hex digits");
    return Result.succeed(
      display === undefined
        ? { kind: "f32", bits }
        : { kind: "f32", bits, display }
    );
  }
  return Result.fail("IEEE-754 kind must be f64 or f32");
};

export const encodeIeee754F64: {
  (display?: string): (value: number) => Ieee754BitsF64;
  (value: number, display?: string): Ieee754BitsF64;
} = dual(
  (args) => typeof args[0] === "number",
  (value: number, display?: string): Ieee754BitsF64 => {
    const view = new DataView(new ArrayBuffer(8));
    view.setFloat64(0, value, false);
    const bits = Str.padStart(
      16,
      "0"
    )(view.getBigUint64(0, false).toString(16));
    return display === undefined
      ? { kind: "f64", bits }
      : { kind: "f64", bits, display };
  }
);

export const encodeIeee754F32: {
  (display?: string): (value: number) => Ieee754BitsF32;
  (value: number, display?: string): Ieee754BitsF32;
} = dual(
  (args) => typeof args[0] === "number",
  (value: number, display?: string): Ieee754BitsF32 => {
    const view = new DataView(new ArrayBuffer(4));
    view.setFloat32(0, value, false);
    const bits = Str.padStart(8, "0")(view.getUint32(0, false).toString(16));
    return display === undefined
      ? { kind: "f32", bits }
      : { kind: "f32", bits, display };
  }
);

export const ieee754BitsToNumber = (value: Ieee754Bits): number => {
  const view = new DataView(new ArrayBuffer(8));
  if (value.kind === "f64") {
    view.setBigUint64(0, BigInt(`0x${value.bits}`), false);
    return view.getFloat64(0, false);
  }
  view.setUint32(0, Number.parseInt(value.bits, 16) >>> 0, false);
  return view.getFloat32(0, false);
};

export const classifyIeee754Bits = (value: Ieee754Bits): Ieee754Class => {
  if (value.kind === "f64") {
    const u = BigInt(`0x${value.bits}`);
    const exp = (u >> 52n) & 0x7ffn;
    const frac = u & 0xfffffffffffffn;
    const sign = u >> 63n;
    if (exp === 0x7ffn) {
      if (frac !== 0n) return "nan";
      return sign === 1n ? "neg-inf" : "pos-inf";
    }
    if (u === 0n) return "pos-zero";
    if (u === 0x8000000000000000n) return "neg-zero";
    return "finite";
  }
  const u = Number.parseInt(value.bits, 16) >>> 0;
  const exp = (u >>> 23) & 0xff;
  const frac = u & 0x7fffff;
  const sign = u >>> 31;
  if (exp === 0xff) {
    if (frac !== 0) return "nan";
    return sign === 1 ? "neg-inf" : "pos-inf";
  }
  if (u === 0) return "pos-zero";
  if (u === 0x80000000) return "neg-zero";
  return "finite";
};

export const ieee754BitsEqual: {
  (right: Ieee754Bits): (left: Ieee754Bits) => boolean;
  (left: Ieee754Bits, right: Ieee754Bits): boolean;
} = dual(
  2,
  (left: Ieee754Bits, right: Ieee754Bits): boolean =>
    left.kind === right.kind && left.bits === right.bits
);

const orderedBitsMonotonic = (value: Ieee754Bits): bigint => {
  if (value.kind === "f64") {
    const u = BigInt(`0x${value.bits}`);
    return u >> 63n === 0n ? u : -(u & 0x7fffffffffffffffn) - 1n;
  }
  const u = Number.parseInt(value.bits, 16) >>> 0;
  return u >>> 31 === 0 ? BigInt(u) : -BigInt(u & 0x7fffffff) - 1n;
};

export const ieee754BitsUlpDistance: {
  (right: Ieee754Bits): (left: Ieee754Bits) => bigint | undefined;
  (left: Ieee754Bits, right: Ieee754Bits): bigint | undefined;
} = dual(2, (left: Ieee754Bits, right: Ieee754Bits): bigint | undefined => {
  if (left.kind !== right.kind) return undefined;
  const cl = classifyIeee754Bits(left);
  const cr = classifyIeee754Bits(right);
  if (cl === "nan" || cr === "nan") return undefined;
  if (
    cl === "pos-inf" ||
    cl === "neg-inf" ||
    cr === "pos-inf" ||
    cr === "neg-inf"
  )
    return cl === cr ? 0n : undefined;
  const diff = orderedBitsMonotonic(left) - orderedBitsMonotonic(right);
  return diff >= 0n ? diff : -diff;
});

export const SeamDistance = St({
  kind: Lit(["bit-exact", "ulp", "abs", "incomparable"]),
  ulpDelta: Opt(WellFormedString),
  absDelta: Opt(WellFormedString),
  signedZeroDiff: Opt(S.Boolean),
  nanInvolved: Opt(S.Boolean),
  infinityInvolved: Opt(S.Boolean),
});
export type SeamDistance = typeof SeamDistance.Type;

export const SeamSignedZeroPolicy = Lit(["distinct", "equivalent"]);
export type SeamSignedZeroPolicy = typeof SeamSignedZeroPolicy.Type;

export const SeamNanPolicy = Lit([
  "forbid",
  "bit-identical",
  "canonical-equal",
]);
export type SeamNanPolicy = typeof SeamNanPolicy.Type;

export const SeamInfinityPolicy = Lit(["exact", "forbid"]);
export type SeamInfinityPolicy = typeof SeamInfinityPolicy.Type;

const edgeFields = {
  signedZeroPolicy: Opt(SeamSignedZeroPolicy),
  nanPolicy: Opt(SeamNanPolicy),
  infinityPolicy: Opt(SeamInfinityPolicy),
};

const NonNegFinite = S.Finite.check(
  S.makeFilter(
    (n: number) =>
      (Number.isFinite(n) && n >= 0 && !Object.is(n, -0)) ||
      "must be finite non-negative number"
  )
);

const exactPolicyFields = {
  mode: L("exact"),
  reason: Opt(NonBlankWellFormedString),
  ...edgeFields,
};

const ulpPolicyFields = {
  mode: L("ulp"),
  maxUlps: Nat.check(
    S.makeFilter((n: number) => !Object.is(n, -0) || "maxUlps cannot be -0")
  ),
  precision: Opt(SeamFloatPrecision),
  reason: NonBlankWellFormedString,
  ...edgeFields,
};

const absPolicyFields = {
  mode: L("abs"),
  epsilon: NonNegFinite,
  reason: NonBlankWellFormedString,
  ...edgeFields,
};

const ExactFieldFloatPolicy = St(exactPolicyFields).check(
  S.makeFilter((p) => {
    const relaxes =
      p.signedZeroPolicy === "equivalent" ||
      p.nanPolicy === "bit-identical" ||
      p.nanPolicy === "canonical-equal";
    return (
      !relaxes ||
      p.reason !== undefined ||
      "reason is mandatory when relaxing signedZeroPolicy or nanPolicy"
    );
  })
);

export const SeamFieldFloatPolicy = U([
  ExactFieldFloatPolicy,
  St(ulpPolicyFields),
  St(absPolicyFields),
]);
export type SeamFieldFloatPolicy = typeof SeamFieldFloatPolicy.Type;

export const SeamFloatPolicy = St({
  mode: L("exact"),
  signedZeroPolicy: Opt(L("distinct")),
  nanPolicy: Opt(L("forbid")),
  infinityPolicy: Opt(SeamInfinityPolicy),
  fieldPolicies: Opt(S.Record(ExactSeamFieldKey, SeamFieldFloatPolicy)),
});
export type SeamFloatPolicy = typeof SeamFloatPolicy.Type;

export const EXACT_SEAM_FLOAT_POLICY: SeamFloatPolicy = {
  mode: "exact",
  signedZeroPolicy: "distinct",
  nanPolicy: "forbid",
  infinityPolicy: "exact",
};

const isSignedZeroPolicy = (v: unknown): v is SeamSignedZeroPolicy =>
  v === "distinct" || v === "equivalent";

const isNanPolicy = (v: unknown): v is SeamNanPolicy =>
  v === "forbid" || v === "bit-identical" || v === "canonical-equal";

const isInfinityPolicy = (v: unknown): v is SeamInfinityPolicy =>
  v === "exact" || v === "forbid";

const ALLOWED_FIELD_POLICY_KEYS = new Set<string>([
  "mode",
  "signedZeroPolicy",
  "nanPolicy",
  "infinityPolicy",
  "maxUlps",
  "precision",
  "epsilon",
  "reason",
]);

const validateFieldPolicy = (
  raw: unknown,
  label: string
): Result.Result<SeamFieldFloatPolicy, string> => {
  if (!isPlainRecord(raw)) return Result.fail(`${label} must be an object`);
  for (const key of Rec.keys(raw)) {
    if (!ALLOWED_FIELD_POLICY_KEYS.has(key))
      return Result.fail(`${label} has unknown property ${key}`);
  }
  const sz = Rec.has(raw, "signedZeroPolicy")
    ? raw["signedZeroPolicy"]
    : undefined;
  const np = Rec.has(raw, "nanPolicy") ? raw["nanPolicy"] : undefined;
  const ip = Rec.has(raw, "infinityPolicy") ? raw["infinityPolicy"] : undefined;
  const reason = Rec.has(raw, "reason") ? raw["reason"] : undefined;
  if (sz !== undefined && !isSignedZeroPolicy(sz))
    return Result.fail(`${label}.signedZeroPolicy is invalid`);
  if (np !== undefined && !isNanPolicy(np))
    return Result.fail(`${label}.nanPolicy is invalid`);
  if (ip !== undefined && !isInfinityPolicy(ip))
    return Result.fail(`${label}.infinityPolicy is invalid`);
  if (reason !== undefined && !isNonBlankWellFormed(reason))
    return Result.fail(`${label}.reason must be a non-empty non-blank string`);
  const edge = {
    ...(sz === undefined ? {} : { signedZeroPolicy: sz }),
    ...(np === undefined ? {} : { nanPolicy: np }),
    ...(ip === undefined ? {} : { infinityPolicy: ip }),
  };
  const mode = Rec.has(raw, "mode") ? raw["mode"] : undefined;
  if (mode === "exact") {
    if (
      Rec.has(raw, "maxUlps") ||
      Rec.has(raw, "precision") ||
      Rec.has(raw, "epsilon")
    )
      return Result.fail(
        `${label} in exact mode must not specify maxUlps, precision, or epsilon`
      );
    if (
      (sz === "equivalent" ||
        np === "bit-identical" ||
        np === "canonical-equal") &&
      reason === undefined
    )
      return Result.fail(
        `${label}.reason is mandatory when relaxing signedZeroPolicy or nanPolicy`
      );
    return Result.succeed({
      mode: "exact",
      ...(reason === undefined ? {} : { reason }),
      ...edge,
    });
  }
  if (mode === "ulp") {
    if (Rec.has(raw, "epsilon"))
      return Result.fail(`${label} in ulp mode must not specify epsilon`);
    const maxUlps = Rec.has(raw, "maxUlps") ? raw["maxUlps"] : undefined;
    if (!isSafeNat(maxUlps))
      return Result.fail(
        `${label}.maxUlps must be a non-negative safe integer`
      );
    const prec = Rec.has(raw, "precision") ? raw["precision"] : undefined;
    if (prec !== undefined && prec !== "f64" && prec !== "f32")
      return Result.fail(`${label}.precision must be f64 or f32`);
    if (reason === undefined)
      return Result.fail(
        `${label}.reason is mandatory for per-field ulp tolerance`
      );
    return Result.succeed({
      mode: "ulp",
      maxUlps,
      reason,
      ...(prec === undefined ? {} : { precision: prec }),
      ...edge,
    });
  }
  if (mode === "abs") {
    if (Rec.has(raw, "maxUlps") || Rec.has(raw, "precision"))
      return Result.fail(
        `${label} in abs mode must not specify maxUlps or precision`
      );
    const epsilon = Rec.has(raw, "epsilon") ? raw["epsilon"] : undefined;
    if (
      typeof epsilon !== "number" ||
      !Number.isFinite(epsilon) ||
      epsilon < 0 ||
      Object.is(epsilon, -0)
    )
      return Result.fail(
        `${label}.epsilon must be a finite non-negative number`
      );
    if (reason === undefined)
      return Result.fail(
        `${label}.reason is mandatory for per-field abs tolerance`
      );
    return Result.succeed({ mode: "abs", epsilon, reason, ...edge });
  }
  return Result.fail(`${label}.mode must be exact, ulp, or abs`);
};

export const validateSeamFloatPolicy = (
  raw: unknown
): Result.Result<SeamFloatPolicy, string> => {
  if (raw === undefined) return Result.succeed(EXACT_SEAM_FLOAT_POLICY);
  if (!isPlainRecord(raw)) return Result.fail("tolerance must be an object");
  if (
    Rec.has(raw, "signedZeroPolicy") &&
    raw["signedZeroPolicy"] !== undefined &&
    raw["signedZeroPolicy"] !== "distinct"
  )
    return Result.fail(
      "tolerance.signedZeroPolicy cannot be relaxed globally; configure per-field in fieldPolicies with a mandatory reason"
    );
  if (
    Rec.has(raw, "nanPolicy") &&
    raw["nanPolicy"] !== undefined &&
    raw["nanPolicy"] !== "forbid"
  )
    return Result.fail(
      "tolerance.nanPolicy cannot be relaxed globally; configure per-field in fieldPolicies with a mandatory reason"
    );
  const baseCopy: SeamRec = {};
  for (const key of Rec.keys(raw)) {
    if (key !== "fieldPolicies") {
      Object.defineProperty(baseCopy, key, {
        value: raw[key],
        enumerable: true,
        configurable: true,
        writable: true,
      });
    }
  }
  const baseRes = validateFieldPolicy(baseCopy, "tolerance");
  if (Result.isFailure(baseRes)) return Result.fail(baseRes.failure);
  if (baseRes.success.mode !== "exact")
    return Result.fail(
      "tolerance.mode must be exact at top level; per-field tolerance must be keyed by exact field name in fieldPolicies with a mandatory reason"
    );
  const baseExact: SeamFloatPolicy = {
    mode: "exact",
    ...(baseRes.success.signedZeroPolicy === "distinct"
      ? { signedZeroPolicy: "distinct" as const }
      : {}),
    ...(baseRes.success.nanPolicy === "forbid"
      ? { nanPolicy: "forbid" as const }
      : {}),
    ...(baseRes.success.infinityPolicy === undefined
      ? {}
      : { infinityPolicy: baseRes.success.infinityPolicy }),
  };
  if (!Rec.has(raw, "fieldPolicies") || raw["fieldPolicies"] === undefined)
    return Result.succeed(baseExact);
  const rawOverrides = raw["fieldPolicies"];
  if (!isPlainRecord(rawOverrides))
    return Result.fail("tolerance.fieldPolicies must be an object");
  const validated: Record<string, SeamFieldFloatPolicy> = {};
  for (const fieldKey of ownKeysSorted(rawOverrides)) {
    if (!isExactFieldKey(fieldKey))
      return Result.fail(
        `tolerance.fieldPolicies key ${fieldKey} must be an exact field name without wildcards`
      );
    const entryRes = validateFieldPolicy(
      rawOverrides[fieldKey],
      `tolerance.fieldPolicies[${fieldKey}]`
    );
    if (Result.isFailure(entryRes)) return Result.fail(entryRes.failure);
    Object.defineProperty(validated, fieldKey, {
      value: entryRes.success,
      enumerable: true,
      configurable: true,
      writable: true,
    });
  }
  return Result.succeed({
    ...baseExact,
    fieldPolicies: validated,
  });
};

const floatOrderedBits = (x: number, precision: SeamFloatPrecision): bigint => {
  const view = new DataView(new ArrayBuffer(8));
  if (precision === "f32") {
    view.setFloat32(0, x);
    const i = view.getInt32(0);
    return BigInt(i < 0 ? -(i & 0x7f_ff_ff_ff) : i);
  }
  view.setFloat64(0, x);
  const i = view.getBigInt64(0);
  return i < 0n ? -(i & 0x7f_ff_ff_ff_ff_ff_ff_ffn) : i;
};

export const floatUlpDistance = (input: {
  readonly a: number;
  readonly b: number;
  readonly precision?: SeamFloatPrecision;
}): bigint => {
  const precision = input.precision ?? "f64";
  const diff =
    floatOrderedBits(input.a, precision) - floatOrderedBits(input.b, precision);
  return diff < 0n ? -diff : diff;
};

export type SeamNumericComparison =
  | { readonly equal: true; readonly tolerated?: boolean }
  | {
      readonly equal: false;
      readonly reason:
        | "nan-forbidden"
        | "nan-mismatch"
        | "infinity-forbidden"
        | "infinity-mismatch"
        | "signed-zero-mismatch"
        | "f32-overflow"
        | "width-mismatch"
        | "precision-mismatch"
        | "numeric-mismatch";
      readonly message: string;
      readonly ulpDelta?: number;
      readonly absDelta?: number;
      readonly distance?: SeamDistance;
    };

export const compareSeamNumbers = (input: {
  readonly left: number;
  readonly right: number;
  readonly policy: SeamFieldFloatPolicy;
}): SeamNumericComparison => {
  const { left: a, right: b, policy } = input;
  const hasRelaxReason = isNonBlankWellFormed(policy.reason);
  const nanPolicy: SeamNanPolicy =
    hasRelaxReason &&
    (policy.nanPolicy === "bit-identical" ||
      policy.nanPolicy === "canonical-equal")
      ? policy.nanPolicy
      : "forbid";
  const infinityPolicy = policy.infinityPolicy ?? "exact";
  const signedZeroPolicy: SeamSignedZeroPolicy =
    hasRelaxReason && policy.signedZeroPolicy === "equivalent"
      ? "equivalent"
      : "distinct";

  if (Number.isNaN(a) || Number.isNaN(b)) {
    if (nanPolicy === "forbid")
      return {
        equal: false,
        reason: "nan-forbidden",
        distance: { kind: "incomparable", nanInvolved: true },
        message: "NaN value encountered under forbid policy",
      };
    if (nanPolicy === "bit-identical")
      return {
        equal: false,
        reason: "nan-forbidden",
        distance: { kind: "incomparable", nanInvolved: true },
        message:
          "Native JS NaN cannot verify bit-identical payloads; use tagged IEEE-754 bit encoding",
      };
    if (Number.isNaN(a) && Number.isNaN(b))
      return { equal: true, tolerated: true };
    return {
      equal: false,
      reason: "nan-mismatch",
      distance: { kind: "incomparable", nanInvolved: true },
      message: "NaN does not match non-NaN numeric value",
    };
  }

  if (!Number.isFinite(a) || !Number.isFinite(b)) {
    if (infinityPolicy === "forbid")
      return {
        equal: false,
        reason: "infinity-forbidden",
        distance: { kind: "incomparable", infinityInvolved: true },
        message: "Infinity value encountered under forbid policy",
      };
    if (a === b) return { equal: true };
    return {
      equal: false,
      reason: "infinity-mismatch",
      distance: { kind: "incomparable", infinityInvolved: true },
      message: "Infinity sign or finiteness mismatch",
    };
  }

  const aNegZero = Object.is(a, -0);
  const bNegZero = Object.is(b, -0);
  const aPosZero = Object.is(a, 0);
  const bPosZero = Object.is(b, 0);
  if ((aNegZero && bPosZero) || (aPosZero && bNegZero)) {
    if (signedZeroPolicy === "distinct")
      return {
        equal: false,
        reason: "signed-zero-mismatch",
        ulpDelta: 0,
        absDelta: 0,
        distance: {
          kind: "bit-exact",
          ulpDelta: "1",
          absDelta: "0",
          signedZeroDiff: true,
        },
        message: "Signed zero mismatch (-0 vs +0)",
      };
    return { equal: true, tolerated: true };
  }

  if (Object.is(a, b)) return { equal: true };

  if (policy.mode === "exact") {
    const ulp = floatUlpDistance({ a, b, precision: "f64" });
    const abs = Math.abs(a - b);
    return {
      equal: false,
      reason: "numeric-mismatch",
      ulpDelta: Number(ulp),
      absDelta: abs,
      distance: {
        kind: "bit-exact",
        ulpDelta: ulp.toString(),
        absDelta: String(abs),
      },
      message: "Numeric values differ under exact policy",
    };
  }

  if (policy.mode === "abs") {
    const absDelta = Math.abs(a - b);
    if (Number.isFinite(absDelta) && absDelta <= policy.epsilon)
      return { equal: true, tolerated: true };
    const ulp = floatUlpDistance({ a, b, precision: "f64" });
    return {
      equal: false,
      reason: "numeric-mismatch",
      ulpDelta: Number(ulp),
      absDelta,
      distance: {
        kind: "abs",
        ulpDelta: ulp.toString(),
        absDelta: String(absDelta),
      },
      message: `Absolute delta ${String(absDelta)} exceeds epsilon ${String(policy.epsilon)}`,
    };
  }

  const precision = policy.precision ?? "f64";
  const fa = precision === "f32" ? Math.fround(a) : a;
  const fb = precision === "f32" ? Math.fround(b) : b;
  if (!Number.isFinite(fa) || !Number.isFinite(fb))
    return {
      equal: false,
      reason: "f32-overflow",
      absDelta: Math.abs(a - b),
      distance: { kind: "incomparable", infinityInvolved: true },
      message: "Finite f64 value overflowed f32 range during ULP comparison",
    };
  if (
    precision === "f32" &&
    signedZeroPolicy === "distinct" &&
    ((Object.is(fa, -0) && Object.is(fb, 0)) ||
      (Object.is(fa, 0) && Object.is(fb, -0)))
  )
    return {
      equal: false,
      reason: "signed-zero-mismatch",
      ulpDelta: 0,
      absDelta: Math.abs(a - b),
      distance: {
        kind: "ulp",
        ulpDelta: "1",
        absDelta: String(Math.abs(a - b)),
        signedZeroDiff: true,
      },
      message: "Signed zero mismatch after f32 rounding (-0 vs +0)",
    };
  const dist = floatUlpDistance({ a: fa, b: fb, precision });
  if (dist <= BigInt(policy.maxUlps)) return { equal: true, tolerated: true };
  return {
    equal: false,
    reason: "numeric-mismatch",
    ulpDelta: Number(dist),
    absDelta: Math.abs(a - b),
    distance: {
      kind: "ulp",
      ulpDelta: dist.toString(),
      absDelta: String(Math.abs(a - b)),
    },
    message: `ULP delta ${dist.toString()} exceeds maxUlps ${String(policy.maxUlps)} (${precision})`,
  };
};

const DEFAULT_FIELD_EXACT_POLICY: SeamFieldFloatPolicy = {
  mode: "exact",
  signedZeroPolicy: "distinct",
  nanPolicy: "forbid",
  infinityPolicy: "exact",
};

export const compareIeee754Bits = (input: {
  readonly left: Ieee754Bits;
  readonly right: Ieee754Bits;
  readonly policy?: SeamFieldFloatPolicy;
}): SeamNumericComparison => {
  const { left, right } = input;
  const policy = input.policy ?? DEFAULT_FIELD_EXACT_POLICY;
  const hasRelaxReason = isNonBlankWellFormed(policy.reason);
  const bitsNanPolicy: SeamNanPolicy =
    hasRelaxReason &&
    (policy.nanPolicy === "bit-identical" ||
      policy.nanPolicy === "canonical-equal")
      ? policy.nanPolicy
      : "forbid";
  const infinityPolicy = policy.infinityPolicy ?? "exact";
  const bitsSignedZeroPolicy: SeamSignedZeroPolicy =
    hasRelaxReason && policy.signedZeroPolicy === "equivalent"
      ? "equivalent"
      : "distinct";

  const cl = classifyIeee754Bits(left);
  const cr = classifyIeee754Bits(right);
  const nanInvolved = cl === "nan" || cr === "nan";
  const infInvolved =
    cl === "pos-inf" ||
    cl === "neg-inf" ||
    cr === "pos-inf" ||
    cr === "neg-inf";
  const signedZeroDiff =
    (cl === "pos-zero" && cr === "neg-zero") ||
    (cl === "neg-zero" && cr === "pos-zero");

  if (left.kind !== right.kind)
    return {
      equal: false,
      reason: "width-mismatch",
      distance: {
        kind: "incomparable",
        ...(nanInvolved ? { nanInvolved: true } : {}),
        ...(infInvolved ? { infinityInvolved: true } : {}),
      },
      message: `IEEE-754 bit-width mismatch: ${left.kind} (${left.bits}) vs ${right.kind} (${right.bits})`,
    };

  if (nanInvolved) {
    if (bitsNanPolicy === "forbid")
      return {
        equal: false,
        reason: "nan-forbidden",
        distance: { kind: "incomparable", nanInvolved: true },
        message: "NaN value encountered under default forbid policy",
      };
    if (bitsNanPolicy === "bit-identical") {
      if (ieee754BitsEqual(left, right))
        return { equal: true, tolerated: true };
      return {
        equal: false,
        reason: "nan-mismatch",
        distance: { kind: "incomparable", nanInvolved: true },
        message: `NaN bit pattern mismatch: ${left.bits} vs ${right.bits}`,
      };
    }
    if (cl === "nan" && cr === "nan") return { equal: true, tolerated: true };
    return {
      equal: false,
      reason: "nan-mismatch",
      distance: { kind: "incomparable", nanInvolved: true },
      message: "NaN does not match non-NaN IEEE-754 value",
    };
  }

  if (infInvolved) {
    if (infinityPolicy === "forbid")
      return {
        equal: false,
        reason: "infinity-forbidden",
        distance: { kind: "incomparable", infinityInvolved: true },
        message: "Infinity value encountered under forbid policy",
      };
    if (ieee754BitsEqual(left, right)) return { equal: true };
    return {
      equal: false,
      reason: "infinity-mismatch",
      distance: { kind: "incomparable", infinityInvolved: true },
      message: `Infinity mismatch: ${left.bits} vs ${right.bits}`,
    };
  }

  if (signedZeroDiff) {
    if (bitsSignedZeroPolicy === "distinct")
      return {
        equal: false,
        reason: "signed-zero-mismatch",
        ulpDelta: 1,
        absDelta: 0,
        distance: {
          kind: "bit-exact",
          ulpDelta: "1",
          absDelta: "0",
          signedZeroDiff: true,
        },
        message: `Signed zero bit mismatch (${left.bits} vs ${right.bits})`,
      };
    return { equal: true, tolerated: true };
  }

  if (ieee754BitsEqual(left, right)) return { equal: true };

  const ulp = ieee754BitsUlpDistance(left, right);
  const absDelta = Math.abs(
    ieee754BitsToNumber(left) - ieee754BitsToNumber(right)
  );
  const ulpText = ulp === undefined ? undefined : ulp.toString();

  if (policy.mode === "exact") {
    return {
      equal: false,
      reason: "numeric-mismatch",
      ...(ulp === undefined ? {} : { ulpDelta: Number(ulp) }),
      ...(Number.isFinite(absDelta) ? { absDelta } : {}),
      distance: {
        kind: ulp === undefined ? "incomparable" : "bit-exact",
        ...(ulpText === undefined ? {} : { ulpDelta: ulpText }),
        absDelta: String(absDelta),
      },
      message: `Bit-exact IEEE-754 mismatch (${left.kind}): ${left.bits} vs ${right.bits}`,
    };
  }

  if (policy.mode === "ulp") {
    if (policy.precision !== undefined && left.kind !== policy.precision)
      return {
        equal: false,
        reason: "precision-mismatch",
        ...(ulp === undefined ? {} : { ulpDelta: Number(ulp) }),
        ...(Number.isFinite(absDelta) ? { absDelta } : {}),
        distance: {
          kind: "incomparable",
          ...(ulpText === undefined ? {} : { ulpDelta: ulpText }),
          absDelta: String(absDelta),
        },
        message: `ULP tolerance requires ${policy.precision} but value is ${left.kind}`,
      };
    if (ulp !== undefined && ulp <= BigInt(policy.maxUlps))
      return { equal: true, tolerated: true };
    return {
      equal: false,
      reason: "numeric-mismatch",
      ...(ulp === undefined ? {} : { ulpDelta: Number(ulp) }),
      ...(Number.isFinite(absDelta) ? { absDelta } : {}),
      distance: {
        kind: ulp === undefined ? "incomparable" : "ulp",
        ...(ulpText === undefined ? {} : { ulpDelta: ulpText }),
        absDelta: String(absDelta),
      },
      message: `IEEE-754 ULP distance ${ulpText ?? "incomparable"} exceeds maxUlps ${String(policy.maxUlps)} (${left.kind})`,
    };
  }

  if (policy.epsilon === 0)
    return {
      equal: false,
      reason: "numeric-mismatch",
      ...(ulp === undefined ? {} : { ulpDelta: Number(ulp) }),
      ...(Number.isFinite(absDelta) ? { absDelta } : {}),
      distance: {
        kind: ulp === undefined ? "incomparable" : "abs",
        ...(ulpText === undefined ? {} : { ulpDelta: ulpText }),
        absDelta: String(absDelta),
      },
      message: `Zero epsilon requires bit-exact match: ${left.bits} vs ${right.bits}`,
    };

  if (Number.isFinite(absDelta) && absDelta <= policy.epsilon)
    return { equal: true, tolerated: true };

  return {
    equal: false,
    reason: "numeric-mismatch",
    ...(ulp === undefined ? {} : { ulpDelta: Number(ulp) }),
    ...(Number.isFinite(absDelta) ? { absDelta } : {}),
    distance: {
      kind: Number.isFinite(absDelta) ? "abs" : "incomparable",
      ...(ulpText === undefined ? {} : { ulpDelta: ulpText }),
      absDelta: String(absDelta),
    },
    message: `IEEE-754 abs delta ${String(absDelta)} exceeds epsilon ${String(policy.epsilon)}`,
  };
};

const encodeJsonString = S.encodeSync(S.fromJsonString(S.String));
const isSurrogateCode = Num.between({ minimum: 0xd800, maximum: 0xdfff });

const escapeStringCanonical = (s: string): string => {
  if (s.isWellFormed()) return encodeJsonString(s);
  let out = '"';
  for (let i = 0; i < s.length; i += 1) {
    const code = Option.getOrElse(Str.charCodeAt(i)(s), () => -1);
    if (code === 0x22) out += '\\"';
    else if (code === 0x5c) out += "\\\\";
    else if (code < 0x20 || isSurrogateCode(code))
      out += `\\u${Str.padStart(4, "0")(code.toString(16))}`;
    else out += s[i] ?? "";
  }
  return `${out}"`;
};

const encodeNumberCanonical = (n: number): string => {
  if (Number.isNaN(n)) return '["n","NaN"]';
  if (!Number.isFinite(n))
    return n > 0 ? '["n","Infinity"]' : '["n","-Infinity"]';
  if (Object.is(n, -0)) return '["n","-0"]';
  return `["n",${String(n)}]`;
};

const encodeValueInternal = (
  v: unknown,
  depth: number,
  seen: Set<object>
): string => {
  if (depth > MAX_SEAM_VALUE_DEPTH) return '["err","max-depth"]';
  if (v === undefined) return '["u"]';
  if (v === null) return '["z"]';
  if (typeof v === "boolean") return v ? '["b",true]' : '["b",false]';
  if (typeof v === "number") return encodeNumberCanonical(v);
  if (typeof v === "bigint") return `["i","${v.toString()}"]`;
  if (typeof v === "string") return `["s",${escapeStringCanonical(v)}]`;
  if (typeof v !== "object") return `["x",${escapeStringCanonical(typeof v)}]`;
  if (seen.has(v)) return '["err","cycle"]';
  if (Arr.isArray(v)) {
    seen.add(v);
    const items = Arr.map(v, (item: unknown) =>
      encodeValueInternal(item, depth + 1, seen)
    );
    seen.delete(v);
    return `["a",[${Arr.join(items, ",")}]]`;
  }
  if (!isPlainRecord(v))
    return `["x",${escapeStringCanonical(Object.prototype.toString.call(v))}]`;
  if (isIeee754BitsTag(v)) {
    const decoded = decodeIeee754Bits(v);
    if (Result.isFailure(decoded)) return '["err","invalid-ieee754"]';
    return `["ieee754","${decoded.success.kind}","${decoded.success.bits}"]`;
  }
  seen.add(v);
  const entries = Arr.map(
    ownKeysSorted(v),
    (k) =>
      `[${escapeStringCanonical(k)},${encodeValueInternal(v[k], depth + 1, seen)}]`
  );
  seen.delete(v);
  return `["o",[${Arr.join(entries, ",")}]]`;
};

export const encodeSeamValue = (v: unknown): string =>
  encodeValueInternal(v, 0, new Set<object>());

export const digestSeamValue: {
  (v: unknown): (tag: string) => Sha256Digest;
  (tag: string, v: unknown): Sha256Digest;
} = dual(2, (tag: string, v: unknown): Sha256Digest =>
  sha256Digest(`["proofseam:${tag}",${encodeSeamValue(v)}]`)
);

const IDENT = /^[A-Za-z_$][A-Za-z0-9_$]*$/u;

const formatChildPath = (parent: string, key: string): string => {
  if (!IDENT.test(key)) return `${parent}[${escapeStringCanonical(key)}]`;
  return parent === "" ? key : `${parent}.${key}`;
};

const ROOT_CONTAINER_PREFIX_RE = /^(?:state|events|actions)(?:\.|(?=\[))/u;

const stripRootContainerPrefix = (fieldPath: string): string =>
  Str.replace(ROOT_CONTAINER_PREFIX_RE, "")(fieldPath);

const policyAtPath = (
  policy: SeamFloatPolicy,
  fieldPath: string
): SeamFieldFloatPolicy => {
  const overrides = policy.fieldPolicies;
  if (overrides !== undefined && Rec.has(overrides, fieldPath)) {
    const hit = overrides[fieldPath];
    if (hit !== undefined) return hit;
  }
  const stripped = stripRootContainerPrefix(fieldPath);
  if (
    stripped !== fieldPath &&
    stripped.length > 0 &&
    overrides !== undefined &&
    Rec.has(overrides, stripped)
  ) {
    const hit = overrides[stripped];
    if (hit !== undefined) return hit;
  }
  return {
    mode: "exact",
    signedZeroPolicy: "distinct",
    nanPolicy: "forbid",
    infinityPolicy: policy.infinityPolicy ?? "exact",
  };
};

export interface SeamValueDiff {
  readonly path: string;
  readonly kind:
    | "numeric"
    | "type-mismatch"
    | "value-mismatch"
    | "array-length-mismatch"
    | "missing-key"
    | "malformed-ieee754"
    | "unsupported-value";
  readonly leftEncoded: string;
  readonly rightEncoded: string;
  readonly ulpDelta?: number;
  readonly absDelta?: number;
  readonly distance?: SeamDistance;
  readonly message: string;
}

const valueKind = (v: unknown): string => {
  if (v === null) return "null";
  if (v === undefined) return "undefined";
  if (Arr.isArray(v)) return "array";
  if (typeof v === "object")
    return isPlainRecord(v) ? "object" : "non-plain-object";
  return typeof v;
};

const compareInternal = (
  left: unknown,
  right: unknown,
  path: string,
  policy: SeamFloatPolicy,
  depth: number,
  leftSeen: Set<object>,
  rightSeen: Set<object>,
  toleratedPaths?: Array<string>
): SeamValueDiff | undefined => {
  if (depth > MAX_SEAM_VALUE_DEPTH)
    return {
      path,
      kind: "unsupported-value",
      leftEncoded: '["err","max-depth"]',
      rightEncoded: '["err","max-depth"]',
      message: `Maximum comparison depth (${String(MAX_SEAM_VALUE_DEPTH)}) exceeded`,
    };

  const leftTag = isIeee754BitsTag(left);
  const rightTag = isIeee754BitsTag(right);
  if (leftTag || rightTag) {
    if (leftTag) {
      const decL = decodeIeee754Bits(left);
      if (Result.isFailure(decL))
        return {
          path,
          kind: "malformed-ieee754",
          leftEncoded: encodeSeamValue(left),
          rightEncoded: encodeSeamValue(right),
          distance: { kind: "incomparable" },
          message: `Malformed IEEE-754 left value at ${path}: ${decL.failure}`,
        };
      if (!rightTag)
        return {
          path,
          kind: "type-mismatch",
          leftEncoded: encodeSeamValue(decL.success),
          rightEncoded: encodeSeamValue(right),
          distance: { kind: "incomparable" },
          message: `Type mismatch at ${path}: ieee754 vs ${valueKind(right)}`,
        };
      const decR = decodeIeee754Bits(right);
      if (Result.isFailure(decR))
        return {
          path,
          kind: "malformed-ieee754",
          leftEncoded: encodeSeamValue(decL.success),
          rightEncoded: encodeSeamValue(right),
          distance: { kind: "incomparable" },
          message: `Malformed IEEE-754 right value at ${path}: ${decR.failure}`,
        };
      const cmp = compareIeee754Bits({
        left: decL.success,
        right: decR.success,
        policy: policyAtPath(policy, path),
      });
      if (cmp.equal) {
        if (cmp.tolerated === true && toleratedPaths !== undefined)
          toleratedPaths.push(path);
        return undefined;
      }
      return {
        path,
        kind: "numeric",
        leftEncoded: encodeSeamValue(decL.success),
        rightEncoded: encodeSeamValue(decR.success),
        ...(cmp.ulpDelta === undefined ? {} : { ulpDelta: cmp.ulpDelta }),
        ...(cmp.absDelta === undefined ? {} : { absDelta: cmp.absDelta }),
        ...(cmp.distance === undefined ? {} : { distance: cmp.distance }),
        message: cmp.message,
      };
    }
    const decR = decodeIeee754Bits(right);
    if (Result.isFailure(decR))
      return {
        path,
        kind: "malformed-ieee754",
        leftEncoded: encodeSeamValue(left),
        rightEncoded: encodeSeamValue(right),
        distance: { kind: "incomparable" },
        message: `Malformed IEEE-754 right value at ${path}: ${decR.failure}`,
      };
    return {
      path,
      kind: "type-mismatch",
      leftEncoded: encodeSeamValue(left),
      rightEncoded: encodeSeamValue(decR.success),
      distance: { kind: "incomparable" },
      message: `Type mismatch at ${path}: ${valueKind(left)} vs ieee754`,
    };
  }

  if (typeof left === "number" && typeof right === "number") {
    const cmp = compareSeamNumbers({
      left,
      right,
      policy: policyAtPath(policy, path),
    });
    if (cmp.equal) {
      if (cmp.tolerated === true && toleratedPaths !== undefined)
        toleratedPaths.push(path);
      return undefined;
    }
    return {
      path,
      kind: "numeric",
      leftEncoded: encodeSeamValue(left),
      rightEncoded: encodeSeamValue(right),
      ...(cmp.ulpDelta === undefined ? {} : { ulpDelta: cmp.ulpDelta }),
      ...(cmp.absDelta === undefined ? {} : { absDelta: cmp.absDelta }),
      ...(cmp.distance === undefined ? {} : { distance: cmp.distance }),
      message: cmp.message,
    };
  }

  const lk = valueKind(left);
  const rk = valueKind(right);
  if (
    lk === "non-plain-object" ||
    rk === "non-plain-object" ||
    lk === "function" ||
    rk === "function" ||
    lk === "symbol" ||
    rk === "symbol"
  )
    return {
      path,
      kind: "unsupported-value",
      leftEncoded: encodeSeamValue(left),
      rightEncoded: encodeSeamValue(right),
      message: `Unsupported value kind in seam comparison (${lk} vs ${rk})`,
    };

  if (lk !== rk)
    return {
      path,
      kind: "type-mismatch",
      leftEncoded: encodeSeamValue(left),
      rightEncoded: encodeSeamValue(right),
      message: `Type mismatch: ${lk} vs ${rk}`,
    };

  if (Arr.isArray(left) && Arr.isArray(right)) {
    if (leftSeen.has(left) || rightSeen.has(right))
      return {
        path,
        kind: "unsupported-value",
        leftEncoded: '["err","cycle"]',
        rightEncoded: '["err","cycle"]',
        message: "Cyclic array encountered during seam comparison",
      };
    leftSeen.add(left);
    rightSeen.add(right);
    const minLen = Math.min(left.length, right.length);
    for (let i = 0; i < minLen; i += 1) {
      const diff = compareInternal(
        left[i],
        right[i],
        `${path}[${String(i)}]`,
        policy,
        depth + 1,
        leftSeen,
        rightSeen,
        toleratedPaths
      );
      if (diff !== undefined) {
        leftSeen.delete(left);
        rightSeen.delete(right);
        return diff;
      }
    }
    leftSeen.delete(left);
    rightSeen.delete(right);
    if (left.length !== right.length)
      return {
        path: formatChildPath(path, "length"),
        kind: "array-length-mismatch",
        leftEncoded: encodeSeamValue(left.length),
        rightEncoded: encodeSeamValue(right.length),
        message: `Array length mismatch: ${String(left.length)} vs ${String(right.length)}`,
      };
    return undefined;
  }

  if (isPlainRecord(left) && isPlainRecord(right)) {
    if (leftSeen.has(left) || rightSeen.has(right))
      return {
        path,
        kind: "unsupported-value",
        leftEncoded: '["err","cycle"]',
        rightEncoded: '["err","cycle"]',
        message: "Cyclic object encountered during seam comparison",
      };
    leftSeen.add(left);
    rightSeen.add(right);
    const allKeys = Arr.sort(
      Arr.dedupe([...Rec.keys(left), ...Rec.keys(right)]),
      Order.String
    );
    for (const key of allKeys) {
      const childPath = formatChildPath(path, key);
      const hasL = Rec.has(left, key);
      const hasR = Rec.has(right, key);
      if (hasL !== hasR) {
        leftSeen.delete(left);
        rightSeen.delete(right);
        return {
          path: childPath,
          kind: "missing-key",
          leftEncoded: hasL ? encodeSeamValue(left[key]) : '["missing"]',
          rightEncoded: hasR ? encodeSeamValue(right[key]) : '["missing"]',
          message: hasL
            ? `Missing key ${key} on right value`
            : `Missing key ${key} on left value`,
        };
      }
      const diff = compareInternal(
        left[key],
        right[key],
        childPath,
        policy,
        depth + 1,
        leftSeen,
        rightSeen,
        toleratedPaths
      );
      if (diff !== undefined) {
        leftSeen.delete(left);
        rightSeen.delete(right);
        return diff;
      }
    }
    leftSeen.delete(left);
    rightSeen.delete(right);
    return undefined;
  }

  if (Object.is(left, right)) return undefined;
  return {
    path,
    kind: "value-mismatch",
    leftEncoded: encodeSeamValue(left),
    rightEncoded: encodeSeamValue(right),
    message: "Primitive values differ",
  };
};

export const compareSeamValues = (input: {
  readonly left: unknown;
  readonly right: unknown;
  readonly policy?: SeamFloatPolicy;
  readonly rootPath?: string;
}): SeamValueDiff | undefined =>
  compareInternal(
    input.left,
    input.right,
    input.rootPath ?? "value",
    input.policy ?? EXACT_SEAM_FLOAT_POLICY,
    0,
    new Set<object>(),
    new Set<object>()
  );

export const compareSeamValuesDetailed = (input: {
  readonly left: unknown;
  readonly right: unknown;
  readonly policy?: SeamFloatPolicy;
  readonly rootPath?: string;
}): {
  readonly diff: SeamValueDiff | undefined;
  readonly toleratedPaths: ReadonlyArray<string>;
} => {
  const toleratedPaths: Array<string> = [];
  const diff = compareInternal(
    input.left,
    input.right,
    input.rootPath ?? "value",
    input.policy ?? EXACT_SEAM_FLOAT_POLICY,
    0,
    new Set<object>(),
    new Set<object>(),
    toleratedPaths
  );
  return { diff, toleratedPaths };
};

export const extractEntityAndField = (
  fieldPath: string
): { readonly entity: string; readonly field: string } => {
  const clean = stripRootContainerPrefix(fieldPath);
  const dot = Str.indexOf(".")(clean);
  if (Option.isSome(dot) && dot.value > 0 && dot.value < clean.length - 1) {
    return {
      entity: Str.slice(0, dot.value)(clean),
      field: Str.slice(dot.value + 1)(clean),
    };
  }
  return {
    entity: "<root>",
    field: clean.length > 0 ? clean : fieldPath,
  };
};

const cloneInternal = (
  v: unknown,
  depth: number,
  seen: Set<object>
): unknown => {
  if (depth > MAX_SEAM_VALUE_DEPTH) return v;
  if (typeof v !== "object" || v === null) return v;
  if (seen.has(v)) return v;
  if (Arr.isArray(v)) {
    seen.add(v);
    const out = Arr.map(v, (item: unknown) =>
      cloneInternal(item, depth + 1, seen)
    );
    seen.delete(v);
    return out;
  }
  if (!isPlainRecord(v)) return v;
  seen.add(v);
  const out: SeamRec = {};
  for (const key of Rec.keys(v)) {
    Object.defineProperty(out, key, {
      value: cloneInternal(v[key], depth + 1, seen),
      enumerable: true,
      configurable: true,
      writable: true,
    });
  }
  seen.delete(v);
  return out;
};

export const cloneSeamValue = (v: unknown): unknown =>
  cloneInternal(v, 0, new Set<object>());

export const safeErrorText = (err: unknown): string => {
  if (err instanceof Error && isNonBlankWellFormed(err.message))
    return err.message;
  if (isNonBlankWellFormed(err)) return err;
  const rendered = Result.try(() => String(err));
  if (Result.isSuccess(rendered) && isNonBlankWellFormed(rendered.success))
    return rendered.success;
  return "unexpected runtime error";
};
