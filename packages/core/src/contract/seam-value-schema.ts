import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { Nat, WellFormedString, WellFormedText } from "./text.ts";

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

type SeamRecValue =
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

export const F64_HEX_RE = /^[0-9a-f]{16}$/u;
export const F32_HEX_RE = /^[0-9a-f]{8}$/u;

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

export const isIeee754BitsTag = (v: unknown): boolean =>
  isPlainRecord(v) &&
  Rec.has(v, "kind") &&
  (v["kind"] === "f64" || v["kind"] === "f32");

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

const IDENT = /^[A-Za-z_$][A-Za-z0-9_$]*$/u;

const formatChildPath = (parent: string, key: string): string => {
  if (!IDENT.test(key)) return `${parent}[${escapeStringCanonical(key)}]`;
  return parent === "" ? key : `${parent}.${key}`;
};

const valueKind = (v: unknown): string => {
  if (v === null) return "null";
  if (v === undefined) return "undefined";
  if (Arr.isArray(v)) return "array";
  if (typeof v === "object")
    return isPlainRecord(v) ? "object" : "non-plain-object";
  return typeof v;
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

const isSignedZeroPolicy = (v: unknown): v is SeamSignedZeroPolicy =>
  v === "distinct" || v === "equivalent";

const isNanPolicy = (v: unknown): v is SeamNanPolicy =>
  v === "forbid" || v === "bit-identical" || v === "canonical-equal";

const isInfinityPolicy = (v: unknown): v is SeamInfinityPolicy =>
  v === "exact" || v === "forbid";

const encodeNonRecordValue = (
  v: unknown,
  depth: number,
  seen: Set<object>,
  encodeChild: (item: unknown, d: number, s: Set<object>) => string
): string | undefined => {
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
      encodeChild(item, depth + 1, seen)
    );
    seen.delete(v);
    return `["a",[${Arr.join(items, ",")}]]`;
  }
  if (!isPlainRecord(v))
    return `["x",${escapeStringCanonical(Object.prototype.toString.call(v))}]`;
  return undefined;
};

const copyWithoutFieldPolicies = (raw: SeamRec): SeamRec => {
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
  return baseCopy;
};

export const DEFAULT_FIELD_EXACT_POLICY: SeamFieldFloatPolicy = {
  mode: "exact",
  signedZeroPolicy: "distinct",
  nanPolicy: "forbid",
  infinityPolicy: "exact",
};

const ALLOWED_IEEE754_KEYS = new Set<string>(["kind", "bits", "display"]);

const parseIeee754Envelope = (
  raw: unknown
): Result.Result<
  {
    readonly kind: unknown;
    readonly bits: unknown;
    readonly display: string | undefined;
  },
  string
> => {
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
  return Result.succeed({ kind, bits, display });
};

const splitEntityAndField = (
  clean: string,
  fieldPath: string
): { readonly entity: string; readonly field: string } => {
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

export const seamValueSchemaOps = {
  isSignedZeroPolicy,
  isNanPolicy,
  isInfinityPolicy,
  escapeStringCanonical,
  encodeNumberCanonical,
  encodeNonRecordValue,
  copyWithoutFieldPolicies,
  parseIeee754Envelope,
  splitEntityAndField,
  formatChildPath,
  valueKind,
};
