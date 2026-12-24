import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { Nat, Sha256Digest, WellFormedString, sha256Digest } from "./text.ts";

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

export const isPlainRecord = (v: unknown): v is Record<string, unknown> => {
  if (typeof v !== "object" || v === null || Arr.isArray(v)) return false;
  const proto: unknown = Object.getPrototypeOf(v);
  return proto === Object.prototype || proto === null;
};

export const ownKeysSorted = (
  obj: Record<string, unknown>
): ReadonlyArray<string> => Arr.sort(Rec.keys(obj), Order.String);

export const SeamFloatPrecision = Lit(["f64", "f32"]);
export type SeamFloatPrecision = typeof SeamFloatPrecision.Type;

export const SeamSignedZeroPolicy = Lit(["distinct", "equivalent"]);
export type SeamSignedZeroPolicy = typeof SeamSignedZeroPolicy.Type;

export const SeamNanPolicy = Lit(["forbid", "canonical-equal"]);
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
  ...edgeFields,
};

const ulpPolicyFields = {
  mode: L("ulp"),
  maxUlps: Nat.check(
    S.makeFilter((n: number) => !Object.is(n, -0) || "maxUlps cannot be -0")
  ),
  precision: Opt(SeamFloatPrecision),
  ...edgeFields,
};

const absPolicyFields = {
  mode: L("abs"),
  epsilon: NonNegFinite,
  ...edgeFields,
};

export const SeamFieldFloatPolicy = U([
  St(exactPolicyFields),
  St(ulpPolicyFields),
  St(absPolicyFields),
]);
export type SeamFieldFloatPolicy = typeof SeamFieldFloatPolicy.Type;

const fieldOverrides = {
  fieldPolicies: Opt(S.Record(S.String, SeamFieldFloatPolicy)),
};

export const SeamFloatPolicy = U([
  St({ ...exactPolicyFields, ...fieldOverrides }),
  St({ ...ulpPolicyFields, ...fieldOverrides }),
  St({ ...absPolicyFields, ...fieldOverrides }),
]);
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
  v === "forbid" || v === "canonical-equal";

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
  if (sz !== undefined && !isSignedZeroPolicy(sz))
    return Result.fail(`${label}.signedZeroPolicy is invalid`);
  if (np !== undefined && !isNanPolicy(np))
    return Result.fail(`${label}.nanPolicy is invalid`);
  if (ip !== undefined && !isInfinityPolicy(ip))
    return Result.fail(`${label}.infinityPolicy is invalid`);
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
    return Result.succeed({ mode: "exact", ...edge });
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
    return Result.succeed({
      mode: "ulp",
      maxUlps,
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
    return Result.succeed({ mode: "abs", epsilon, ...edge });
  }
  return Result.fail(`${label}.mode must be exact, ulp, or abs`);
};

export const validateSeamFloatPolicy = (
  raw: unknown
): Result.Result<SeamFloatPolicy, string> => {
  if (raw === undefined) return Result.succeed(EXACT_SEAM_FLOAT_POLICY);
  if (!isPlainRecord(raw)) return Result.fail("tolerance must be an object");
  const baseCopy: Record<string, unknown> = {};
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
  if (Result.isFailure(baseRes)) return baseRes;
  if (!Rec.has(raw, "fieldPolicies") || raw["fieldPolicies"] === undefined)
    return Result.succeed(baseRes.success);
  const rawOverrides = raw["fieldPolicies"];
  if (!isPlainRecord(rawOverrides))
    return Result.fail("tolerance.fieldPolicies must be an object");
  const validated: Record<string, SeamFieldFloatPolicy> = {};
  for (const fieldKey of ownKeysSorted(rawOverrides)) {
    if (!isNonBlankWellFormed(fieldKey))
      return Result.fail("tolerance.fieldPolicies contains invalid field path");
    const entryRes = validateFieldPolicy(
      rawOverrides[fieldKey],
      `tolerance.fieldPolicies[${fieldKey}]`
    );
    if (Result.isFailure(entryRes)) return entryRes;
    Object.defineProperty(validated, fieldKey, {
      value: entryRes.success,
      enumerable: true,
      configurable: true,
      writable: true,
    });
  }
  return Result.succeed({
    ...baseRes.success,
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
  | { readonly equal: true }
  | {
      readonly equal: false;
      readonly reason:
        | "nan-forbidden"
        | "nan-mismatch"
        | "infinity-forbidden"
        | "infinity-mismatch"
        | "signed-zero-mismatch"
        | "f32-overflow"
        | "numeric-mismatch";
      readonly message: string;
      readonly ulpDelta?: number;
      readonly absDelta?: number;
    };

export const compareSeamNumbers = (input: {
  readonly left: number;
  readonly right: number;
  readonly policy: SeamFieldFloatPolicy;
}): SeamNumericComparison => {
  const { left: a, right: b, policy } = input;
  const nanPolicy = policy.nanPolicy ?? "forbid";
  const infinityPolicy = policy.infinityPolicy ?? "exact";
  const signedZeroPolicy = policy.signedZeroPolicy ?? "distinct";

  if (Number.isNaN(a) || Number.isNaN(b)) {
    if (nanPolicy === "forbid")
      return {
        equal: false,
        reason: "nan-forbidden",
        message: "NaN value encountered under forbid policy",
      };
    if (Number.isNaN(a) && Number.isNaN(b)) return { equal: true };
    return {
      equal: false,
      reason: "nan-mismatch",
      message: "NaN does not match non-NaN numeric value",
    };
  }

  if (!Number.isFinite(a) || !Number.isFinite(b)) {
    if (infinityPolicy === "forbid")
      return {
        equal: false,
        reason: "infinity-forbidden",
        message: "Infinity value encountered under forbid policy",
      };
    if (a === b) return { equal: true };
    return {
      equal: false,
      reason: "infinity-mismatch",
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
        message: "Signed zero mismatch (-0 vs +0)",
      };
    return { equal: true };
  }

  if (Object.is(a, b)) return { equal: true };

  if (policy.mode === "exact") {
    return {
      equal: false,
      reason: "numeric-mismatch",
      ulpDelta: Number(floatUlpDistance({ a, b, precision: "f64" })),
      absDelta: Math.abs(a - b),
      message: "Numeric values differ under exact policy",
    };
  }

  if (policy.mode === "abs") {
    const absDelta = Math.abs(a - b);
    if (Number.isFinite(absDelta) && absDelta <= policy.epsilon)
      return { equal: true };
    return {
      equal: false,
      reason: "numeric-mismatch",
      ulpDelta: Number(floatUlpDistance({ a, b, precision: "f64" })),
      absDelta,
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
      message: "Signed zero mismatch after f32 rounding (-0 vs +0)",
    };
  const dist = floatUlpDistance({ a: fa, b: fb, precision });
  if (dist <= BigInt(policy.maxUlps)) return { equal: true };
  return {
    equal: false,
    reason: "numeric-mismatch",
    ulpDelta: Number(dist),
    absDelta: Math.abs(a - b),
    message: `ULP delta ${dist.toString()} exceeds maxUlps ${String(policy.maxUlps)} (${precision})`,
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

const policyAtPath = (
  policy: SeamFloatPolicy,
  fieldPath: string
): SeamFieldFloatPolicy => {
  const overrides = policy.fieldPolicies;
  if (overrides !== undefined && Rec.has(overrides, fieldPath)) {
    const hit = overrides[fieldPath];
    if (hit !== undefined) return hit;
  }
  const stripped = Str.replace(/^(?:state|events|actions)\.?/u, "")(fieldPath);
  if (
    stripped !== fieldPath &&
    overrides !== undefined &&
    Rec.has(overrides, stripped)
  ) {
    const hit = overrides[stripped];
    if (hit !== undefined) return hit;
  }
  return policy;
};

export interface SeamValueDiff {
  readonly path: string;
  readonly kind:
    | "numeric"
    | "type-mismatch"
    | "value-mismatch"
    | "array-length-mismatch"
    | "missing-key"
    | "unsupported-value";
  readonly leftEncoded: string;
  readonly rightEncoded: string;
  readonly ulpDelta?: number;
  readonly absDelta?: number;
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
  rightSeen: Set<object>
): SeamValueDiff | undefined => {
  if (depth > MAX_SEAM_VALUE_DEPTH)
    return {
      path,
      kind: "unsupported-value",
      leftEncoded: '["err","max-depth"]',
      rightEncoded: '["err","max-depth"]',
      message: `Maximum comparison depth (${String(MAX_SEAM_VALUE_DEPTH)}) exceeded`,
    };

  if (typeof left === "number" && typeof right === "number") {
    const cmp = compareSeamNumbers({
      left,
      right,
      policy: policyAtPath(policy, path),
    });
    if (cmp.equal) return undefined;
    return {
      path,
      kind: "numeric",
      leftEncoded: encodeSeamValue(left),
      rightEncoded: encodeSeamValue(right),
      ...(cmp.ulpDelta === undefined ? {} : { ulpDelta: cmp.ulpDelta }),
      ...(cmp.absDelta === undefined ? {} : { absDelta: cmp.absDelta }),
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
        rightSeen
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
        rightSeen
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
  const out: Record<string, unknown> = {};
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
