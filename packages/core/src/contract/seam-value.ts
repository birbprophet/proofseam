import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { seamValueCompareOps } from "./seam-value-compare.ts";
import {
  classifyIeee754Bits,
  DEFAULT_FIELD_EXACT_POLICY,
  EXACT_SEAM_FLOAT_POLICY,
  F32_HEX_RE,
  F64_HEX_RE,
  type Ieee754Bits,
  ieee754BitsEqual,
  isExactFieldKey,
  isIeee754BitsTag,
  isNonBlankWellFormed,
  isPlainRecord,
  MAX_SEAM_VALUE_DEPTH,
  ownKeysSorted,
  type SeamFieldFloatPolicy,
  type SeamFloatPolicy,
  type SeamNanPolicy,
  type SeamNumericComparison,
  type SeamSignedZeroPolicy,
  type SeamValueDiff,
  seamValueSchemaOps,
} from "./seam-value-schema.ts";
import { type Sha256Digest, sha256Digest } from "./text.ts";

export {
  classifyIeee754Bits,
  cloneSeamValue,
  encodeIeee754F32,
  encodeIeee754F64,
  EXACT_SEAM_FLOAT_POLICY,
  ExactSeamFieldKey,
  floatUlpDistance,
  Ieee754Bits,
  ieee754BitsEqual,
  Ieee754BitsF32,
  Ieee754BitsF64,
  ieee754BitsToNumber,
  ieee754BitsUlpDistance,
  Ieee754Class,
  isExactFieldKey,
  isIeee754BitsTag,
  isNonBlankWellFormed,
  isPlainRecord,
  isSafePos,
  isSafeSeed,
  MAX_SEAM_VALUE_DEPTH,
  NonBlankWellFormedString,
  ownKeysSorted,
  safeErrorText,
  SeamDistance,
  SeamFieldFloatPolicy,
  SeamFloatPolicy,
  SeamFloatPrecision,
  SeamInfinityPolicy,
  SeamNanPolicy,
  type SeamNumericComparison,
  type SeamRec,
  SeamSeed,
  SeamSignedZeroPolicy,
  type SeamValueDiff,
} from "./seam-value-schema.ts";

export const isSafeNat = (v: unknown): v is number =>
  typeof v === "number" &&
  Number.isSafeInteger(v) &&
  v >= 0 &&
  !Object.is(v, -0);

export const decodeIeee754Bits = (
  raw: unknown
): Result.Result<Ieee754Bits, string> => {
  const env = seamValueSchemaOps.parseIeee754Envelope(raw);
  if (Result.isFailure(env)) return Result.fail(env.failure);
  const { kind, bits, display } = env.success;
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

const validateFieldPolicy = (
  rawInput: unknown,
  label: string
): Result.Result<SeamFieldFloatPolicy, string> => {
  const parsed = seamValueCompareOps.parseFieldPolicyEdge(rawInput, label);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure);
  const { raw, sz, np, reason, edge } = parsed.success;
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
  const baseRes = validateFieldPolicy(
    seamValueSchemaOps.copyWithoutFieldPolicies(raw),
    "tolerance"
  );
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

  if (!Number.isFinite(a) || !Number.isFinite(b))
    return seamValueCompareOps.compareNonFiniteNumbers(a, b, infinityPolicy);

  if (
    (Object.is(a, -0) && Object.is(b, 0)) ||
    (Object.is(a, 0) && Object.is(b, -0))
  ) {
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
  if (policy.mode === "exact" || policy.mode === "abs")
    return seamValueCompareOps.compareExactOrAbsNumbers(a, b, policy);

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
  return seamValueCompareOps.compareUlpPostFround({
    a,
    b,
    fa,
    fb,
    precision,
    signedZeroPolicy,
    maxUlps: policy.maxUlps,
  });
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
    return seamValueCompareOps.widthMismatchResult(
      left,
      right,
      nanInvolved,
      infInvolved
    );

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

  if (infInvolved)
    return seamValueCompareOps.compareInfIeee754Bits(
      left,
      right,
      infinityPolicy
    );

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
  return seamValueCompareOps.compareFiniteIeee754Bits(left, right, policy);
};

const encodeValueInternal = (
  v: unknown,
  depth: number,
  seen: Set<object>
): string => {
  const nonRec = seamValueSchemaOps.encodeNonRecordValue(
    v,
    depth,
    seen,
    encodeValueInternal
  );
  if (nonRec !== undefined) return nonRec;
  if (!isPlainRecord(v)) return '["err","non-record"]';
  const rec = v;
  if (isIeee754BitsTag(rec)) {
    const decoded = decodeIeee754Bits(rec);
    if (Result.isFailure(decoded)) return '["err","invalid-ieee754"]';
    return `["ieee754","${decoded.success.kind}","${decoded.success.bits}"]`;
  }
  seen.add(rec);
  const entries = Arr.map(
    ownKeysSorted(rec),
    (k) =>
      `[${seamValueSchemaOps.escapeStringCanonical(k)},${encodeValueInternal(rec[k], depth + 1, seen)}]`
  );
  seen.delete(rec);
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
  if (leftTag || rightTag)
    return seamValueCompareOps.compareTaggedIeee754Pair({
      left,
      right,
      leftTag,
      rightTag,
      path,
      policy,
      toleratedPaths,
      decodeIeee754Bits,
      compareIeee754Bits,
      encodeSeamValue,
      policyAtPath,
    });

  if (typeof left === "number" && typeof right === "number")
    return seamValueCompareOps.formatNumericDiff({
      left,
      right,
      path,
      cmp: compareSeamNumbers({
        left,
        right,
        policy: policyAtPath(policy, path),
      }),
      toleratedPaths,
      encodeSeamValue,
    });

  const kindMismatch = seamValueCompareOps.checkUnsupportedOrKindMismatch({
    left,
    right,
    path,
    encodeSeamValue,
  });
  if (kindMismatch !== undefined) return kindMismatch;

  const compareChild = (l: unknown, r: unknown, childPath: string) =>
    compareInternal(
      l,
      r,
      childPath,
      policy,
      depth + 1,
      leftSeen,
      rightSeen,
      toleratedPaths
    );

  if (Arr.isArray(left) && Arr.isArray(right))
    return seamValueCompareOps.compareArrayPair({
      left,
      right,
      path,
      leftSeen,
      rightSeen,
      encodeSeamValue,
      compareChild,
    });

  if (isPlainRecord(left) && isPlainRecord(right)) {
    if (leftSeen.has(left) || rightSeen.has(right))
      return {
        path,
        kind: "unsupported-value",
        leftEncoded: '["err","cycle"]',
        rightEncoded: '["err","cycle"]',
        message: "Cyclic object encountered during seam comparison",
      };
    return seamValueCompareOps.compareRecordKeys({
      left,
      right,
      path,
      leftSeen,
      rightSeen,
      encodeSeamValue,
      compareChild,
    });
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
): { readonly entity: string; readonly field: string } =>
  seamValueSchemaOps.splitEntityAndField(
    stripRootContainerPrefix(fieldPath),
    fieldPath
  );
