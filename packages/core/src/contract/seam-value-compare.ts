import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";

import {
  floatUlpDistance,
  type Ieee754Bits,
  ieee754BitsEqual,
  ieee754BitsToNumber,
  ieee754BitsUlpDistance,
  isNonBlankWellFormed,
  type SeamFieldFloatPolicy,
  type SeamFloatPolicy,
  type SeamFloatPrecision,
  type SeamInfinityPolicy,
  type SeamNanPolicy,
  type SeamNumericComparison,
  type SeamSignedZeroPolicy,
  type SeamValueDiff,
  seamValueSchemaOps,
} from "./seam-value-schema.ts";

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

const parseFieldPolicyEdge = (
  raw: unknown,
  label: string
): Result.Result<
  {
    readonly raw: Record<string, unknown>;
    readonly sz: SeamSignedZeroPolicy | undefined;
    readonly np: SeamNanPolicy | undefined;
    readonly ip: SeamInfinityPolicy | undefined;
    readonly reason: string | undefined;
    readonly edge: {
      readonly signedZeroPolicy?: SeamSignedZeroPolicy;
      readonly nanPolicy?: SeamNanPolicy;
      readonly infinityPolicy?: SeamInfinityPolicy;
    };
  },
  string
> => {
  if (
    typeof raw !== "object" ||
    raw === null ||
    Arr.isArray(raw) ||
    (Object.getPrototypeOf(raw) !== Object.prototype &&
      Object.getPrototypeOf(raw) !== null)
  )
    return Result.fail(`${label} must be an object`);
  const rec = raw as Record<string, unknown>;
  for (const key of Rec.keys(rec)) {
    if (!ALLOWED_FIELD_POLICY_KEYS.has(key))
      return Result.fail(`${label} has unknown property ${key}`);
  }
  const sz = Rec.has(rec, "signedZeroPolicy")
    ? rec["signedZeroPolicy"]
    : undefined;
  const np = Rec.has(rec, "nanPolicy") ? rec["nanPolicy"] : undefined;
  const ip = Rec.has(rec, "infinityPolicy") ? rec["infinityPolicy"] : undefined;
  const reason = Rec.has(rec, "reason") ? rec["reason"] : undefined;
  if (sz !== undefined && !seamValueSchemaOps.isSignedZeroPolicy(sz))
    return Result.fail(`${label}.signedZeroPolicy is invalid`);
  if (np !== undefined && !seamValueSchemaOps.isNanPolicy(np))
    return Result.fail(`${label}.nanPolicy is invalid`);
  if (ip !== undefined && !seamValueSchemaOps.isInfinityPolicy(ip))
    return Result.fail(`${label}.infinityPolicy is invalid`);
  if (reason !== undefined && !isNonBlankWellFormed(reason))
    return Result.fail(`${label}.reason must be a non-empty non-blank string`);
  return Result.succeed({
    raw: rec,
    sz,
    np,
    ip,
    reason,
    edge: {
      ...(sz === undefined ? {} : { signedZeroPolicy: sz }),
      ...(np === undefined ? {} : { nanPolicy: np }),
      ...(ip === undefined ? {} : { infinityPolicy: ip }),
    },
  });
};

const compareNonFiniteNumbers = (
  a: number,
  b: number,
  infinityPolicy: SeamInfinityPolicy
): SeamNumericComparison => {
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
};

const compareUlpPostFround = (i: {
  readonly a: number;
  readonly b: number;
  readonly fa: number;
  readonly fb: number;
  readonly precision: SeamFloatPrecision;
  readonly signedZeroPolicy: SeamSignedZeroPolicy;
  readonly maxUlps: number;
}): SeamNumericComparison => {
  const { a, b, fa, fb, precision, signedZeroPolicy, maxUlps } = i;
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
  if (dist <= BigInt(maxUlps)) return { equal: true, tolerated: true };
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
    message: `ULP delta ${dist.toString()} exceeds maxUlps ${String(maxUlps)} (${precision})`,
  };
};

const compareInfIeee754Bits = (
  left: Ieee754Bits,
  right: Ieee754Bits,
  infinityPolicy: SeamInfinityPolicy
): SeamNumericComparison => {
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
};

const compareFiniteIeee754Bits = (
  left: Ieee754Bits,
  right: Ieee754Bits,
  policy: SeamFieldFloatPolicy
): SeamNumericComparison => {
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

const compareExactOrAbsNumbers = (
  a: number,
  b: number,
  policy: Extract<SeamFieldFloatPolicy, { readonly mode: "exact" | "abs" }>
): SeamNumericComparison => {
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
};

const compareTaggedIeee754Pair = (i: {
  readonly left: unknown;
  readonly right: unknown;
  readonly leftTag: boolean;
  readonly rightTag: boolean;
  readonly path: string;
  readonly policy: SeamFloatPolicy;
  readonly toleratedPaths: Array<string> | undefined;
  readonly decodeIeee754Bits: (
    raw: unknown
  ) => Result.Result<Ieee754Bits, string>;
  readonly compareIeee754Bits: (input: {
    readonly left: Ieee754Bits;
    readonly right: Ieee754Bits;
    readonly policy?: SeamFieldFloatPolicy;
  }) => SeamNumericComparison;
  readonly encodeSeamValue: (v: unknown) => string;
  readonly policyAtPath: (
    policy: SeamFloatPolicy,
    fieldPath: string
  ) => SeamFieldFloatPolicy;
}): SeamValueDiff | undefined => {
  const {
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
  } = i;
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
        message: `Type mismatch at ${path}: ieee754 vs ${seamValueSchemaOps.valueKind(right)}`,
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
    message: `Type mismatch at ${path}: ${seamValueSchemaOps.valueKind(left)} vs ieee754`,
  };
};

const compareArrayPair = (i: {
  readonly left: ReadonlyArray<unknown>;
  readonly right: ReadonlyArray<unknown>;
  readonly path: string;
  readonly leftSeen: Set<object>;
  readonly rightSeen: Set<object>;
  readonly encodeSeamValue: (v: unknown) => string;
  readonly compareChild: (
    l: unknown,
    r: unknown,
    childPath: string
  ) => SeamValueDiff | undefined;
}): SeamValueDiff | undefined => {
  const { left, right, path, leftSeen, rightSeen, encodeSeamValue } = i;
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
  for (let idx = 0; idx < minLen; idx += 1) {
    const diff = i.compareChild(
      left[idx],
      right[idx],
      `${path}[${String(idx)}]`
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
      path: seamValueSchemaOps.formatChildPath(path, "length"),
      kind: "array-length-mismatch",
      leftEncoded: encodeSeamValue(left.length),
      rightEncoded: encodeSeamValue(right.length),
      message: `Array length mismatch: ${String(left.length)} vs ${String(right.length)}`,
    };
  return undefined;
};

const compareRecordKeys = (i: {
  readonly left: Record<string, unknown>;
  readonly right: Record<string, unknown>;
  readonly path: string;
  readonly leftSeen: Set<object>;
  readonly rightSeen: Set<object>;
  readonly encodeSeamValue: (v: unknown) => string;
  readonly compareChild: (
    l: unknown,
    r: unknown,
    childPath: string
  ) => SeamValueDiff | undefined;
}): SeamValueDiff | undefined => {
  const { left, right, path, leftSeen, rightSeen, encodeSeamValue } = i;
  leftSeen.add(left);
  rightSeen.add(right);
  const allKeys = Arr.sort(
    Arr.dedupe([...Rec.keys(left), ...Rec.keys(right)]),
    Order.String
  );
  for (const key of allKeys) {
    const childPath = seamValueSchemaOps.formatChildPath(path, key);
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
    const diff = i.compareChild(left[key], right[key], childPath);
    if (diff !== undefined) {
      leftSeen.delete(left);
      rightSeen.delete(right);
      return diff;
    }
  }
  leftSeen.delete(left);
  rightSeen.delete(right);
  return undefined;
};

const widthMismatchResult = (
  left: Ieee754Bits,
  right: Ieee754Bits,
  nanInvolved: boolean,
  infInvolved: boolean
): SeamNumericComparison => ({
  equal: false,
  reason: "width-mismatch",
  distance: {
    kind: "incomparable",
    ...(nanInvolved ? { nanInvolved: true } : {}),
    ...(infInvolved ? { infinityInvolved: true } : {}),
  },
  message: `IEEE-754 bit-width mismatch: ${left.kind} (${left.bits}) vs ${right.kind} (${right.bits})`,
});

const checkUnsupportedOrKindMismatch = (i: {
  readonly left: unknown;
  readonly right: unknown;
  readonly path: string;
  readonly encodeSeamValue: (v: unknown) => string;
}): SeamValueDiff | undefined => {
  const { left, right, path, encodeSeamValue } = i;
  const lk = seamValueSchemaOps.valueKind(left);
  const rk = seamValueSchemaOps.valueKind(right);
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
  return undefined;
};

const formatNumericDiff = (i: {
  readonly left: number;
  readonly right: number;
  readonly path: string;
  readonly cmp: SeamNumericComparison;
  readonly toleratedPaths: Array<string> | undefined;
  readonly encodeSeamValue: (v: unknown) => string;
}): SeamValueDiff | undefined => {
  const { left, right, path, cmp, toleratedPaths, encodeSeamValue } = i;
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
};

export const seamValueCompareOps = {
  parseFieldPolicyEdge,
  compareNonFiniteNumbers,
  compareUlpPostFround,
  compareInfIeee754Bits,
  compareFiniteIeee754Bits,
  compareExactOrAbsNumbers,
  compareTaggedIeee754Pair,
  compareArrayPair,
  compareRecordKeys,
  widthMismatchResult,
  checkUnsupportedOrKindMismatch,
  formatNumericDiff,
};
