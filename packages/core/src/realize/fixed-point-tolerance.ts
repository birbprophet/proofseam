import * as Arr from "effect/Array";
import * as Result from "effect/Result";

export type FixedPointWidth = 8 | 16 | 32 | 64 | 128;
export type FixedPointTarget = "rust" | "lean" | "wasm" | "ts";

export type FixedPointToleranceSpec =
  | {
      readonly mode: "exact";
      readonly width?: FixedPointWidth;
      readonly signed?: boolean;
      readonly scale?: string;
    }
  | {
      readonly mode: "fixed-unit";
      readonly maxUnits: 0 | 1;
      readonly width?: FixedPointWidth;
      readonly signed?: boolean;
      readonly scale?: string;
    };

export const EXACT_FIXED_POINT_TOLERANCE: FixedPointToleranceSpec = {
  mode: "exact",
};

export type FixedPointOutcome =
  | {
      readonly kind: "value";
      readonly value: bigint;
      readonly overflowed?: boolean;
    }
  | { readonly kind: "none" }
  | { readonly kind: "panic" };

export type FixedPointFailureReason =
  | "kind-mismatch"
  | "overflow"
  | "wrap-around"
  | "wrong-sign"
  | "exceeds-tolerance";

export interface FixedPointComparison {
  readonly ok: boolean;
  readonly reason?: FixedPointFailureReason;
  readonly absDelta?: string;
  readonly bound: string;
  readonly message: string;
}

export interface FixedPointCaseFailure {
  readonly index: number;
  readonly input: string;
  readonly referenceTarget: FixedPointTarget;
  readonly target: FixedPointTarget;
  readonly reason: FixedPointFailureReason;
  readonly expected: string;
  readonly actual: string;
  readonly absDelta?: string;
  readonly message: string;
}

export interface FixedPointTargetReport {
  readonly name: string;
  readonly ok: boolean;
  readonly bound: string;
  readonly tolerance: FixedPointToleranceSpec;
  readonly referenceTarget: FixedPointTarget;
  readonly targets: ReadonlyArray<FixedPointTarget>;
  readonly casesChecked: number;
  readonly maxObservedDelta: string;
  readonly failures: ReadonlyArray<FixedPointCaseFailure>;
  readonly refusal?: string;
}

const VALID_WIDTHS = new Set<number>([8, 16, 32, 64, 128]);
const VALID_SCALE_RE = /^[1-9]\d*$/u;

export const fixedPointBounds = (i: {
  readonly width: FixedPointWidth;
  readonly signed: boolean;
}): readonly [bigint, bigint] => {
  const bits = BigInt(i.width);
  if (i.signed) {
    const half = 1n << (bits - 1n);
    return [-half, half - 1n];
  }
  return [0n, (1n << bits) - 1n];
};

export const renderFixedPointBound = (
  tolerance: FixedPointToleranceSpec
): string => {
  const unit =
    tolerance.mode === "exact"
      ? "exact"
      : `abs_diff_le ${String(tolerance.maxUnits)}`;
  const tags: Array<string> = [];
  if (tolerance.scale !== undefined) tags.push(`scale=${tolerance.scale}`);
  if (tolerance.width !== undefined)
    tags.push(
      `${tolerance.signed === true ? "i" : "u"}${String(tolerance.width)}`
    );
  return tags.length === 0 ? unit : `${unit} (${Arr.join(tags, ", ")})`;
};

export type FixedPointToleranceInput =
  | FixedPointToleranceSpec
  | {
      readonly mode: "fixed-unit";
      readonly maxUnits: number;
      readonly width?: FixedPointWidth;
      readonly signed?: boolean;
      readonly scale?: string;
    };

export const validateFixedPointTolerance = (
  raw: FixedPointToleranceInput | undefined
): Result.Result<FixedPointToleranceSpec, string> => {
  if (raw === undefined) return Result.succeed(EXACT_FIXED_POINT_TOLERANCE);
  if (raw.width !== undefined && !VALID_WIDTHS.has(raw.width))
    return Result.fail(`Unsupported fixed-point width: ${String(raw.width)}`);
  if (raw.scale !== undefined && !VALID_SCALE_RE.test(raw.scale))
    return Result.fail(`Invalid fixed-point scale: ${raw.scale}`);
  const mode: string = raw.mode;
  if (mode === "exact" && raw.mode === "exact") return Result.succeed(raw);
  if (mode !== "fixed-unit" || raw.mode !== "fixed-unit")
    return Result.fail(
      "Fixed-point tolerance mode must be exact or fixed-unit"
    );
  const maxUnits: number = raw.maxUnits;
  if (maxUnits !== 0 && maxUnits !== 1)
    return Result.fail(
      `Fixed-point tolerance maxUnits must be 0 or 1, got ${String(maxUnits)}`
    );
  return Result.succeed({ ...raw, mode: "fixed-unit", maxUnits });
};

const formatOutcome = (o: FixedPointOutcome): string => {
  if (o.kind === "none") return "none";
  if (o.kind === "panic") return "panic";
  return o.overflowed === true
    ? `overflow(${o.value.toString()})`
    : `value(${o.value.toString()})`;
};

const outOfBounds = (
  v: bigint,
  width: FixedPointWidth | undefined,
  signed: boolean
): boolean => {
  if (width === undefined) return false;
  const [min, max] = fixedPointBounds({ width, signed });
  return v < min || v > max;
};

export const compareFixedPointValues = (i: {
  readonly expected: FixedPointOutcome;
  readonly actual: FixedPointOutcome;
  readonly tolerance?: FixedPointToleranceInput;
}): FixedPointComparison => {
  const checked = validateFixedPointTolerance(i.tolerance);
  if (Result.isFailure(checked))
    return {
      ok: false,
      reason: "exceeds-tolerance",
      bound: "invalid",
      message: checked.failure,
    };
  const tol = checked.success;
  const bound = renderFixedPointBound(tol);
  const { expected, actual } = i;
  if (expected.kind !== actual.kind)
    return {
      ok: false,
      reason: "kind-mismatch",
      bound,
      message: `Kind mismatch: expected ${expected.kind}, got ${actual.kind}`,
    };
  if (expected.kind !== "value" || actual.kind !== "value")
    return {
      ok: true,
      absDelta: "0",
      bound,
      message: `Matched ${expected.kind}`,
    };
  const signed = tol.signed === true;
  if (
    expected.overflowed === true ||
    actual.overflowed === true ||
    outOfBounds(expected.value, tol.width, signed) ||
    outOfBounds(actual.value, tol.width, signed)
  )
    return {
      ok: false,
      reason: "overflow",
      bound,
      message: `Overflow cannot be masked by tolerance (${bound}): ${formatOutcome(expected)} vs ${formatOutcome(actual)}`,
    };
  if (tol.width !== undefined) {
    const [min, max] = fixedPointBounds({ width: tol.width, signed });
    if (
      (expected.value === min && actual.value === max) ||
      (expected.value === max && actual.value === min)
    )
      return {
        ok: false,
        reason: "wrap-around",
        bound,
        message: `Wrap-around across width boundary cannot be masked by tolerance (${bound}): ${expected.value.toString()} vs ${actual.value.toString()}`,
      };
  }
  if (expected.value < 0n !== actual.value < 0n)
    return {
      ok: false,
      reason: "wrong-sign",
      bound,
      message: `Sign mismatch cannot be masked by tolerance (${bound}): ${expected.value.toString()} vs ${actual.value.toString()}`,
    };
  const delta =
    expected.value >= actual.value
      ? expected.value - actual.value
      : actual.value - expected.value;
  const absDelta = delta.toString();
  if (delta === 0n)
    return { ok: true, absDelta, bound, message: "Exact match" };
  if (tol.mode === "exact")
    return {
      ok: false,
      reason: "exceeds-tolerance",
      absDelta,
      bound,
      message: `Delta ${absDelta} violates exact equality`,
    };
  const limit = BigInt(tol.maxUnits);
  if (delta <= limit)
    return {
      ok: true,
      absDelta,
      bound,
      message: `Delta ${absDelta} within bound ${bound}`,
    };
  return {
    ok: false,
    reason: "exceeds-tolerance",
    absDelta,
    bound,
    message: `Delta ${absDelta} exceeds bound ${bound}`,
  };
};

export const compareFixedPointTargets = (i: {
  readonly name: string;
  readonly inputs: ReadonlyArray<string>;
  readonly tolerance?: FixedPointToleranceSpec;
  readonly referenceTarget?: FixedPointTarget;
  readonly outputs: Readonly<
    Partial<Record<FixedPointTarget, ReadonlyArray<FixedPointOutcome>>>
  >;
}): FixedPointTargetReport => {
  const checked = validateFixedPointTolerance(i.tolerance);
  const tol = Result.isSuccess(checked)
    ? checked.success
    : EXACT_FIXED_POINT_TOLERANCE;
  const bound = Result.isSuccess(checked)
    ? renderFixedPointBound(tol)
    : "invalid";
  const present = Arr.filter(
    ["lean", "rust", "wasm", "ts"] as const,
    (t) => i.outputs[t] !== undefined
  );
  const ref =
    i.referenceTarget ??
    (Arr.contains(present, "lean") ? "lean" : (present[0] ?? "lean"));
  const refuse = (refusal: string): FixedPointTargetReport => ({
    name: i.name,
    ok: false,
    bound,
    tolerance: tol,
    referenceTarget: ref,
    targets: present,
    casesChecked: 0,
    maxObservedDelta: "0",
    failures: [],
    refusal,
  });
  if (Result.isFailure(checked)) return refuse(checked.failure);
  if (i.inputs.length === 0)
    return refuse("No inputs provided for fixed-point comparison");
  if (present.length < 2)
    return refuse(
      "At least two targets are required for fixed-point comparison"
    );
  const refOuts = i.outputs[ref];
  if (refOuts === undefined)
    return refuse(`Missing reference target output: ${ref}`);
  for (const t of present) {
    const outs = i.outputs[t];
    if (outs === undefined || outs.length !== i.inputs.length)
      return refuse(
        `Target ${t} output count mismatch: expected ${String(i.inputs.length)}, got ${String(outs?.length ?? 0)}`
      );
  }
  const failures: Array<FixedPointCaseFailure> = [];
  let maxDelta = 0n;
  for (let idx = 0; idx < i.inputs.length; idx += 1) {
    const expected = refOuts[idx];
    if (expected === undefined)
      return refuse(`Missing reference output at ${String(idx)}`);
    for (const t of present) {
      if (t === ref) continue;
      const actual = i.outputs[t]?.[idx];
      if (actual === undefined)
        return refuse(`Missing ${t} output at ${String(idx)}`);
      const cmp = compareFixedPointValues({ expected, actual, tolerance: tol });
      if (cmp.absDelta !== undefined) {
        const d = BigInt(cmp.absDelta);
        if (d > maxDelta) maxDelta = d;
      }
      if (!cmp.ok && cmp.reason !== undefined) {
        failures.push({
          index: idx,
          input: i.inputs[idx] ?? "",
          referenceTarget: ref,
          target: t,
          reason: cmp.reason,
          expected: formatOutcome(expected),
          actual: formatOutcome(actual),
          ...(cmp.absDelta === undefined ? {} : { absDelta: cmp.absDelta }),
          message: cmp.message,
        });
      }
    }
  }
  return {
    name: i.name,
    ok: failures.length === 0,
    bound,
    tolerance: tol,
    referenceTarget: ref,
    targets: present,
    casesChecked: i.inputs.length,
    maxObservedDelta: maxDelta.toString(),
    failures,
  };
};

export const formatFixedPointReport = (r: FixedPointTargetReport): string => {
  const head = `${r.name}: ${r.ok ? "ok" : "failed"} [${r.bound}] targets=${Arr.join(r.targets, ",")} cases=${String(r.casesChecked)} maxDelta=${r.maxObservedDelta}`;
  if (r.refusal !== undefined) return `${head} refused: ${r.refusal}`;
  if (r.failures.length === 0) return head;
  const first = r.failures[0];
  return first === undefined
    ? head
    : `${head} first=${first.target}[${String(first.index)}](${first.input}):${first.reason} (${first.expected} vs ${first.actual})`;
};
