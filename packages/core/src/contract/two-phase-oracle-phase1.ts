import * as Arr from "effect/Array";
import * as Rec from "effect/Record";

import {
  encodeSeamValue,
  isNonBlankWellFormed,
  isPlainRecord,
  isSafeNat,
  isSafePos,
  isSafeSeed,
  type SeamSeed,
} from "./seam-value.ts";
import type { Sha256Digest as H } from "./text.ts";
import {
  CROSS_TARGET_DIGEST_SCAN_SCHEMA_VERSION,
  type HeaderMeta,
  isSha256Digest,
  type TwoPhaseFailureWitness,
} from "./two-phase-oracle-schema.ts";

const ALLOWED_PHASE1_KEYS = new Set<string>([
  "schemaVersion",
  "seamId",
  "seed",
  "caseId",
  "declaredTargets",
  "referenceTarget",
  "expectedTicks",
  "traces",
]);

const ALLOWED_DIGEST_TRACE_KEYS = new Set<string>([
  "target",
  "status",
  "digests",
]);

const ALLOWED_DIGEST_ENTRY_KEYS = new Set<string>(["tick", "digest"]);

const collectDeclaredTargetEntries = (args: {
  readonly rawDeclared: unknown;
  readonly referenceTarget: string;
  readonly tick: number;
  readonly seed: SeamSeed;
  readonly caseId: string;
  readonly violations: Array<TwoPhaseFailureWitness>;
}): Set<string> | undefined => {
  const declared = new Set<string>();
  if (!Arr.isArray(args.rawDeclared)) {
    args.violations.push({
      code: "invalid-input",
      target: args.referenceTarget,
      tick: args.tick,
      entity: "<targets>",
      field: "declaredTargets",
      expected: "array of >= 2 target names",
      actual: encodeSeamValue(args.rawDeclared),
      seed: args.seed,
      caseId: args.caseId,
      message: "declaredTargets must be an array",
    });
    return undefined;
  }
  for (let i = 0; i < args.rawDeclared.length; i += 1) {
    const t: unknown = args.rawDeclared[i];
    if (!isNonBlankWellFormed(t)) {
      args.violations.push({
        code: "invalid-input",
        target: args.referenceTarget,
        tick: args.tick,
        entity: "<targets>",
        field: `declaredTargets[${String(i)}]`,
        expected: "non-blank target name",
        actual: encodeSeamValue(t),
        seed: args.seed,
        caseId: args.caseId,
        message: "declared target name must be a non-blank well-formed string",
      });
      continue;
    }
    if (declared.has(t)) {
      args.violations.push({
        code: "duplicate-target",
        target: t,
        tick: args.tick,
        entity: "<targets>",
        field: "declaredTargets",
        expected: "unique target names",
        actual: encodeSeamValue(t),
        seed: args.seed,
        caseId: args.caseId,
        message: `duplicate declared target ${t}`,
      });
      continue;
    }
    declared.add(t);
  }
  return declared;
};

const validatePhase1Header = (
  raw: unknown
):
  | { readonly ok: false; readonly error: string }
  | {
      readonly ok: true;
      readonly record: Record<string, unknown>;
      readonly expectedTicks: number | undefined;
    } => {
  if (!isPlainRecord(raw))
    return { ok: false, error: "phase 1 input must be a plain object" };
  for (const k of Rec.keys(raw)) {
    if (!ALLOWED_PHASE1_KEYS.has(k))
      return {
        ok: false,
        error: `unknown property ${k} on phase 1 input`,
      };
  }
  if (
    !Rec.has(raw, "schemaVersion") ||
    raw["schemaVersion"] !== CROSS_TARGET_DIGEST_SCAN_SCHEMA_VERSION
  )
    return {
      ok: false,
      error: `schemaVersion must equal ${CROSS_TARGET_DIGEST_SCAN_SCHEMA_VERSION}`,
    };
  if (!Rec.has(raw, "seamId") || !isNonBlankWellFormed(raw["seamId"]))
    return {
      ok: false,
      error: "seamId must be a non-blank well-formed string",
    };
  if (!Rec.has(raw, "seed") || !isSafeSeed(raw["seed"]))
    return {
      ok: false,
      error: "seed must be a safe integer (not -0) or non-blank string",
    };
  if (!Rec.has(raw, "caseId") || !isNonBlankWellFormed(raw["caseId"]))
    return {
      ok: false,
      error: "caseId must be a non-blank well-formed string",
    };
  if (
    !Rec.has(raw, "referenceTarget") ||
    !isNonBlankWellFormed(raw["referenceTarget"])
  )
    return {
      ok: false,
      error: "referenceTarget must be a non-blank well-formed string",
    };
  const expectedTicksRaw = Rec.has(raw, "expectedTicks")
    ? raw["expectedTicks"]
    : undefined;
  let expectedTicks: number | undefined;
  if (expectedTicksRaw !== undefined) {
    if (!isSafePos(expectedTicksRaw))
      return {
        ok: false,
        error: "expectedTicks must be a positive safe integer",
      };
    expectedTicks = expectedTicksRaw;
  }
  return { ok: true, record: raw, expectedTicks };
};

const validateTraceEntryHeader = (args: {
  readonly entry: unknown;
  readonly index: number;
  readonly meta: HeaderMeta;
  readonly declared: ReadonlySet<string>;
  readonly seenTargets: Set<string>;
  readonly violations: Array<TwoPhaseFailureWitness>;
}):
  | { readonly target: string; readonly rawDigests: ReadonlyArray<unknown> }
  | undefined => {
  const { entry, index, meta, declared, seenTargets, violations } = args;
  if (!isPlainRecord(entry)) {
    violations.push({
      code: "invalid-input",
      target: meta.referenceTarget,
      tick: 0,
      entity: "<trace>",
      field: `traces[${String(index)}]`,
      expected: "plain trace object",
      actual: encodeSeamValue(entry),
      seed: meta.seed,
      caseId: meta.caseId,
      message: "trace entry must be a plain object",
    });
    return undefined;
  }
  for (const k of Rec.keys(entry)) {
    if (!ALLOWED_DIGEST_TRACE_KEYS.has(k)) {
      violations.push({
        code: "invalid-input",
        target: meta.referenceTarget,
        tick: 0,
        entity: "<trace>",
        field: `traces[${String(index)}].${k}`,
        expected: "known property",
        actual: encodeSeamValue(k),
        seed: meta.seed,
        caseId: meta.caseId,
        message: `unknown property ${k} on digest trace`,
      });
    }
  }
  const target = Rec.has(entry, "target") ? entry["target"] : undefined;
  if (!isNonBlankWellFormed(target)) {
    violations.push({
      code: "invalid-input",
      target: meta.referenceTarget,
      tick: 0,
      entity: "<trace>",
      field: `traces[${String(index)}].target`,
      expected: "non-blank target name",
      actual: encodeSeamValue(target),
      seed: meta.seed,
      caseId: meta.caseId,
      message: "digest trace target must be a non-blank string",
    });
    return undefined;
  }
  if (!declared.has(target)) {
    violations.push({
      code: "undeclared-target",
      target,
      tick: 0,
      entity: "<trace>",
      field: "target",
      expected: encodeSeamValue([...declared]),
      actual: encodeSeamValue(target),
      seed: meta.seed,
      caseId: meta.caseId,
      message: `digest trace provided for undeclared target ${target}`,
    });
    return undefined;
  }
  if (seenTargets.has(target)) {
    violations.push({
      code: "duplicate-target",
      target,
      tick: 0,
      entity: "<trace>",
      field: "target",
      expected: "1",
      actual: "2",
      seed: meta.seed,
      caseId: meta.caseId,
      message: `duplicate digest trace for target ${target}`,
    });
    return undefined;
  }
  seenTargets.add(target);

  const status = Rec.has(entry, "status") ? entry["status"] : "ok";
  if (
    status !== "ok" &&
    status !== "skipped" &&
    status !== "error" &&
    status !== "timeout"
  ) {
    violations.push({
      code: "invalid-input",
      target,
      tick: 0,
      entity: "<trace>",
      field: "status",
      expected: "ok|skipped|error|timeout",
      actual: encodeSeamValue(status),
      seed: meta.seed,
      caseId: meta.caseId,
      message: `invalid status on target ${target}`,
    });
    return undefined;
  }
  if (status !== "ok") {
    violations.push({
      code: "target-incomplete",
      target,
      tick: 0,
      entity: "<trace>",
      field: "status",
      expected: "ok",
      actual: status,
      seed: meta.seed,
      caseId: meta.caseId,
      message: `target ${target} did not complete cleanly (status=${status})`,
    });
    return undefined;
  }

  const rawDigests = Rec.has(entry, "digests") ? entry["digests"] : undefined;
  if (!Arr.isArray(rawDigests)) {
    violations.push({
      code: "invalid-input",
      target,
      tick: 0,
      entity: "<trace>",
      field: "digests",
      expected: "array of tick digests",
      actual: encodeSeamValue(rawDigests),
      seed: meta.seed,
      caseId: meta.caseId,
      message: `target ${target} digests must be an array`,
    });
    return undefined;
  }
  return { target, rawDigests };
};

const validateDigestItem = (args: {
  readonly item: unknown;
  readonly index: number;
  readonly target: string;
  readonly meta: HeaderMeta;
  readonly violations: Array<TwoPhaseFailureWitness>;
}):
  | { readonly ok: false }
  | {
      readonly ok: true;
      readonly tickVal: number;
      readonly digestVal: H;
      readonly extraKeyFound: boolean;
    } => {
  const { item, index, target, meta, violations } = args;
  if (!isPlainRecord(item)) {
    violations.push({
      code: "invalid-input",
      target,
      tick: 0,
      entity: "<tick-digest>",
      field: `digests[${String(index)}]`,
      expected: "{ tick, digest }",
      actual: encodeSeamValue(item),
      seed: meta.seed,
      caseId: meta.caseId,
      message: `digest entry at index ${String(index)} on target ${target} must be a plain object`,
    });
    return { ok: false };
  }
  let extraKeyFound = false;
  for (const dk of Rec.keys(item)) {
    if (!ALLOWED_DIGEST_ENTRY_KEYS.has(dk)) {
      violations.push({
        code: "invalid-input",
        target,
        tick: 0,
        entity: "<tick-digest>",
        field: `digests[${String(index)}].${dk}`,
        expected: "tick|digest",
        actual: dk,
        seed: meta.seed,
        caseId: meta.caseId,
        message: `unknown property ${dk} on digest entry`,
      });
      extraKeyFound = true;
    }
  }
  const tickVal = Rec.has(item, "tick") ? item["tick"] : undefined;
  const digestVal = Rec.has(item, "digest") ? item["digest"] : undefined;
  if (!isSafeNat(tickVal)) {
    violations.push({
      code: "invalid-input",
      target,
      tick: 0,
      entity: "<tick-digest>",
      field: `digests[${String(index)}].tick`,
      expected: "non-negative safe integer",
      actual: encodeSeamValue(tickVal),
      seed: meta.seed,
      caseId: meta.caseId,
      message: `invalid tick at index ${String(index)} on target ${target}`,
    });
    return { ok: false };
  }
  if (!isSha256Digest(digestVal)) {
    violations.push({
      code: "invalid-input",
      target,
      tick: tickVal,
      entity: "<tick-digest>",
      field: "digest",
      expected: "sha256:<64-lowercase-hex>",
      actual: encodeSeamValue(digestVal),
      seed: meta.seed,
      caseId: meta.caseId,
      message: `invalid digest at tick ${String(tickVal)} on target ${target}`,
    });
    return { ok: false };
  }
  return { ok: true, tickVal, digestVal, extraKeyFound };
};

const pushMissingTraceTargets = (args: {
  readonly declared: ReadonlySet<string>;
  readonly seenTargets: ReadonlySet<string>;
  readonly meta: HeaderMeta;
  readonly violations: Array<TwoPhaseFailureWitness>;
}): void => {
  for (const t of args.declared) {
    if (!args.seenTargets.has(t)) {
      args.violations.push({
        code: "missing-target",
        target: t,
        tick: 0,
        entity: "<trace>",
        field: "traces",
        expected: t,
        actual: '["missing"]',
        seed: args.meta.seed,
        caseId: args.meta.caseId,
        message: `missing tick-digest trace for declared target ${t}`,
      });
    }
  }
};

const findRefTraceLength = (
  phase1: unknown,
  referenceTarget: string,
  fallback: number
): number => {
  if (!isPlainRecord(phase1) || !Rec.has(phase1, "traces")) return fallback;
  const traces = phase1["traces"];
  if (!Arr.isArray(traces)) return fallback;
  for (const tr of traces) {
    if (
      isPlainRecord(tr) &&
      tr["target"] === referenceTarget &&
      Arr.isArray(tr["digests"])
    )
      return tr["digests"].length;
  }
  return fallback;
};

const pushDeclaredError = (
  kind: "insufficient" | "unknown-ref",
  args: {
    readonly referenceTarget: string;
    readonly tick: number;
    readonly seed: SeamSeed;
    readonly caseId: string;
    readonly violations: Array<TwoPhaseFailureWitness>;
  },
  declared: ReadonlySet<string>
): void => {
  if (kind === "insufficient") {
    args.violations.push({
      code: "insufficient-targets",
      target: args.referenceTarget,
      tick: args.tick,
      entity: "<targets>",
      field: "declaredTargets.length",
      expected: "2",
      actual: String(declared.size),
      seed: args.seed,
      caseId: args.caseId,
      message: `differential oracle requires at least 2 distinct targets (got ${String(declared.size)})`,
    });
    return;
  }
  args.violations.push({
    code: "unknown-reference-target",
    target: args.referenceTarget,
    tick: args.tick,
    entity: "<targets>",
    field: "referenceTarget",
    expected: encodeSeamValue([...declared]),
    actual: encodeSeamValue(args.referenceTarget),
    seed: args.seed,
    caseId: args.caseId,
    message: `referenceTarget ${args.referenceTarget} is not in declaredTargets`,
  });
};

const pushPhase1TraceIssue = (
  violations: Array<TwoPhaseFailureWitness>,
  meta: HeaderMeta,
  target: string,
  issue:
    | { readonly kind: "empty"; readonly expectedTicks: number | undefined }
    | {
        readonly kind: "insufficient";
        readonly expectedTicks: number;
        readonly actual: number;
      }
    | {
        readonly kind: "non-monotonic";
        readonly tickVal: number;
        readonly prevTick: number;
      }
    | {
        readonly kind: "length-mismatch";
        readonly boundTick: number;
        readonly refLen: number;
        readonly peerLen: number;
      }
    | {
        readonly kind: "tick-misalignment";
        readonly index: number;
        readonly refTick: number;
        readonly peerTick: number;
      }
    | {
        readonly kind: "digest-divergence";
        readonly refTick: number;
        readonly refDigest: string;
        readonly peerDigest: string;
      }
): void => {
  if (issue.kind === "empty") {
    violations.push({
      code: "empty-trace",
      target,
      tick: 0,
      entity: "<trace>",
      field: "digests.length",
      expected: String(issue.expectedTicks ?? 1),
      actual: "0",
      seed: meta.seed,
      caseId: meta.caseId,
      message: `target ${target} emitted an empty digest trace`,
    });
  } else if (issue.kind === "insufficient") {
    violations.push({
      code: "insufficient-ticks",
      target,
      tick: 0,
      entity: "<trace>",
      field: "digests.length",
      expected: String(issue.expectedTicks),
      actual: String(issue.actual),
      seed: meta.seed,
      caseId: meta.caseId,
      message: `target ${target} emitted ${String(issue.actual)} ticks, fewer than expectedTicks ${String(issue.expectedTicks)}`,
    });
  } else if (issue.kind === "non-monotonic") {
    violations.push({
      code: "tick-misalignment",
      target,
      tick: issue.tickVal,
      entity: "<tick-digest>",
      field: "tick",
      expected: String(issue.prevTick + 1),
      actual: String(issue.tickVal),
      seed: meta.seed,
      caseId: meta.caseId,
      message: `non-monotonic tick ${String(issue.tickVal)} after ${String(issue.prevTick)} on target ${target}`,
    });
  } else if (issue.kind === "length-mismatch") {
    violations.push({
      code: "length-mismatch",
      target,
      tick: issue.boundTick,
      entity: "<trace>",
      field: "digests.length",
      expected: String(issue.refLen),
      actual: String(issue.peerLen),
      seed: meta.seed,
      caseId: meta.caseId,
      message: `target ${target} emitted ${String(issue.peerLen)} digests, reference ${meta.referenceTarget} emitted ${String(issue.refLen)}`,
    });
  } else if (issue.kind === "tick-misalignment") {
    violations.push({
      code: "tick-misalignment",
      target,
      tick: issue.refTick,
      entity: "<tick-digest>",
      field: "tick",
      expected: String(issue.refTick),
      actual: String(issue.peerTick),
      seed: meta.seed,
      caseId: meta.caseId,
      message: `tick misalignment at index ${String(issue.index)}: reference=${String(issue.refTick)}, ${target}=${String(issue.peerTick)}`,
    });
  } else {
    violations.push({
      code: "digest-divergence",
      target,
      tick: issue.refTick,
      entity: "<tick-digest>",
      field: "digest",
      expected: issue.refDigest,
      actual: issue.peerDigest,
      seed: meta.seed,
      caseId: meta.caseId,
      message: `digest divergence at tick ${String(issue.refTick)} on target ${target}`,
    });
  }
};

export const twoPhasePhase1Ops = {
  collectDeclaredTargetEntries,
  validatePhase1Header,
  validateTraceEntryHeader,
  validateDigestItem,
  pushMissingTraceTargets,
  findRefTraceLength,
  pushDeclaredError,
  pushPhase1TraceIssue,
};
