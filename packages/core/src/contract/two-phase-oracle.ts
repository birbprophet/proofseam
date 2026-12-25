import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { canonicalJson } from "./receipt.ts";
import {
  compareSeamValuesDetailed,
  digestSeamValue,
  encodeSeamValue,
  isNonBlankWellFormed,
  isPlainRecord,
  isSafeNat,
  isSafePos,
  isSafeSeed,
  NonBlankWellFormedString as NB,
  SeamDistance,
  SeamFloatPolicy,
  SeamSeed,
  validateSeamFloatPolicy,
} from "./seam-value.ts";
import { parseStrictJson } from "./strict-json.ts";
import { kit, Nat, Pos, Sha256Digest as H } from "./text.ts";

export const CROSS_TARGET_DIGEST_SCAN_SCHEMA_VERSION =
  "cross-target-digest-scan/1" as const;
export const CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION =
  "cross-target-tick-drilldown/1" as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;

const StrictNat = Nat.check(
  S.makeFilter((n: number) => !Object.is(n, -0) || "value cannot be -0")
);

const SHA256_RE = /^sha256:[0-9a-f]{64}$/u;
const isSha256Digest = (v: unknown): v is H =>
  typeof v === "string" && SHA256_RE.test(v);

export const TickDigestEntry = St({
  tick: StrictNat,
  digest: H,
});
export type TickDigestEntry = typeof TickDigestEntry.Type;

export const TargetDigestTrace = St({
  target: NB,
  status: Opt(Lit(["ok", "skipped", "error", "timeout"])),
  digests: A(TickDigestEntry),
});
export type TargetDigestTrace = typeof TargetDigestTrace.Type;

export const CrossTargetDigestScanInput = St({
  schemaVersion: L(CROSS_TARGET_DIGEST_SCAN_SCHEMA_VERSION),
  seamId: NB,
  seed: SeamSeed,
  caseId: NB,
  declaredTargets: A(NB),
  referenceTarget: NB,
  expectedTicks: Opt(Pos),
  traces: A(TargetDigestTrace),
});
export type CrossTargetDigestScanInput = typeof CrossTargetDigestScanInput.Type;

export const TickEntitySnapshot = St({
  entity: NB,
  fields: S.Record(NB, S.Unknown),
});
export type TickEntitySnapshot = typeof TickEntitySnapshot.Type;

export const TargetTickStateSnapshot = St({
  target: NB,
  tick: StrictNat,
  entities: A(TickEntitySnapshot),
  digest: Opt(H),
});
export type TargetTickStateSnapshot = typeof TargetTickStateSnapshot.Type;

export const CrossTargetTickDrilldownInput = St({
  schemaVersion: L(CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION),
  seamId: NB,
  seed: SeamSeed,
  caseId: NB,
  tick: StrictNat,
  declaredTargets: A(NB),
  referenceTarget: NB,
  tolerance: Opt(SeamFloatPolicy),
  phase1VerdictDigest: Opt(H),
  phase1FirstDivergingTick: Opt(StrictNat),
  phase1TickDigests: Opt(S.Record(NB, H)),
  snapshots: A(TargetTickStateSnapshot),
});
export type CrossTargetTickDrilldownInput =
  typeof CrossTargetTickDrilldownInput.Type;

export const TwoPhaseViolationCode = Lit([
  "invalid-input",
  "insufficient-targets",
  "duplicate-target",
  "unknown-reference-target",
  "missing-target",
  "undeclared-target",
  "target-incomplete",
  "empty-trace",
  "insufficient-ticks",
  "length-mismatch",
  "tick-misalignment",
  "digest-divergence",
  "phase1-tick-mismatch",
  "snapshot-digest-mismatch",
  "empty-snapshot",
  "duplicate-entity",
  "missing-entity",
  "unexpected-entity",
  "missing-field",
  "unexpected-field",
  "field-divergence",
  "unexplained-digest-divergence",
  "unscanned-suffix",
]);
export type TwoPhaseViolationCode = typeof TwoPhaseViolationCode.Type;

export const TwoPhaseFailureWitness = St({
  code: TwoPhaseViolationCode,
  target: NB,
  tick: StrictNat,
  entity: NB,
  field: NB,
  expected: S.String,
  actual: S.String,
  seed: SeamSeed,
  caseId: NB,
  distance: Opt(SeamDistance),
  message: NB,
});
export type TwoPhaseFailureWitness = typeof TwoPhaseFailureWitness.Type;

export const DrilldownToleratedField = St({
  target: NB,
  tick: StrictNat,
  entity: NB,
  field: NB,
  reason: NB,
});
export type DrilldownToleratedField = typeof DrilldownToleratedField.Type;

export const CrossTargetDigestScanVerdict = St({
  schemaVersion: L(CROSS_TARGET_DIGEST_SCAN_SCHEMA_VERSION),
  seamId: NB,
  seed: SeamSeed,
  caseId: NB,
  referenceTarget: NB,
  declaredTargets: A(NB),
  accepted: S.Boolean,
  ticksScanned: StrictNat,
  firstDivergingTick: S.NullOr(StrictNat),
  divergingTargets: A(NB),
  violations: A(TwoPhaseFailureWitness),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0 && v.firstDivergingTick === null)
      ? undefined
      : "accepted iff zero violations and no diverging tick"
  )
);
export type CrossTargetDigestScanVerdict =
  typeof CrossTargetDigestScanVerdict.Type;

export const CrossTargetTickDrilldownVerdict = St({
  schemaVersion: L(CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION),
  seamId: NB,
  seed: SeamSeed,
  caseId: NB,
  tick: StrictNat,
  referenceTarget: NB,
  declaredTargets: A(NB),
  accepted: S.Boolean,
  entitiesChecked: StrictNat,
  fieldsChecked: StrictNat,
  toleratedDeviations: A(DrilldownToleratedField),
  divergences: A(TwoPhaseFailureWitness),
  violations: A(TwoPhaseFailureWitness),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0)
      ? undefined
      : "accepted iff zero violations"
  )
);
export type CrossTargetTickDrilldownVerdict =
  typeof CrossTargetTickDrilldownVerdict.Type;

export const CrossTargetTwoPhaseVerdict = St({
  accepted: S.Boolean,
  phase1: CrossTargetDigestScanVerdict,
  phase2: S.NullOr(CrossTargetTickDrilldownVerdict),
  violations: A(TwoPhaseFailureWitness),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0)
      ? undefined
      : "accepted iff zero violations"
  )
);
export type CrossTargetTwoPhaseVerdict = typeof CrossTargetTwoPhaseVerdict.Type;

const witnessSortKey = (w: TwoPhaseFailureWitness): string =>
  canonicalJson([
    w.tick,
    w.target,
    w.entity,
    w.field,
    w.code,
    w.expected,
    w.actual,
    w.message,
  ]);

const toleratedSortKey = (t: DrilldownToleratedField): string =>
  canonicalJson([t.tick, t.target, t.entity, t.field, t.reason]);

const buildPhase1Verdict = (args: {
  readonly seamId: string;
  readonly seed: SeamSeed;
  readonly caseId: string;
  readonly referenceTarget: string;
  readonly declaredTargets: ReadonlyArray<string>;
  readonly ticksScanned: number;
  readonly firstDivergingTick: number | null;
  readonly divergingTargets: ReadonlyArray<string>;
  readonly violations: ReadonlyArray<TwoPhaseFailureWitness>;
}): CrossTargetDigestScanVerdict => {
  const seamId = isNonBlankWellFormed(args.seamId) ? args.seamId : "<input>";
  const caseId = isNonBlankWellFormed(args.caseId) ? args.caseId : seamId;
  const referenceTarget = isNonBlankWellFormed(args.referenceTarget)
    ? args.referenceTarget
    : "<reference>";
  const declaredTargets = Arr.sort(
    Arr.dedupe(args.declaredTargets),
    Order.String
  );
  const divergingTargets = Arr.sort(
    Arr.dedupe(args.divergingTargets),
    Order.String
  );
  const violations = kit.sortBy(args.violations, witnessSortKey);
  const accepted = violations.length === 0 && args.firstDivergingTick === null;
  return {
    schemaVersion: CROSS_TARGET_DIGEST_SCAN_SCHEMA_VERSION,
    seamId,
    seed: args.seed,
    caseId,
    referenceTarget,
    declaredTargets,
    accepted,
    ticksScanned: isSafeNat(args.ticksScanned) ? args.ticksScanned : 0,
    firstDivergingTick: args.firstDivergingTick,
    divergingTargets,
    violations,
    verdictDigest: digestSeamValue("cross-target-digest-scan-verdict/1", {
      schemaVersion: CROSS_TARGET_DIGEST_SCAN_SCHEMA_VERSION,
      seamId,
      seed: args.seed,
      caseId,
      referenceTarget,
      declaredTargets,
      accepted,
      ticksScanned: args.ticksScanned,
      firstDivergingTick: args.firstDivergingTick,
      divergingTargets,
      violations,
    }),
  };
};

const buildPhase2Verdict = (args: {
  readonly seamId: string;
  readonly seed: SeamSeed;
  readonly caseId: string;
  readonly tick: number;
  readonly referenceTarget: string;
  readonly declaredTargets: ReadonlyArray<string>;
  readonly entitiesChecked: number;
  readonly fieldsChecked: number;
  readonly toleratedDeviations: ReadonlyArray<DrilldownToleratedField>;
  readonly violations: ReadonlyArray<TwoPhaseFailureWitness>;
}): CrossTargetTickDrilldownVerdict => {
  const seamId = isNonBlankWellFormed(args.seamId) ? args.seamId : "<input>";
  const caseId = isNonBlankWellFormed(args.caseId) ? args.caseId : seamId;
  const referenceTarget = isNonBlankWellFormed(args.referenceTarget)
    ? args.referenceTarget
    : "<reference>";
  const declaredTargets = Arr.sort(
    Arr.dedupe(args.declaredTargets),
    Order.String
  );
  const toleratedDeviations = kit.sortBy(
    args.toleratedDeviations,
    toleratedSortKey
  );
  const violations = kit.sortBy(args.violations, witnessSortKey);
  const divergences = Arr.filter(
    violations,
    (v) =>
      v.code === "field-divergence" ||
      v.code === "missing-field" ||
      v.code === "unexpected-field" ||
      v.code === "missing-entity" ||
      v.code === "unexpected-entity"
  );
  const accepted = violations.length === 0;
  return {
    schemaVersion: CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION,
    seamId,
    seed: args.seed,
    caseId,
    tick: isSafeNat(args.tick) ? args.tick : 0,
    referenceTarget,
    declaredTargets,
    accepted,
    entitiesChecked: args.entitiesChecked,
    fieldsChecked: args.fieldsChecked,
    toleratedDeviations,
    divergences,
    violations,
    verdictDigest: digestSeamValue("cross-target-tick-drilldown-verdict/1", {
      schemaVersion: CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION,
      seamId,
      seed: args.seed,
      caseId,
      tick: args.tick,
      referenceTarget,
      declaredTargets,
      accepted,
      entitiesChecked: args.entitiesChecked,
      fieldsChecked: args.fieldsChecked,
      toleratedDeviations,
      violations,
    }),
  };
};

const refusePhase1 = (
  meta: {
    readonly seamId: string;
    readonly seed: SeamSeed;
    readonly caseId: string;
    readonly referenceTarget: string;
  },
  message: string
): CrossTargetDigestScanVerdict =>
  buildPhase1Verdict({
    ...meta,
    declaredTargets: [],
    ticksScanned: 0,
    firstDivergingTick: null,
    divergingTargets: [],
    violations: [
      {
        code: "invalid-input",
        target: meta.referenceTarget,
        tick: 0,
        entity: "<input>",
        field: "<schema>",
        expected: "valid CrossTargetDigestScanInput",
        actual: '["invalid"]',
        seed: meta.seed,
        caseId: meta.caseId,
        message: isNonBlankWellFormed(message)
          ? message
          : "invalid phase 1 input",
      },
    ],
  });

const refusePhase2 = (
  meta: {
    readonly seamId: string;
    readonly seed: SeamSeed;
    readonly caseId: string;
    readonly tick: number;
    readonly referenceTarget: string;
  },
  message: string
): CrossTargetTickDrilldownVerdict =>
  buildPhase2Verdict({
    ...meta,
    declaredTargets: [],
    entitiesChecked: 0,
    fieldsChecked: 0,
    toleratedDeviations: [],
    violations: [
      {
        code: "invalid-input",
        target: meta.referenceTarget,
        tick: meta.tick,
        entity: "<input>",
        field: "<schema>",
        expected: "valid CrossTargetTickDrilldownInput",
        actual: '["invalid"]',
        seed: meta.seed,
        caseId: meta.caseId,
        message: isNonBlankWellFormed(message)
          ? message
          : "invalid phase 2 input",
      },
    ],
  });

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

const ALLOWED_PHASE2_KEYS = new Set<string>([
  "schemaVersion",
  "seamId",
  "seed",
  "caseId",
  "tick",
  "declaredTargets",
  "referenceTarget",
  "tolerance",
  "phase1VerdictDigest",
  "phase1FirstDivergingTick",
  "phase1TickDigests",
  "snapshots",
]);

const ALLOWED_SNAPSHOT_KEYS = new Set<string>([
  "target",
  "tick",
  "entities",
  "digest",
]);

const ALLOWED_ENTITY_KEYS = new Set<string>(["entity", "fields"]);

const extractHeaderMeta = (raw: unknown) => {
  if (!isPlainRecord(raw))
    return {
      seamId: "<input>",
      seed: 0 as SeamSeed,
      caseId: "<input>",
      tick: 0,
      referenceTarget: "<reference>",
    };
  const seamIdRaw = Rec.has(raw, "seamId") ? raw["seamId"] : undefined;
  const seedRaw = Rec.has(raw, "seed") ? raw["seed"] : undefined;
  const caseIdRaw = Rec.has(raw, "caseId") ? raw["caseId"] : undefined;
  const tickRaw = Rec.has(raw, "tick") ? raw["tick"] : undefined;
  const refRaw = Rec.has(raw, "referenceTarget")
    ? raw["referenceTarget"]
    : undefined;
  const seamId = isNonBlankWellFormed(seamIdRaw) ? seamIdRaw : "<input>";
  return {
    seamId,
    seed: isSafeSeed(seedRaw) ? seedRaw : (0 as SeamSeed),
    caseId: isNonBlankWellFormed(caseIdRaw) ? caseIdRaw : seamId,
    tick: isSafeNat(tickRaw) ? tickRaw : 0,
    referenceTarget: isNonBlankWellFormed(refRaw) ? refRaw : "<reference>",
  };
};

const validateDeclaredTargets = (args: {
  readonly rawDeclared: unknown;
  readonly referenceTarget: string;
  readonly tick: number;
  readonly seed: SeamSeed;
  readonly caseId: string;
  readonly violations: Array<TwoPhaseFailureWitness>;
}): ReadonlySet<string> => {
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
    return declared;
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
  if (declared.size < 2) {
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
  }
  if (!declared.has(args.referenceTarget)) {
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
  }
  return declared;
};

export const computeTickSnapshotDigest: {
  (entities: ReadonlyArray<TickEntitySnapshot>): (tick: number) => H;
  (tick: number, entities: ReadonlyArray<TickEntitySnapshot>): H;
} = dual(2, (tick: number, entities: ReadonlyArray<TickEntitySnapshot>): H => {
  const sorted = Arr.sort(
    entities,
    Order.mapInput(Order.String, (e: TickEntitySnapshot) => e.entity)
  );
  return digestSeamValue("cross-target-tick-snapshot/1", {
    tick,
    entities: Arr.map(sorted, (e) => ({ entity: e.entity, fields: e.fields })),
  });
});

export const evaluateCrossTargetDigestScan = (
  raw: unknown
): CrossTargetDigestScanVerdict => {
  const meta = extractHeaderMeta(raw);
  if (!isPlainRecord(raw))
    return refusePhase1(meta, "phase 1 input must be a plain object");
  for (const k of Rec.keys(raw)) {
    if (!ALLOWED_PHASE1_KEYS.has(k))
      return refusePhase1(meta, `unknown property ${k} on phase 1 input`);
  }
  if (
    !Rec.has(raw, "schemaVersion") ||
    raw["schemaVersion"] !== CROSS_TARGET_DIGEST_SCAN_SCHEMA_VERSION
  )
    return refusePhase1(
      meta,
      `schemaVersion must equal ${CROSS_TARGET_DIGEST_SCAN_SCHEMA_VERSION}`
    );
  if (!Rec.has(raw, "seamId") || !isNonBlankWellFormed(raw["seamId"]))
    return refusePhase1(meta, "seamId must be a non-blank well-formed string");
  if (!Rec.has(raw, "seed") || !isSafeSeed(raw["seed"]))
    return refusePhase1(
      meta,
      "seed must be a safe integer (not -0) or non-blank string"
    );
  if (!Rec.has(raw, "caseId") || !isNonBlankWellFormed(raw["caseId"]))
    return refusePhase1(meta, "caseId must be a non-blank well-formed string");
  if (
    !Rec.has(raw, "referenceTarget") ||
    !isNonBlankWellFormed(raw["referenceTarget"])
  )
    return refusePhase1(
      meta,
      "referenceTarget must be a non-blank well-formed string"
    );

  const expectedTicksRaw = Rec.has(raw, "expectedTicks")
    ? raw["expectedTicks"]
    : undefined;
  let expectedTicks: number | undefined;
  if (expectedTicksRaw !== undefined) {
    if (!isSafePos(expectedTicksRaw))
      return refusePhase1(
        meta,
        "expectedTicks must be a positive safe integer"
      );
    expectedTicks = expectedTicksRaw;
  }

  const violations: Array<TwoPhaseFailureWitness> = [];
  const declared = validateDeclaredTargets({
    rawDeclared: Rec.has(raw, "declaredTargets")
      ? raw["declaredTargets"]
      : undefined,
    referenceTarget: meta.referenceTarget,
    tick: 0,
    seed: meta.seed,
    caseId: meta.caseId,
    violations,
  });

  const rawTraces = Rec.has(raw, "traces") ? raw["traces"] : undefined;
  if (!Arr.isArray(rawTraces))
    return refusePhase1(meta, "traces must be an array");

  const byTarget = new Map<string, ReadonlyArray<TickDigestEntry>>();
  const seenTargets = new Set<string>();

  for (let ti = 0; ti < rawTraces.length; ti += 1) {
    const entry: unknown = rawTraces[ti];
    if (!isPlainRecord(entry)) {
      violations.push({
        code: "invalid-input",
        target: meta.referenceTarget,
        tick: 0,
        entity: "<trace>",
        field: `traces[${String(ti)}]`,
        expected: "plain trace object",
        actual: encodeSeamValue(entry),
        seed: meta.seed,
        caseId: meta.caseId,
        message: "trace entry must be a plain object",
      });
      continue;
    }
    for (const k of Rec.keys(entry)) {
      if (!ALLOWED_DIGEST_TRACE_KEYS.has(k)) {
        violations.push({
          code: "invalid-input",
          target: meta.referenceTarget,
          tick: 0,
          entity: "<trace>",
          field: `traces[${String(ti)}].${k}`,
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
        field: `traces[${String(ti)}].target`,
        expected: "non-blank target name",
        actual: encodeSeamValue(target),
        seed: meta.seed,
        caseId: meta.caseId,
        message: "digest trace target must be a non-blank string",
      });
      continue;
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
      continue;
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
      continue;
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
      continue;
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
      continue;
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
      continue;
    }
    if (rawDigests.length === 0) {
      violations.push({
        code: "empty-trace",
        target,
        tick: 0,
        entity: "<trace>",
        field: "digests.length",
        expected: String(expectedTicks ?? 1),
        actual: "0",
        seed: meta.seed,
        caseId: meta.caseId,
        message: `target ${target} emitted an empty digest trace`,
      });
      continue;
    }
    if (expectedTicks !== undefined && rawDigests.length < expectedTicks) {
      violations.push({
        code: "insufficient-ticks",
        target,
        tick: 0,
        entity: "<trace>",
        field: "digests.length",
        expected: String(expectedTicks),
        actual: String(rawDigests.length),
        seed: meta.seed,
        caseId: meta.caseId,
        message: `target ${target} emitted ${String(rawDigests.length)} ticks, fewer than expectedTicks ${String(expectedTicks)}`,
      });
    }

    const parsedDigests: Array<TickDigestEntry> = [];
    let traceValid = true;
    let prevTick = -1;
    for (let di = 0; di < rawDigests.length; di += 1) {
      const item: unknown = rawDigests[di];
      if (!isPlainRecord(item)) {
        violations.push({
          code: "invalid-input",
          target,
          tick: 0,
          entity: "<tick-digest>",
          field: `digests[${String(di)}]`,
          expected: "{ tick, digest }",
          actual: encodeSeamValue(item),
          seed: meta.seed,
          caseId: meta.caseId,
          message: `digest entry at index ${String(di)} on target ${target} must be a plain object`,
        });
        traceValid = false;
        break;
      }
      for (const dk of Rec.keys(item)) {
        if (!ALLOWED_DIGEST_ENTRY_KEYS.has(dk)) {
          violations.push({
            code: "invalid-input",
            target,
            tick: 0,
            entity: "<tick-digest>",
            field: `digests[${String(di)}].${dk}`,
            expected: "tick|digest",
            actual: dk,
            seed: meta.seed,
            caseId: meta.caseId,
            message: `unknown property ${dk} on digest entry`,
          });
          traceValid = false;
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
          field: `digests[${String(di)}].tick`,
          expected: "non-negative safe integer",
          actual: encodeSeamValue(tickVal),
          seed: meta.seed,
          caseId: meta.caseId,
          message: `invalid tick at index ${String(di)} on target ${target}`,
        });
        traceValid = false;
        break;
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
        traceValid = false;
        break;
      }
      if (tickVal <= prevTick) {
        violations.push({
          code: "tick-misalignment",
          target,
          tick: tickVal,
          entity: "<tick-digest>",
          field: "tick",
          expected: String(prevTick + 1),
          actual: String(tickVal),
          seed: meta.seed,
          caseId: meta.caseId,
          message: `non-monotonic tick ${String(tickVal)} after ${String(prevTick)} on target ${target}`,
        });
        traceValid = false;
        break;
      }
      prevTick = tickVal;
      parsedDigests.push({ tick: tickVal, digest: digestVal });
    }
    if (traceValid) byTarget.set(target, parsedDigests);
  }

  for (const t of declared) {
    if (!seenTargets.has(t)) {
      violations.push({
        code: "missing-target",
        target: t,
        tick: 0,
        entity: "<trace>",
        field: "traces",
        expected: t,
        actual: '["missing"]',
        seed: meta.seed,
        caseId: meta.caseId,
        message: `missing tick-digest trace for declared target ${t}`,
      });
    }
  }

  const refDigests = byTarget.get(meta.referenceTarget);
  if (refDigests === undefined || refDigests.length === 0) {
    return buildPhase1Verdict({
      ...meta,
      declaredTargets: [...declared],
      ticksScanned: 0,
      firstDivergingTick: null,
      divergingTargets: [],
      violations,
    });
  }

  const peers = Arr.filter(
    Arr.sort([...byTarget.keys()], Order.String),
    (t) => t !== meta.referenceTarget
  );

  let minLen = refDigests.length;
  for (const peerName of peers) {
    const peerDigests = byTarget.get(peerName);
    if (peerDigests === undefined) continue;
    if (peerDigests.length !== refDigests.length) {
      const boundTick =
        refDigests[Math.min(peerDigests.length, refDigests.length) - 1]?.tick ??
        0;
      violations.push({
        code: "length-mismatch",
        target: peerName,
        tick: boundTick,
        entity: "<trace>",
        field: "digests.length",
        expected: String(refDigests.length),
        actual: String(peerDigests.length),
        seed: meta.seed,
        caseId: meta.caseId,
        message: `target ${peerName} emitted ${String(peerDigests.length)} digests, reference ${meta.referenceTarget} emitted ${String(refDigests.length)}`,
      });
    }
    if (peerDigests.length < minLen) minLen = peerDigests.length;
  }

  let ticksScanned = 0;
  let firstDivergingTick: number | null = null;
  const divergingTargets: Array<string> = [];

  for (let i = 0; i < minLen; i += 1) {
    const refEntry = refDigests[i];
    if (refEntry === undefined) break;
    ticksScanned = i + 1;
    let divergedHere = false;

    for (const peerName of peers) {
      const peerEntry = byTarget.get(peerName)?.[i];
      if (peerEntry === undefined) continue;
      if (peerEntry.tick !== refEntry.tick) {
        divergedHere = true;
        divergingTargets.push(peerName);
        violations.push({
          code: "tick-misalignment",
          target: peerName,
          tick: refEntry.tick,
          entity: "<tick-digest>",
          field: "tick",
          expected: String(refEntry.tick),
          actual: String(peerEntry.tick),
          seed: meta.seed,
          caseId: meta.caseId,
          message: `tick misalignment at index ${String(i)}: reference=${String(refEntry.tick)}, ${peerName}=${String(peerEntry.tick)}`,
        });
      } else if (peerEntry.digest !== refEntry.digest) {
        divergedHere = true;
        divergingTargets.push(peerName);
        violations.push({
          code: "digest-divergence",
          target: peerName,
          tick: refEntry.tick,
          entity: "<tick-digest>",
          field: "digest",
          expected: refEntry.digest,
          actual: peerEntry.digest,
          seed: meta.seed,
          caseId: meta.caseId,
          message: `digest divergence at tick ${String(refEntry.tick)} on target ${peerName}`,
        });
      }
    }

    if (divergedHere) {
      firstDivergingTick = refEntry.tick;
      break;
    }
  }

  return buildPhase1Verdict({
    ...meta,
    declaredTargets: [...declared],
    ticksScanned,
    firstDivergingTick,
    divergingTargets,
    violations,
  });
};

export const evaluateCrossTargetDigestScanJson = (
  rawJson: string
): CrossTargetDigestScanVerdict => {
  const parsed = parseStrictJson(rawJson);
  if (Result.isFailure(parsed))
    return refusePhase1(extractHeaderMeta(undefined), parsed.failure.message);
  return evaluateCrossTargetDigestScan(parsed.success);
};

export const evaluateCrossTargetTickDrilldown = (
  raw: unknown
): CrossTargetTickDrilldownVerdict => {
  const meta = extractHeaderMeta(raw);
  if (!isPlainRecord(raw))
    return refusePhase2(meta, "phase 2 input must be a plain object");
  for (const k of Rec.keys(raw)) {
    if (!ALLOWED_PHASE2_KEYS.has(k))
      return refusePhase2(meta, `unknown property ${k} on phase 2 input`);
  }
  if (
    !Rec.has(raw, "schemaVersion") ||
    raw["schemaVersion"] !== CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION
  )
    return refusePhase2(
      meta,
      `schemaVersion must equal ${CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION}`
    );
  if (!Rec.has(raw, "seamId") || !isNonBlankWellFormed(raw["seamId"]))
    return refusePhase2(meta, "seamId must be a non-blank well-formed string");
  if (!Rec.has(raw, "seed") || !isSafeSeed(raw["seed"]))
    return refusePhase2(
      meta,
      "seed must be a safe integer (not -0) or non-blank string"
    );
  if (!Rec.has(raw, "caseId") || !isNonBlankWellFormed(raw["caseId"]))
    return refusePhase2(meta, "caseId must be a non-blank well-formed string");
  if (!Rec.has(raw, "tick") || !isSafeNat(raw["tick"]))
    return refusePhase2(meta, "tick must be a non-negative safe integer");
  if (
    !Rec.has(raw, "referenceTarget") ||
    !isNonBlankWellFormed(raw["referenceTarget"])
  )
    return refusePhase2(
      meta,
      "referenceTarget must be a non-blank well-formed string"
    );

  const tolRes = validateSeamFloatPolicy(
    Rec.has(raw, "tolerance") ? raw["tolerance"] : undefined
  );
  if (Result.isFailure(tolRes)) return refusePhase2(meta, tolRes.failure);
  const policy: SeamFloatPolicy = tolRes.success;

  const p1DigestRaw = Rec.has(raw, "phase1VerdictDigest")
    ? raw["phase1VerdictDigest"]
    : undefined;
  if (p1DigestRaw !== undefined && !isSha256Digest(p1DigestRaw))
    return refusePhase2(
      meta,
      "phase1VerdictDigest must be a valid sha256 digest"
    );

  const p1TickRaw = Rec.has(raw, "phase1FirstDivergingTick")
    ? raw["phase1FirstDivergingTick"]
    : undefined;
  if (p1TickRaw !== undefined && !isSafeNat(p1TickRaw))
    return refusePhase2(
      meta,
      "phase1FirstDivergingTick must be a non-negative safe integer"
    );

  const p1TickDigestsRaw = Rec.has(raw, "phase1TickDigests")
    ? raw["phase1TickDigests"]
    : undefined;
  let phase1TickDigests: Map<string, H> | undefined;
  if (p1TickDigestsRaw !== undefined) {
    if (!isPlainRecord(p1TickDigestsRaw))
      return refusePhase2(
        meta,
        "phase1TickDigests must be a plain object mapping target names to sha256 digests"
      );
    phase1TickDigests = new Map<string, H>();
    for (const tk of Rec.keys(p1TickDigestsRaw)) {
      const dv = p1TickDigestsRaw[tk];
      if (!isNonBlankWellFormed(tk) || !isSha256Digest(dv))
        return refusePhase2(
          meta,
          `phase1TickDigests[${tk}] must map a non-blank target name to a valid sha256 digest`
        );
      phase1TickDigests.set(tk, dv);
    }
  }

  const violations: Array<TwoPhaseFailureWitness> = [];
  const toleratedDeviations: Array<DrilldownToleratedField> = [];

  if (p1TickRaw !== undefined && p1TickRaw !== meta.tick) {
    violations.push({
      code: "phase1-tick-mismatch",
      target: meta.referenceTarget,
      tick: meta.tick,
      entity: "<snapshot>",
      field: "tick",
      expected: String(p1TickRaw),
      actual: String(meta.tick),
      seed: meta.seed,
      caseId: meta.caseId,
      message: `phase 2 tick ${String(meta.tick)} does not match phase 1 firstDivergingTick ${String(p1TickRaw)}`,
    });
  }

  const declared = validateDeclaredTargets({
    rawDeclared: Rec.has(raw, "declaredTargets")
      ? raw["declaredTargets"]
      : undefined,
    referenceTarget: meta.referenceTarget,
    tick: meta.tick,
    seed: meta.seed,
    caseId: meta.caseId,
    violations,
  });

  if (phase1TickDigests !== undefined) {
    for (const tk of phase1TickDigests.keys()) {
      if (!declared.has(tk)) {
        violations.push({
          code: "undeclared-target",
          target: tk,
          tick: meta.tick,
          entity: "<snapshot>",
          field: "phase1TickDigests",
          expected: encodeSeamValue([...declared]),
          actual: tk,
          seed: meta.seed,
          caseId: meta.caseId,
          message: `phase1TickDigests contains undeclared target ${tk}`,
        });
      }
    }
  }

  const rawSnapshots = Rec.has(raw, "snapshots") ? raw["snapshots"] : undefined;
  if (!Arr.isArray(rawSnapshots))
    return refusePhase2(meta, "snapshots must be an array");

  const byTarget = new Map<
    string,
    ReadonlyMap<string, Record<string, unknown>>
  >();
  const seenTargets = new Set<string>();

  for (let si = 0; si < rawSnapshots.length; si += 1) {
    const snap: unknown = rawSnapshots[si];
    if (!isPlainRecord(snap)) {
      violations.push({
        code: "invalid-input",
        target: meta.referenceTarget,
        tick: meta.tick,
        entity: "<snapshot>",
        field: `snapshots[${String(si)}]`,
        expected: "plain snapshot object",
        actual: encodeSeamValue(snap),
        seed: meta.seed,
        caseId: meta.caseId,
        message: "snapshot entry must be a plain object",
      });
      continue;
    }
    for (const sk of Rec.keys(snap)) {
      if (!ALLOWED_SNAPSHOT_KEYS.has(sk)) {
        violations.push({
          code: "invalid-input",
          target: meta.referenceTarget,
          tick: meta.tick,
          entity: "<snapshot>",
          field: `snapshots[${String(si)}].${sk}`,
          expected: "target|tick|entities|digest",
          actual: sk,
          seed: meta.seed,
          caseId: meta.caseId,
          message: `unknown property ${sk} on snapshot`,
        });
      }
    }
    const target = Rec.has(snap, "target") ? snap["target"] : undefined;
    if (!isNonBlankWellFormed(target)) {
      violations.push({
        code: "invalid-input",
        target: meta.referenceTarget,
        tick: meta.tick,
        entity: "<snapshot>",
        field: `snapshots[${String(si)}].target`,
        expected: "non-blank target name",
        actual: encodeSeamValue(target),
        seed: meta.seed,
        caseId: meta.caseId,
        message: "snapshot target must be a non-blank string",
      });
      continue;
    }
    if (!declared.has(target)) {
      violations.push({
        code: "undeclared-target",
        target,
        tick: meta.tick,
        entity: "<snapshot>",
        field: "target",
        expected: encodeSeamValue([...declared]),
        actual: target,
        seed: meta.seed,
        caseId: meta.caseId,
        message: `snapshot provided for undeclared target ${target}`,
      });
      continue;
    }
    if (seenTargets.has(target)) {
      violations.push({
        code: "duplicate-target",
        target,
        tick: meta.tick,
        entity: "<snapshot>",
        field: "target",
        expected: "1",
        actual: "2",
        seed: meta.seed,
        caseId: meta.caseId,
        message: `duplicate snapshot for target ${target}`,
      });
      continue;
    }
    seenTargets.add(target);

    const snapTick = Rec.has(snap, "tick") ? snap["tick"] : undefined;
    if (!isSafeNat(snapTick)) {
      violations.push({
        code: "invalid-input",
        target,
        tick: meta.tick,
        entity: "<snapshot>",
        field: "tick",
        expected: String(meta.tick),
        actual: encodeSeamValue(snapTick),
        seed: meta.seed,
        caseId: meta.caseId,
        message: `invalid snapshot tick on target ${target}`,
      });
      continue;
    }
    if (snapTick !== meta.tick) {
      violations.push({
        code: "tick-misalignment",
        target,
        tick: snapTick,
        entity: "<snapshot>",
        field: "tick",
        expected: String(meta.tick),
        actual: String(snapTick),
        seed: meta.seed,
        caseId: meta.caseId,
        message: `snapshot tick ${String(snapTick)} on ${target} does not match expected ${String(meta.tick)}`,
      });
    }

    const snapDigest = Rec.has(snap, "digest") ? snap["digest"] : undefined;
    if (snapDigest !== undefined && !isSha256Digest(snapDigest)) {
      violations.push({
        code: "invalid-input",
        target,
        tick: meta.tick,
        entity: "<snapshot>",
        field: "digest",
        expected: "sha256:<64-lowercase-hex>",
        actual: encodeSeamValue(snapDigest),
        seed: meta.seed,
        caseId: meta.caseId,
        message: `invalid snapshot digest on target ${target}`,
      });
    }

    const rawEntities = Rec.has(snap, "entities")
      ? snap["entities"]
      : undefined;
    if (!Arr.isArray(rawEntities)) {
      violations.push({
        code: "invalid-input",
        target,
        tick: meta.tick,
        entity: "<snapshot>",
        field: "entities",
        expected: "array of entity snapshots",
        actual: encodeSeamValue(rawEntities),
        seed: meta.seed,
        caseId: meta.caseId,
        message: `snapshot entities on target ${target} must be an array`,
      });
      continue;
    }

    const entityMap = new Map<string, Record<string, unknown>>();
    const parsedEntities: Array<TickEntitySnapshot> = [];
    let snapshotEntitiesValid = true;
    for (let ei = 0; ei < rawEntities.length; ei += 1) {
      const ent: unknown = rawEntities[ei];
      if (!isPlainRecord(ent)) {
        snapshotEntitiesValid = false;
        violations.push({
          code: "invalid-input",
          target,
          tick: meta.tick,
          entity: "<snapshot>",
          field: `entities[${String(ei)}]`,
          expected: "{ entity, fields }",
          actual: encodeSeamValue(ent),
          seed: meta.seed,
          caseId: meta.caseId,
          message: `entity entry ${String(ei)} on target ${target} must be a plain object`,
        });
        continue;
      }
      for (const ek of Rec.keys(ent)) {
        if (!ALLOWED_ENTITY_KEYS.has(ek)) {
          snapshotEntitiesValid = false;
          violations.push({
            code: "invalid-input",
            target,
            tick: meta.tick,
            entity: "<snapshot>",
            field: `entities[${String(ei)}].${ek}`,
            expected: "entity|fields",
            actual: ek,
            seed: meta.seed,
            caseId: meta.caseId,
            message: `unknown property ${ek} on entity snapshot`,
          });
        }
      }
      const entName = Rec.has(ent, "entity") ? ent["entity"] : undefined;
      const entFields = Rec.has(ent, "fields") ? ent["fields"] : undefined;
      if (!isNonBlankWellFormed(entName)) {
        snapshotEntitiesValid = false;
        violations.push({
          code: "invalid-input",
          target,
          tick: meta.tick,
          entity: "<snapshot>",
          field: `entities[${String(ei)}].entity`,
          expected: "non-blank entity id",
          actual: encodeSeamValue(entName),
          seed: meta.seed,
          caseId: meta.caseId,
          message: `entity id at index ${String(ei)} on target ${target} must be non-blank`,
        });
        continue;
      }
      if (!isPlainRecord(entFields)) {
        snapshotEntitiesValid = false;
        violations.push({
          code: "invalid-input",
          target,
          tick: meta.tick,
          entity: entName,
          field: "fields",
          expected: "plain fields record",
          actual: encodeSeamValue(entFields),
          seed: meta.seed,
          caseId: meta.caseId,
          message: `fields for entity ${entName} on target ${target} must be a plain object`,
        });
        continue;
      }
      if (entityMap.has(entName)) {
        snapshotEntitiesValid = false;
        violations.push({
          code: "duplicate-entity",
          target,
          tick: meta.tick,
          entity: entName,
          field: "entity",
          expected: "1",
          actual: "2",
          seed: meta.seed,
          caseId: meta.caseId,
          message: `duplicate entity ${entName} in target ${target} snapshot`,
        });
        continue;
      }
      entityMap.set(entName, entFields);
      parsedEntities.push({ entity: entName, fields: entFields });
    }
    if (snapshotEntitiesValid) {
      const computedDigest = computeTickSnapshotDigest(
        snapTick,
        parsedEntities
      );
      if (
        snapDigest !== undefined &&
        isSha256Digest(snapDigest) &&
        computedDigest !== snapDigest
      ) {
        violations.push({
          code: "snapshot-digest-mismatch",
          target,
          tick: snapTick,
          entity: "<snapshot>",
          field: "digest",
          expected: snapDigest,
          actual: computedDigest,
          seed: meta.seed,
          caseId: meta.caseId,
          message: `snapshot digest on target ${target} at tick ${String(snapTick)} does not match recomputed canonical tick digest`,
        });
      }
      if (phase1TickDigests !== undefined) {
        const expectedP1Digest = phase1TickDigests.get(target);
        if (expectedP1Digest === undefined) {
          violations.push({
            code: "snapshot-digest-mismatch",
            target,
            tick: meta.tick,
            entity: "<snapshot>",
            field: "digest",
            expected: '["phase1-tick-digest"]',
            actual: computedDigest,
            seed: meta.seed,
            caseId: meta.caseId,
            message: `missing phase 1 tick digest for target ${target} at tick ${String(meta.tick)}`,
          });
        } else if (computedDigest !== expectedP1Digest) {
          violations.push({
            code: "snapshot-digest-mismatch",
            target,
            tick: meta.tick,
            entity: "<snapshot>",
            field: "digest",
            expected: expectedP1Digest,
            actual: computedDigest,
            seed: meta.seed,
            caseId: meta.caseId,
            message: `phase 2 snapshot digest on target ${target} at tick ${String(meta.tick)} does not match phase 1 tick digest`,
          });
        }
      }
    }
    byTarget.set(target, entityMap);
  }

  for (const t of declared) {
    if (!seenTargets.has(t)) {
      violations.push({
        code: "missing-target",
        target: t,
        tick: meta.tick,
        entity: "<snapshot>",
        field: "snapshots",
        expected: t,
        actual: '["missing"]',
        seed: meta.seed,
        caseId: meta.caseId,
        message: `missing tick snapshot for declared target ${t}`,
      });
    }
  }

  const refEntities = byTarget.get(meta.referenceTarget);
  if (refEntities === undefined) {
    return buildPhase2Verdict({
      ...meta,
      declaredTargets: [...declared],
      entitiesChecked: 0,
      fieldsChecked: 0,
      toleratedDeviations,
      violations,
    });
  }

  if (refEntities.size === 0) {
    violations.push({
      code: "empty-snapshot",
      target: meta.referenceTarget,
      tick: meta.tick,
      entity: "<snapshot>",
      field: "entities.length",
      expected: "1",
      actual: "0",
      seed: meta.seed,
      caseId: meta.caseId,
      message: `reference target ${meta.referenceTarget} snapshot contains zero entities`,
    });
  }

  const peers = Arr.filter(
    Arr.sort([...byTarget.keys()], Order.String),
    (t) => t !== meta.referenceTarget
  );

  const allEntityNames = Arr.sort(
    Arr.dedupe([
      ...refEntities.keys(),
      ...Arr.flatMap(peers, (p) => [...(byTarget.get(p)?.keys() ?? [])]),
    ]),
    Order.String
  );

  let entitiesChecked = 0;
  let fieldsChecked = 0;

  for (const peerName of peers) {
    const peerEntities = byTarget.get(peerName);
    if (peerEntities === undefined) continue;
    for (const entityName of allEntityNames) {
      const refFields = refEntities.get(entityName);
      const peerFields = peerEntities.get(entityName);
      if (refFields !== undefined && peerFields === undefined) {
        violations.push({
          code: "missing-entity",
          target: peerName,
          tick: meta.tick,
          entity: entityName,
          field: "<entity>",
          expected: encodeSeamValue(refFields),
          actual: '["missing"]',
          seed: meta.seed,
          caseId: meta.caseId,
          message: `entity ${entityName} missing on target ${peerName} at tick ${String(meta.tick)}`,
        });
        continue;
      }
      if (refFields === undefined && peerFields !== undefined) {
        violations.push({
          code: "unexpected-entity",
          target: peerName,
          tick: meta.tick,
          entity: entityName,
          field: "<entity>",
          expected: '["missing"]',
          actual: encodeSeamValue(peerFields),
          seed: meta.seed,
          caseId: meta.caseId,
          message: `unexpected entity ${entityName} on target ${peerName} at tick ${String(meta.tick)}`,
        });
        continue;
      }
      if (refFields === undefined || peerFields === undefined) continue;
      entitiesChecked += 1;
      const fieldNames = Arr.sort(
        Arr.dedupe([...Rec.keys(refFields), ...Rec.keys(peerFields)]),
        Order.String
      );
      for (const fieldName of fieldNames) {
        const hasRef = Rec.has(refFields, fieldName);
        const hasPeer = Rec.has(peerFields, fieldName);
        if (hasRef && !hasPeer) {
          violations.push({
            code: "missing-field",
            target: peerName,
            tick: meta.tick,
            entity: entityName,
            field: fieldName,
            expected: encodeSeamValue(refFields[fieldName]),
            actual: '["missing"]',
            seed: meta.seed,
            caseId: meta.caseId,
            message: `missing field ${fieldName} on entity ${entityName} in target ${peerName}`,
          });
          continue;
        }
        if (!hasRef && hasPeer) {
          violations.push({
            code: "unexpected-field",
            target: peerName,
            tick: meta.tick,
            entity: entityName,
            field: fieldName,
            expected: '["missing"]',
            actual: encodeSeamValue(peerFields[fieldName]),
            seed: meta.seed,
            caseId: meta.caseId,
            message: `unexpected field ${fieldName} on entity ${entityName} in target ${peerName}`,
          });
          continue;
        }
        fieldsChecked += 1;
        const { diff, toleratedPaths } = compareSeamValuesDetailed({
          left: refFields[fieldName],
          right: peerFields[fieldName],
          policy,
          rootPath: fieldName,
        });
        if (diff !== undefined) {
          violations.push({
            code: "field-divergence",
            target: peerName,
            tick: meta.tick,
            entity: entityName,
            field: diff.path,
            expected: diff.leftEncoded,
            actual: diff.rightEncoded,
            seed: meta.seed,
            caseId: meta.caseId,
            ...(diff.distance === undefined ? {} : { distance: diff.distance }),
            message: diff.message,
          });
        }
        for (const tp of toleratedPaths) {
          const fp = policy.fieldPolicies?.[tp];
          const reason = fp?.reason ?? "explicit per-field policy";
          toleratedDeviations.push({
            target: peerName,
            tick: meta.tick,
            entity: entityName,
            field: tp,
            reason,
          });
        }
      }
    }
  }

  if (
    p1TickRaw !== undefined &&
    violations.length === 0 &&
    toleratedDeviations.length === 0
  ) {
    violations.push({
      code: "unexplained-digest-divergence",
      target: meta.referenceTarget,
      tick: meta.tick,
      entity: "<snapshot>",
      field: "digest",
      expected:
        "observable state divergence explaining phase 1 digest mismatch",
      actual: "bit-identical snapshots",
      seed: meta.seed,
      caseId: meta.caseId,
      message: `phase 1 reported digest divergence at tick ${String(meta.tick)} but phase 2 snapshots were bit-identical`,
    });
  }

  return buildPhase2Verdict({
    ...meta,
    declaredTargets: [...declared],
    entitiesChecked,
    fieldsChecked,
    toleratedDeviations,
    violations,
  });
};

export const evaluateCrossTargetTickDrilldownJson = (
  rawJson: string
): CrossTargetTickDrilldownVerdict => {
  const parsed = parseStrictJson(rawJson);
  if (Result.isFailure(parsed))
    return refusePhase2(extractHeaderMeta(undefined), parsed.failure.message);
  return evaluateCrossTargetTickDrilldown(parsed.success);
};

const extractPhase1TickDigests = (
  phase1Raw: unknown,
  targetTick: number
): Record<string, H> => {
  const out: Record<string, H> = {};
  if (!isPlainRecord(phase1Raw) || !Rec.has(phase1Raw, "traces")) return out;
  const traces = phase1Raw["traces"];
  if (!Arr.isArray(traces)) return out;
  for (const tr of traces) {
    if (!isPlainRecord(tr)) continue;
    const target = Rec.has(tr, "target") ? tr["target"] : undefined;
    const status = Rec.has(tr, "status") ? tr["status"] : "ok";
    const digests = Rec.has(tr, "digests") ? tr["digests"] : undefined;
    if (
      !isNonBlankWellFormed(target) ||
      status !== "ok" ||
      !Arr.isArray(digests)
    )
      continue;
    for (const entry of digests) {
      if (!isPlainRecord(entry)) continue;
      const tk = Rec.has(entry, "tick") ? entry["tick"] : undefined;
      const dg = Rec.has(entry, "digest") ? entry["digest"] : undefined;
      if (tk === targetTick && isSha256Digest(dg)) {
        Object.defineProperty(out, target, {
          value: dg,
          enumerable: true,
          configurable: true,
          writable: true,
        });
        break;
      }
    }
  }
  return out;
};

export const evaluateCrossTargetTwoPhase = (args: {
  readonly phase1: unknown;
  readonly phase2?: unknown;
}): CrossTargetTwoPhaseVerdict => {
  const p1 = evaluateCrossTargetDigestScan(args.phase1);
  if (args.phase2 === undefined) {
    const violations = p1.violations;
    const accepted = p1.accepted && violations.length === 0;
    return {
      accepted,
      phase1: p1,
      phase2: null,
      violations,
      verdictDigest: digestSeamValue("cross-target-two-phase-verdict/1", {
        accepted,
        phase1Digest: p1.verdictDigest,
        phase2Digest: null,
        violations,
      }),
    };
  }
  const bindingViolations: Array<TwoPhaseFailureWitness> = [];
  const rawPhase2Tick =
    isPlainRecord(args.phase2) && Rec.has(args.phase2, "tick")
      ? args.phase2["tick"]
      : undefined;
  let bindTick: number | undefined;
  if (p1.firstDivergingTick !== null) {
    bindTick = p1.firstDivergingTick;
  } else if (isSafeNat(rawPhase2Tick)) {
    bindTick = rawPhase2Tick;
  }
  if (isPlainRecord(args.phase2)) {
    const suppliedVerdictDigest = Rec.has(args.phase2, "phase1VerdictDigest")
      ? args.phase2["phase1VerdictDigest"]
      : undefined;
    if (
      suppliedVerdictDigest !== undefined &&
      suppliedVerdictDigest !== p1.verdictDigest
    ) {
      bindingViolations.push({
        code: "snapshot-digest-mismatch",
        target: p1.referenceTarget,
        tick: bindTick ?? 0,
        entity: "<snapshot>",
        field: "phase1VerdictDigest",
        expected: p1.verdictDigest,
        actual: encodeSeamValue(suppliedVerdictDigest),
        seed: p1.seed,
        caseId: p1.caseId,
        message:
          "phase 2 phase1VerdictDigest does not match phase 1 verdictDigest",
      });
    }
  }
  const phase1TickDigests =
    bindTick !== undefined
      ? extractPhase1TickDigests(args.phase1, bindTick)
      : undefined;
  const boundPhase2 = isPlainRecord(args.phase2)
    ? {
        ...args.phase2,
        phase1VerdictDigest: p1.verdictDigest,
        ...(p1.firstDivergingTick !== null
          ? { phase1FirstDivergingTick: p1.firstDivergingTick }
          : {}),
        ...(phase1TickDigests !== undefined ? { phase1TickDigests } : {}),
      }
    : args.phase2;
  const p2 = evaluateCrossTargetTickDrilldown(boundPhase2);
  const nonDigestP1 = Arr.filter(
    p1.violations,
    (v) => v.code !== "digest-divergence"
  );
  let refLen = p1.ticksScanned;
  if (isPlainRecord(args.phase1) && Rec.has(args.phase1, "traces")) {
    const traces = args.phase1["traces"];
    if (Arr.isArray(traces)) {
      for (const tr of traces) {
        if (
          isPlainRecord(tr) &&
          tr["target"] === p1.referenceTarget &&
          Arr.isArray(tr["digests"])
        ) {
          refLen = tr["digests"].length;
          break;
        }
      }
    }
  }
  const violations: Array<TwoPhaseFailureWitness> = [
    ...nonDigestP1,
    ...bindingViolations,
    ...p2.violations,
  ];
  if (
    !p1.accepted &&
    p1.firstDivergingTick !== null &&
    nonDigestP1.length === 0 &&
    p2.accepted &&
    p1.ticksScanned < refLen
  ) {
    violations.push({
      code: "unscanned-suffix",
      target: p1.referenceTarget,
      tick: p1.firstDivergingTick,
      entity: "<trace>",
      field: "ticksScanned",
      expected: String(refLen),
      actual: String(p1.ticksScanned),
      seed: p1.seed,
      caseId: p1.caseId,
      message: `phase 2 tolerated divergence at tick ${String(p1.firstDivergingTick)} but ${String(refLen - p1.ticksScanned)} subsequent ticks remain unscanned`,
    });
  }
  const sortedViolations = kit.sortBy(violations, witnessSortKey);
  const accepted =
    sortedViolations.length === 0 &&
    p2.accepted &&
    (p1.accepted || nonDigestP1.length === 0);
  return {
    accepted,
    phase1: p1,
    phase2: p2,
    violations: sortedViolations,
    verdictDigest: digestSeamValue("cross-target-two-phase-verdict/1", {
      accepted,
      phase1Digest: p1.verdictDigest,
      phase2Digest: p2.verdictDigest,
      violations: sortedViolations,
    }),
  };
};
