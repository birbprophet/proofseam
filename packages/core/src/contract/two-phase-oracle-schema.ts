import * as Arr from "effect/Array";
import { dual } from "effect/Function";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";

import { canonicalJson } from "./receipt.ts";
import {
  digestSeamValue,
  isNonBlankWellFormed,
  isPlainRecord,
  isSafeNat,
  isSafeSeed,
  NonBlankWellFormedString as NB,
  SeamDistance,
  SeamFloatPolicy,
  SeamSeed,
} from "./seam-value.ts";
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
export const isSha256Digest = (v: unknown): v is H =>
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

export interface HeaderMeta {
  readonly seamId: string;
  readonly seed: SeamSeed;
  readonly caseId: string;
  readonly tick: number;
  readonly referenceTarget: string;
}

export const witnessSortKey = (w: TwoPhaseFailureWitness): string =>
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

export const extractHeaderMeta = (raw: unknown): HeaderMeta => {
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

const pushW = (
  violations: Array<TwoPhaseFailureWitness>,
  meta: { readonly seed: SeamSeed; readonly caseId: string },
  w: Omit<TwoPhaseFailureWitness, "seed" | "caseId">
): void => {
  violations.push({ ...w, seed: meta.seed, caseId: meta.caseId });
};

const makeTwoPhaseVerdict = (args: {
  readonly accepted: boolean;
  readonly phase1: CrossTargetDigestScanVerdict;
  readonly phase2: CrossTargetTickDrilldownVerdict | null;
  readonly violations: ReadonlyArray<TwoPhaseFailureWitness>;
}): CrossTargetTwoPhaseVerdict => ({
  accepted: args.accepted,
  phase1: args.phase1,
  phase2: args.phase2,
  violations: args.violations,
  verdictDigest: digestSeamValue("cross-target-two-phase-verdict/1", {
    accepted: args.accepted,
    phase1Digest: args.phase1.verdictDigest,
    phase2Digest: args.phase2?.verdictDigest ?? null,
    violations: args.violations,
  }),
});

export const twoPhaseSchemaOps = {
  buildPhase1Verdict,
  buildPhase2Verdict,
  refusePhase1,
  refusePhase2,
  extractPhase1TickDigests,
  pushW,
  makeTwoPhaseVerdict,
};
