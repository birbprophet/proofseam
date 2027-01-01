import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";

import {
  encodeSeamValue,
  isPlainRecord,
  isSafeNat,
  type SeamSeed,
} from "./seam-value.ts";
import { parseStrictJson } from "./strict-json.ts";
import { kit } from "./text.ts";
import { twoPhasePhase1Ops as p1Ops } from "./two-phase-oracle-phase1.ts";
import { twoPhasePhase2Ops as p2Ops } from "./two-phase-oracle-phase2.ts";
import {
  computeTickSnapshotDigest,
  type CrossTargetDigestScanVerdict,
  type CrossTargetTickDrilldownVerdict,
  type CrossTargetTwoPhaseVerdict,
  type DrilldownToleratedField,
  extractHeaderMeta,
  isSha256Digest,
  type TickDigestEntry,
  type TickEntitySnapshot,
  type TwoPhaseFailureWitness,
  twoPhaseSchemaOps as schemaOps,
  witnessSortKey,
} from "./two-phase-oracle-schema.ts";

export {
  computeTickSnapshotDigest,
  CROSS_TARGET_DIGEST_SCAN_SCHEMA_VERSION,
  CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION,
  CrossTargetDigestScanInput,
  CrossTargetDigestScanVerdict,
  CrossTargetTickDrilldownInput,
  CrossTargetTickDrilldownVerdict,
  CrossTargetTwoPhaseVerdict,
  DrilldownToleratedField,
  TargetDigestTrace,
  TargetTickStateSnapshot,
  TickDigestEntry,
  TickEntitySnapshot,
  TwoPhaseFailureWitness,
  TwoPhaseViolationCode,
} from "./two-phase-oracle-schema.ts";

const validateDeclaredTargets = (args: {
  readonly rawDeclared: unknown;
  readonly referenceTarget: string;
  readonly tick: number;
  readonly seed: SeamSeed;
  readonly caseId: string;
  readonly violations: Array<TwoPhaseFailureWitness>;
}): ReadonlySet<string> => {
  const declared = p1Ops.collectDeclaredTargetEntries(args);
  if (declared === undefined) return new Set<string>();
  if (declared.size < 2) {
    p1Ops.pushDeclaredError("insufficient", args, declared);
  }
  if (!declared.has(args.referenceTarget)) {
    p1Ops.pushDeclaredError("unknown-ref", args, declared);
  }
  return declared;
};

export const evaluateCrossTargetDigestScan = (
  raw: unknown
): CrossTargetDigestScanVerdict => {
  const meta = extractHeaderMeta(raw);
  const header = p1Ops.validatePhase1Header(raw);
  if (!header.ok) return schemaOps.refusePhase1(meta, header.error);
  const { record, expectedTicks } = header;

  const violations: Array<TwoPhaseFailureWitness> = [];
  const declared = validateDeclaredTargets({
    rawDeclared: Rec.has(record, "declaredTargets")
      ? record["declaredTargets"]
      : undefined,
    referenceTarget: meta.referenceTarget,
    tick: 0,
    seed: meta.seed,
    caseId: meta.caseId,
    violations,
  });

  const rawTraces = Rec.has(record, "traces") ? record["traces"] : undefined;
  if (!Arr.isArray(rawTraces))
    return schemaOps.refusePhase1(meta, "traces must be an array");

  const byTarget = new Map<string, ReadonlyArray<TickDigestEntry>>();
  const seenTargets = new Set<string>();

  for (let ti = 0; ti < rawTraces.length; ti += 1) {
    const parsedTrace = p1Ops.validateTraceEntryHeader({
      entry: rawTraces[ti],
      index: ti,
      meta,
      declared,
      seenTargets,
      violations,
    });
    if (parsedTrace === undefined) continue;
    const { target, rawDigests } = parsedTrace;
    if (rawDigests.length === 0) {
      p1Ops.pushPhase1TraceIssue(violations, meta, target, {
        kind: "empty",
        expectedTicks,
      });
      continue;
    }
    if (expectedTicks !== undefined && rawDigests.length < expectedTicks) {
      p1Ops.pushPhase1TraceIssue(violations, meta, target, {
        kind: "insufficient",
        expectedTicks,
        actual: rawDigests.length,
      });
    }

    const parsedDigests: Array<TickDigestEntry> = [];
    let traceValid = true;
    let prevTick = -1;
    for (let di = 0; di < rawDigests.length; di += 1) {
      const checked = p1Ops.validateDigestItem({
        item: rawDigests[di],
        index: di,
        target,
        meta,
        violations,
      });
      if (!checked.ok) {
        traceValid = false;
        break;
      }
      if (checked.extraKeyFound) traceValid = false;
      const { tickVal, digestVal } = checked;
      if (tickVal <= prevTick) {
        p1Ops.pushPhase1TraceIssue(violations, meta, target, {
          kind: "non-monotonic",
          tickVal,
          prevTick,
        });
        traceValid = false;
        break;
      }
      prevTick = tickVal;
      parsedDigests.push({ tick: tickVal, digest: digestVal });
    }
    if (traceValid) byTarget.set(target, parsedDigests);
  }

  p1Ops.pushMissingTraceTargets({ declared, seenTargets, meta, violations });

  const refDigests = byTarget.get(meta.referenceTarget);
  if (refDigests === undefined || refDigests.length === 0) {
    return schemaOps.buildPhase1Verdict({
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
      p1Ops.pushPhase1TraceIssue(violations, meta, peerName, {
        kind: "length-mismatch",
        boundTick,
        refLen: refDigests.length,
        peerLen: peerDigests.length,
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
        p1Ops.pushPhase1TraceIssue(violations, meta, peerName, {
          kind: "tick-misalignment",
          index: i,
          refTick: refEntry.tick,
          peerTick: peerEntry.tick,
        });
      } else if (peerEntry.digest !== refEntry.digest) {
        divergedHere = true;
        divergingTargets.push(peerName);
        p1Ops.pushPhase1TraceIssue(violations, meta, peerName, {
          kind: "digest-divergence",
          refTick: refEntry.tick,
          refDigest: refEntry.digest,
          peerDigest: peerEntry.digest,
        });
      }
    }

    if (divergedHere) {
      firstDivergingTick = refEntry.tick;
      break;
    }
  }

  return schemaOps.buildPhase1Verdict({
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
    return schemaOps.refusePhase1(
      extractHeaderMeta(undefined),
      parsed.failure.message
    );
  return evaluateCrossTargetDigestScan(parsed.success);
};

export const evaluateCrossTargetTickDrilldown = (
  raw: unknown
): CrossTargetTickDrilldownVerdict => {
  const meta = extractHeaderMeta(raw);
  const header = p2Ops.validatePhase2Header(raw);
  if (!header.ok) return schemaOps.refusePhase2(meta, header.error);
  const { record, policy, p1TickRaw, phase1TickDigests } = header;

  const violations: Array<TwoPhaseFailureWitness> = [];
  const toleratedDeviations: Array<DrilldownToleratedField> = [];

  if (p1TickRaw !== undefined && p1TickRaw !== meta.tick) {
    schemaOps.pushW(violations, meta, {
      code: "phase1-tick-mismatch",
      target: meta.referenceTarget,
      tick: meta.tick,
      entity: "<snapshot>",
      field: "tick",
      expected: String(p1TickRaw),
      actual: String(meta.tick),
      message: `phase 2 tick ${String(meta.tick)} does not match phase 1 firstDivergingTick ${String(p1TickRaw)}`,
    });
  }

  const declared = validateDeclaredTargets({
    rawDeclared: Rec.has(record, "declaredTargets")
      ? record["declaredTargets"]
      : undefined,
    referenceTarget: meta.referenceTarget,
    tick: meta.tick,
    seed: meta.seed,
    caseId: meta.caseId,
    violations,
  });

  p2Ops.checkPhase1TickDigestTargets({
    phase1TickDigests,
    declared,
    meta,
    violations,
  });

  const rawSnapshots = Rec.has(record, "snapshots")
    ? record["snapshots"]
    : undefined;
  if (!Arr.isArray(rawSnapshots))
    return schemaOps.refusePhase2(meta, "snapshots must be an array");

  const byTarget = new Map<
    string,
    ReadonlyMap<string, Record<string, unknown>>
  >();
  const seenTargets = new Set<string>();

  for (let si = 0; si < rawSnapshots.length; si += 1) {
    const parsedSnap = p2Ops.validateSnapshotHeader({
      snap: rawSnapshots[si],
      index: si,
      meta,
      declared,
      seenTargets,
      violations,
    });
    if (parsedSnap === undefined) continue;
    const { target, snapTick, snapDigest, rawEntities } = parsedSnap;

    const entityMap = new Map<string, Record<string, unknown>>();
    const parsedEntities: Array<TickEntitySnapshot> = [];
    let snapshotEntitiesValid = true;
    for (let ei = 0; ei < rawEntities.length; ei += 1) {
      const checked = p2Ops.validateEntityEntry({
        ent: rawEntities[ei],
        index: ei,
        target,
        meta,
        violations,
      });
      if (!checked.ok) {
        snapshotEntitiesValid = false;
        continue;
      }
      if (checked.extraKeyFound) snapshotEntitiesValid = false;
      const { entName, entFields } = checked;
      if (entityMap.has(entName)) {
        snapshotEntitiesValid = false;
        schemaOps.pushW(violations, meta, {
          code: "duplicate-entity",
          target,
          tick: meta.tick,
          entity: entName,
          field: "entity",
          expected: "1",
          actual: "2",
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
        schemaOps.pushW(violations, meta, {
          code: "snapshot-digest-mismatch",
          target,
          tick: snapTick,
          entity: "<snapshot>",
          field: "digest",
          expected: snapDigest,
          actual: computedDigest,
          message: `snapshot digest on target ${target} at tick ${String(snapTick)} does not match recomputed canonical tick digest`,
        });
      }
      if (phase1TickDigests !== undefined) {
        const expectedP1Digest = phase1TickDigests.get(target);
        if (expectedP1Digest === undefined) {
          schemaOps.pushW(violations, meta, {
            code: "snapshot-digest-mismatch",
            target,
            tick: meta.tick,
            entity: "<snapshot>",
            field: "digest",
            expected: '["phase1-tick-digest"]',
            actual: computedDigest,
            message: `missing phase 1 tick digest for target ${target} at tick ${String(meta.tick)}`,
          });
        } else if (computedDigest !== expectedP1Digest) {
          schemaOps.pushW(violations, meta, {
            code: "snapshot-digest-mismatch",
            target,
            tick: meta.tick,
            entity: "<snapshot>",
            field: "digest",
            expected: expectedP1Digest,
            actual: computedDigest,
            message: `phase 2 snapshot digest on target ${target} at tick ${String(meta.tick)} does not match phase 1 tick digest`,
          });
        }
      }
    }
    byTarget.set(target, entityMap);
  }

  p2Ops.pushMissingSnapshotTargets({ declared, seenTargets, meta, violations });

  const refEntities = byTarget.get(meta.referenceTarget);
  if (refEntities === undefined) {
    return schemaOps.buildPhase2Verdict({
      ...meta,
      declaredTargets: [...declared],
      entitiesChecked: 0,
      fieldsChecked: 0,
      toleratedDeviations,
      violations,
    });
  }

  if (refEntities.size === 0) {
    schemaOps.pushW(violations, meta, {
      code: "empty-snapshot",
      target: meta.referenceTarget,
      tick: meta.tick,
      entity: "<snapshot>",
      field: "entities.length",
      expected: "1",
      actual: "0",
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
        p2Ops.pushPhase2EntityIssue(
          violations,
          meta,
          peerName,
          entityName,
          "missing",
          refFields
        );
        continue;
      }
      if (refFields === undefined && peerFields !== undefined) {
        p2Ops.pushPhase2EntityIssue(
          violations,
          meta,
          peerName,
          entityName,
          "unexpected",
          peerFields
        );
        continue;
      }
      if (refFields === undefined || peerFields === undefined) continue;
      entitiesChecked += 1;
      fieldsChecked += p2Ops.compareEntityFields({
        peerName,
        entityName,
        refFields,
        peerFields,
        meta,
        policy,
        violations,
        toleratedDeviations,
      });
    }
  }

  if (
    p1TickRaw !== undefined &&
    violations.length === 0 &&
    toleratedDeviations.length === 0
  ) {
    schemaOps.pushW(violations, meta, {
      code: "unexplained-digest-divergence",
      target: meta.referenceTarget,
      tick: meta.tick,
      entity: "<snapshot>",
      field: "digest",
      expected:
        "observable state divergence explaining phase 1 digest mismatch",
      actual: "bit-identical snapshots",
      message: `phase 1 reported digest divergence at tick ${String(meta.tick)} but phase 2 snapshots were bit-identical`,
    });
  }

  return schemaOps.buildPhase2Verdict({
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
    return schemaOps.refusePhase2(
      extractHeaderMeta(undefined),
      parsed.failure.message
    );
  return evaluateCrossTargetTickDrilldown(parsed.success);
};

export const evaluateCrossTargetTwoPhase = (args: {
  readonly phase1: unknown;
  readonly phase2?: unknown;
}): CrossTargetTwoPhaseVerdict => {
  const p1 = evaluateCrossTargetDigestScan(args.phase1);
  if (args.phase2 === undefined) {
    const violations = p1.violations;
    const accepted = p1.accepted && violations.length === 0;
    return schemaOps.makeTwoPhaseVerdict({
      accepted,
      phase1: p1,
      phase2: null,
      violations,
    });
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
      schemaOps.pushW(bindingViolations, p1, {
        code: "snapshot-digest-mismatch",
        target: p1.referenceTarget,
        tick: bindTick ?? 0,
        entity: "<snapshot>",
        field: "phase1VerdictDigest",
        expected: p1.verdictDigest,
        actual: encodeSeamValue(suppliedVerdictDigest),
        message:
          "phase 2 phase1VerdictDigest does not match phase 1 verdictDigest",
      });
    }
  }
  const phase1TickDigests =
    bindTick !== undefined
      ? schemaOps.extractPhase1TickDigests(args.phase1, bindTick)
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
  const refLen = p1Ops.findRefTraceLength(
    args.phase1,
    p1.referenceTarget,
    p1.ticksScanned
  );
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
    schemaOps.pushW(violations, p1, {
      code: "unscanned-suffix",
      target: p1.referenceTarget,
      tick: p1.firstDivergingTick,
      entity: "<trace>",
      field: "ticksScanned",
      expected: String(refLen),
      actual: String(p1.ticksScanned),
      message: `phase 2 tolerated divergence at tick ${String(p1.firstDivergingTick)} but ${String(refLen - p1.ticksScanned)} subsequent ticks remain unscanned`,
    });
  }
  const sortedViolations = kit.sortBy(violations, witnessSortKey);
  const accepted =
    sortedViolations.length === 0 &&
    p2.accepted &&
    (p1.accepted || nonDigestP1.length === 0);
  return schemaOps.makeTwoPhaseVerdict({
    accepted,
    phase1: p1,
    phase2: p2,
    violations: sortedViolations,
  });
};
