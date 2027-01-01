import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";

import {
  compareSeamValuesDetailed,
  encodeSeamValue,
  isNonBlankWellFormed,
  isPlainRecord,
  isSafeNat,
  isSafeSeed,
  type SeamFloatPolicy,
  validateSeamFloatPolicy,
} from "./seam-value.ts";
import type { Sha256Digest as H } from "./text.ts";
import {
  CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION,
  type DrilldownToleratedField,
  type HeaderMeta,
  isSha256Digest,
  type TwoPhaseFailureWitness,
} from "./two-phase-oracle-schema.ts";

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

const validatePhase2Header = (
  raw: unknown
):
  | { readonly ok: false; readonly error: string }
  | {
      readonly ok: true;
      readonly record: Record<string, unknown>;
      readonly policy: SeamFloatPolicy;
      readonly p1TickRaw: number | undefined;
      readonly phase1TickDigests: Map<string, H> | undefined;
    } => {
  if (!isPlainRecord(raw))
    return { ok: false, error: "phase 2 input must be a plain object" };
  for (const k of Rec.keys(raw)) {
    if (!ALLOWED_PHASE2_KEYS.has(k))
      return {
        ok: false,
        error: `unknown property ${k} on phase 2 input`,
      };
  }
  if (
    !Rec.has(raw, "schemaVersion") ||
    raw["schemaVersion"] !== CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION
  )
    return {
      ok: false,
      error: `schemaVersion must equal ${CROSS_TARGET_TICK_DRILLDOWN_SCHEMA_VERSION}`,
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
  if (!Rec.has(raw, "tick") || !isSafeNat(raw["tick"]))
    return { ok: false, error: "tick must be a non-negative safe integer" };
  if (
    !Rec.has(raw, "referenceTarget") ||
    !isNonBlankWellFormed(raw["referenceTarget"])
  )
    return {
      ok: false,
      error: "referenceTarget must be a non-blank well-formed string",
    };
  const tolRes = validateSeamFloatPolicy(
    Rec.has(raw, "tolerance") ? raw["tolerance"] : undefined
  );
  if (Result.isFailure(tolRes)) return { ok: false, error: tolRes.failure };
  const p1DigestRaw = Rec.has(raw, "phase1VerdictDigest")
    ? raw["phase1VerdictDigest"]
    : undefined;
  if (p1DigestRaw !== undefined && !isSha256Digest(p1DigestRaw))
    return {
      ok: false,
      error: "phase1VerdictDigest must be a valid sha256 digest",
    };
  const p1TickRaw = Rec.has(raw, "phase1FirstDivergingTick")
    ? raw["phase1FirstDivergingTick"]
    : undefined;
  if (p1TickRaw !== undefined && !isSafeNat(p1TickRaw))
    return {
      ok: false,
      error: "phase1FirstDivergingTick must be a non-negative safe integer",
    };
  const p1TickDigestsRaw = Rec.has(raw, "phase1TickDigests")
    ? raw["phase1TickDigests"]
    : undefined;
  let phase1TickDigests: Map<string, H> | undefined;
  if (p1TickDigestsRaw !== undefined) {
    if (!isPlainRecord(p1TickDigestsRaw))
      return {
        ok: false,
        error:
          "phase1TickDigests must be a plain object mapping target names to sha256 digests",
      };
    phase1TickDigests = new Map<string, H>();
    for (const tk of Rec.keys(p1TickDigestsRaw)) {
      const dv = p1TickDigestsRaw[tk];
      if (!isNonBlankWellFormed(tk) || !isSha256Digest(dv))
        return {
          ok: false,
          error: `phase1TickDigests[${tk}] must map a non-blank target name to a valid sha256 digest`,
        };
      phase1TickDigests.set(tk, dv);
    }
  }
  return {
    ok: true,
    record: raw,
    policy: tolRes.success,
    p1TickRaw,
    phase1TickDigests,
  };
};

const checkPhase1TickDigestTargets = (args: {
  readonly phase1TickDigests: ReadonlyMap<string, H> | undefined;
  readonly declared: ReadonlySet<string>;
  readonly meta: HeaderMeta;
  readonly violations: Array<TwoPhaseFailureWitness>;
}): void => {
  if (args.phase1TickDigests === undefined) return;
  for (const tk of args.phase1TickDigests.keys()) {
    if (!args.declared.has(tk)) {
      args.violations.push({
        code: "undeclared-target",
        target: tk,
        tick: args.meta.tick,
        entity: "<snapshot>",
        field: "phase1TickDigests",
        expected: encodeSeamValue([...args.declared]),
        actual: tk,
        seed: args.meta.seed,
        caseId: args.meta.caseId,
        message: `phase1TickDigests contains undeclared target ${tk}`,
      });
    }
  }
};

const validateSnapshotHeader = (args: {
  readonly snap: unknown;
  readonly index: number;
  readonly meta: HeaderMeta;
  readonly declared: ReadonlySet<string>;
  readonly seenTargets: Set<string>;
  readonly violations: Array<TwoPhaseFailureWitness>;
}):
  | {
      readonly target: string;
      readonly snapTick: number;
      readonly snapDigest: unknown;
      readonly rawEntities: ReadonlyArray<unknown>;
    }
  | undefined => {
  const { snap, index, meta, declared, seenTargets, violations } = args;
  if (!isPlainRecord(snap)) {
    violations.push({
      code: "invalid-input",
      target: meta.referenceTarget,
      tick: meta.tick,
      entity: "<snapshot>",
      field: `snapshots[${String(index)}]`,
      expected: "plain snapshot object",
      actual: encodeSeamValue(snap),
      seed: meta.seed,
      caseId: meta.caseId,
      message: "snapshot entry must be a plain object",
    });
    return undefined;
  }
  for (const sk of Rec.keys(snap)) {
    if (!ALLOWED_SNAPSHOT_KEYS.has(sk)) {
      violations.push({
        code: "invalid-input",
        target: meta.referenceTarget,
        tick: meta.tick,
        entity: "<snapshot>",
        field: `snapshots[${String(index)}].${sk}`,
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
      field: `snapshots[${String(index)}].target`,
      expected: "non-blank target name",
      actual: encodeSeamValue(target),
      seed: meta.seed,
      caseId: meta.caseId,
      message: "snapshot target must be a non-blank string",
    });
    return undefined;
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
    return undefined;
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
    return undefined;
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
    return undefined;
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
  const rawEntities = Rec.has(snap, "entities") ? snap["entities"] : undefined;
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
    return undefined;
  }
  return { target, snapTick, snapDigest, rawEntities };
};

const validateEntityEntry = (args: {
  readonly ent: unknown;
  readonly index: number;
  readonly target: string;
  readonly meta: HeaderMeta;
  readonly violations: Array<TwoPhaseFailureWitness>;
}):
  | {
      readonly ok: true;
      readonly entName: string;
      readonly entFields: Record<string, unknown>;
      readonly extraKeyFound: boolean;
    }
  | { readonly ok: false } => {
  const { ent, index, target, meta, violations } = args;
  if (!isPlainRecord(ent)) {
    violations.push({
      code: "invalid-input",
      target,
      tick: meta.tick,
      entity: "<snapshot>",
      field: `entities[${String(index)}]`,
      expected: "{ entity, fields }",
      actual: encodeSeamValue(ent),
      seed: meta.seed,
      caseId: meta.caseId,
      message: `entity entry ${String(index)} on target ${target} must be a plain object`,
    });
    return { ok: false };
  }
  let extraKeyFound = false;
  for (const ek of Rec.keys(ent)) {
    if (!ALLOWED_ENTITY_KEYS.has(ek)) {
      extraKeyFound = true;
      violations.push({
        code: "invalid-input",
        target,
        tick: meta.tick,
        entity: "<snapshot>",
        field: `entities[${String(index)}].${ek}`,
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
    violations.push({
      code: "invalid-input",
      target,
      tick: meta.tick,
      entity: "<snapshot>",
      field: `entities[${String(index)}].entity`,
      expected: "non-blank entity id",
      actual: encodeSeamValue(entName),
      seed: meta.seed,
      caseId: meta.caseId,
      message: `entity id at index ${String(index)} on target ${target} must be non-blank`,
    });
    return { ok: false };
  }
  if (!isPlainRecord(entFields)) {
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
    return { ok: false };
  }
  return { ok: true, entName, entFields, extraKeyFound };
};

const pushMissingSnapshotTargets = (args: {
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
        tick: args.meta.tick,
        entity: "<snapshot>",
        field: "snapshots",
        expected: t,
        actual: '["missing"]',
        seed: args.meta.seed,
        caseId: args.meta.caseId,
        message: `missing tick snapshot for declared target ${t}`,
      });
    }
  }
};

const compareEntityFields = (args: {
  readonly peerName: string;
  readonly entityName: string;
  readonly refFields: Record<string, unknown>;
  readonly peerFields: Record<string, unknown>;
  readonly meta: HeaderMeta;
  readonly policy: SeamFloatPolicy;
  readonly violations: Array<TwoPhaseFailureWitness>;
  readonly toleratedDeviations: Array<DrilldownToleratedField>;
}): number => {
  const {
    peerName,
    entityName,
    refFields,
    peerFields,
    meta,
    policy,
    violations,
    toleratedDeviations,
  } = args;
  let checked = 0;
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
    checked += 1;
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
  return checked;
};

const pushPhase2EntityIssue = (
  violations: Array<TwoPhaseFailureWitness>,
  meta: HeaderMeta,
  target: string,
  entityName: string,
  kind: "missing" | "unexpected",
  fields: Record<string, unknown>
): void => {
  violations.push({
    code: kind === "missing" ? "missing-entity" : "unexpected-entity",
    target,
    tick: meta.tick,
    entity: entityName,
    field: "<entity>",
    expected: kind === "missing" ? encodeSeamValue(fields) : '["missing"]',
    actual: kind === "missing" ? '["missing"]' : encodeSeamValue(fields),
    seed: meta.seed,
    caseId: meta.caseId,
    message:
      kind === "missing"
        ? `entity ${entityName} missing on target ${target} at tick ${String(meta.tick)}`
        : `unexpected entity ${entityName} on target ${target} at tick ${String(meta.tick)}`,
  });
};

export const twoPhasePhase2Ops = {
  validatePhase2Header,
  checkPhase1TickDigestTargets,
  validateSnapshotHeader,
  validateEntityEntry,
  pushMissingSnapshotTargets,
  compareEntityFields,
  pushPhase2EntityIssue,
};
