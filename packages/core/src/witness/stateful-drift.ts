import * as A from "effect/Array";
import * as Num from "effect/Number";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";

import * as C from "../contract/index.ts";
import {
  asJsonRecord,
  type EventMatcher as EventMatcherType,
  FORBIDDEN_PROTO_KEYS,
  isSafePropertyKey,
  type KeyedIsolation,
  type KeyedIsolationStep,
  LatchedPropertyStep,
  matcherDepth,
  MAX_EXPR_DEPTH,
  MAX_JSON_DEPTH,
  SafeDotPath,
  statefulDriftOps,
  StateProjection,
} from "./stateful-drift-helpers.ts";
import {
  canonicalJsonSignedZero,
  driftTraceOps,
  envelope,
} from "./stateful-drift-migration.ts";

export {
  isSafePropertyKey,
  KeyedIsolation,
  KeyedIsolationStep,
  LatchedPropertyStep,
  SafeDotPath,
  StateProjection,
} from "./stateful-drift-helpers.ts";
export {
  Aggregate,
  canonicalJsonSignedZero,
  checkMigration,
  inspectMigration,
  Interval,
  StatefulDriftError,
  traceDrift,
} from "./stateful-drift-migration.ts";

const { nonEmptyTrace } = driftTraceOps;
const {
  extractKeyMap: extractKeyMapWith,
  matchesEvent,
  prepareKeyedSteps,
  prepareLatchedSteps,
  resolveDotPath,
} = statefulDriftOps;

const checkProtoKey = (value: unknown, depth: number): boolean => {
  if (depth > MAX_JSON_DEPTH) return true;
  if (A.isArray(value))
    return A.some(value, (item) => checkProtoKey(item, depth + 1));
  const rec = asJsonRecord(value);
  if (rec === undefined) return false;
  for (const key of Object.getOwnPropertyNames(rec)) {
    if (FORBIDDEN_PROTO_KEYS.has(key)) return true;
    if (checkProtoKey(rec[key], depth + 1)) return true;
  }
  return false;
};

export const hasForbiddenProtoKey = (value: unknown): boolean =>
  checkProtoKey(value, 0);

const extractKeyMap = (state: S.Json, keyMapPath: string | undefined) =>
  extractKeyMapWith(state, keyMapPath, hasForbiddenProtoKey);

const resolveTargetKey = (
  step: KeyedIsolationStep,
  targetKeyPath: string | undefined
):
  | { readonly ok: true; readonly key: string }
  | { readonly ok: false; readonly reason: string } => {
  if (hasForbiddenProtoKey(step.event))
    return { ok: false, reason: "prototype-polluting key in event" };
  if (step.targetKey !== undefined && hasForbiddenProtoKey(step.targetKey))
    return { ok: false, reason: "prototype-polluting key in targetKey" };
  if (targetKeyPath !== undefined) {
    const evRes = resolveDotPath(step.event, targetKeyPath);
    if (!evRes.found)
      return {
        ok: false,
        reason: `missing event target key at ${targetKeyPath}`,
      };
    if (typeof evRes.value !== "string" || !isSafePropertyKey(evRes.value))
      return {
        ok: false,
        reason: `invalid event target key at ${targetKeyPath}`,
      };
    if (step.targetKey !== undefined) {
      if (
        typeof step.targetKey !== "string" ||
        !isSafePropertyKey(step.targetKey)
      )
        return { ok: false, reason: "invalid step targetKey" };
      if (step.targetKey !== evRes.value)
        return {
          ok: false,
          reason: `conflicting targetKey ${step.targetKey} vs ${evRes.value}`,
        };
    }
    return { ok: true, key: evRes.value };
  }
  const evObj = asJsonRecord(step.event);
  const hasEventTarget = evObj !== undefined && Rec.has(evObj, "targetKey");
  const evVal = hasEventTarget ? evObj["targetKey"] : undefined;
  if (step.targetKey !== undefined) {
    if (
      typeof step.targetKey !== "string" ||
      !isSafePropertyKey(step.targetKey)
    )
      return { ok: false, reason: "invalid step targetKey" };
    if (
      hasEventTarget &&
      (typeof evVal !== "string" ||
        !isSafePropertyKey(evVal) ||
        evVal !== step.targetKey)
    )
      return {
        ok: false,
        reason: "conflicting targetKey between step and event",
      };
    return { ok: true, key: step.targetKey };
  }
  if (!hasEventTarget)
    return { ok: false, reason: "missing targetKey on step and event" };
  if (typeof evVal !== "string" || !isSafePropertyKey(evVal))
    return { ok: false, reason: "invalid event targetKey" };
  return { ok: true, key: evVal };
};

export const checkKeyedIsolation = (
  spec: KeyedIsolation
): C.WitnessEnvelope | undefined => {
  const initRes = extractKeyMap(spec.initialState, spec.keyMapPath);
  if (!initRes.ok)
    return envelope({
      kind: "counterexample",
      seamId: spec.seamId,
      property: initRes.property,
      input: spec.initialState,
      observed: initRes.reason,
    });
  if (initRes.keys.length < 2)
    return envelope({
      kind: "counterexample",
      seamId: spec.seamId,
      property: "malformed-key-map",
      input: spec.initialState,
      observed:
        initRes.keys.length === 0
          ? "empty key map"
          : "key map must contain at least 2 keys",
    });
  const prep = prepareKeyedSteps({
    spec,
    initMap: initRes.map,
    resolveTargetKey,
    extractKeyMap,
  });
  if (!prep.ok) return prep.witness;
  const { prepared } = prep;
  let prevMap = initRes.map;
  let prevKeys = initRes.keys;
  const prefix: Array<S.Json> = [];
  for (let i = 0; i < prepared.length; i += 1) {
    const nextRes = prepared[i];
    if (nextRes === undefined) break;
    const allKeys = A.sort(
      A.dedupe([...prevKeys, ...nextRes.keys]),
      Order.String
    );
    const mutations: Array<S.Json> = [];
    for (const key of allKeys) {
      if (key === nextRes.key) continue;
      const had = Rec.has(prevMap, key);
      const has = Rec.has(nextRes.map, key);
      const beforeVal = had ? prevMap[key] : undefined;
      const afterVal = has ? nextRes.map[key] : undefined;
      if (had !== has) {
        mutations.push({
          key,
          change: had ? "deleted" : "added",
          ...(beforeVal === undefined ? {} : { before: beforeVal }),
          ...(afterVal === undefined ? {} : { after: afterVal }),
        });
      } else if (
        (beforeVal === undefined) !== (afterVal === undefined) ||
        (beforeVal !== undefined &&
          afterVal !== undefined &&
          canonicalJsonSignedZero(beforeVal) !==
            canonicalJsonSignedZero(afterVal))
      ) {
        mutations.push({
          key,
          change: "modified",
          ...(beforeVal === undefined ? {} : { before: beforeVal }),
          ...(afterVal === undefined ? {} : { after: afterVal }),
        });
      }
    }
    if (mutations.length > 0)
      return nonEmptyTrace(
        spec.seamId,
        "keyed-isolation-violation",
        spec.initialState,
        prefix,
        {
          step: i,
          targetKey: nextRes.key,
          event: nextRes.event,
          mutatedSiblings: mutations,
        }
      );
    prefix.push({ step: i, targetKey: nextRes.key, event: nextRes.event });
    prevMap = nextRes.map;
    prevKeys = nextRes.keys;
  }
  return undefined;
};

export type StatePredicate =
  | { readonly op: "eq"; readonly path: string; readonly value: S.Json }
  | { readonly op: "ne"; readonly path: string; readonly value: S.Json }
  | { readonly op: "gt"; readonly path: string; readonly value: number }
  | { readonly op: "gte"; readonly path: string; readonly value: number }
  | { readonly op: "lt"; readonly path: string; readonly value: number }
  | { readonly op: "lte"; readonly path: string; readonly value: number }
  | { readonly op: "exists"; readonly path: string }
  | {
      readonly op: "and";
      readonly clauses: readonly [StatePredicate, ...Array<StatePredicate>];
    }
  | {
      readonly op: "or";
      readonly clauses: readonly [StatePredicate, ...Array<StatePredicate>];
    }
  | { readonly op: "not"; readonly clause: StatePredicate };

const predicateDepth = (pred: StatePredicate): number => {
  if (pred.op === "not") return 1 + predicateDepth(pred.clause);
  if (pred.op === "and" || pred.op === "or")
    return 1 + A.max(A.map(pred.clauses, predicateDepth), Num.Order);
  return 1;
};

const StatePredicateRec: S.Codec<StatePredicate> = S.suspend(
  () => StatePredicate
);

export const StatePredicate: S.Codec<StatePredicate> = S.Union([
  S.Struct({ op: S.Literal("eq"), path: SafeDotPath, value: S.Json }),
  S.Struct({ op: S.Literal("ne"), path: SafeDotPath, value: S.Json }),
  S.Struct({ op: S.Literal("gt"), path: SafeDotPath, value: S.Finite }),
  S.Struct({ op: S.Literal("gte"), path: SafeDotPath, value: S.Finite }),
  S.Struct({ op: S.Literal("lt"), path: SafeDotPath, value: S.Finite }),
  S.Struct({ op: S.Literal("lte"), path: SafeDotPath, value: S.Finite }),
  S.Struct({ op: S.Literal("exists"), path: SafeDotPath }),
  S.Struct({
    op: S.Literal("and"),
    clauses: S.NonEmptyArray(StatePredicateRec).check(S.isMaxLength(16)),
  }),
  S.Struct({
    op: S.Literal("or"),
    clauses: S.NonEmptyArray(StatePredicateRec).check(S.isMaxLength(16)),
  }),
  S.Struct({ op: S.Literal("not"), clause: StatePredicateRec }),
]).check(
  S.makeFilter(
    (p) =>
      (predicateDepth(p) <= MAX_EXPR_DEPTH && !hasForbiddenProtoKey(p)) ||
      "invalid or over-nested predicate"
  )
);

export type EventMatcher = EventMatcherType;

const EventMatcherRec: S.Codec<EventMatcher> = S.suspend(() => EventMatcher);

export const EventMatcher: S.Codec<EventMatcher> = S.Union([
  S.Struct({ op: S.Literal("eq"), value: S.Json }),
  S.Struct({ op: S.Literal("field"), path: SafeDotPath, value: S.Json }),
  S.Struct({
    op: S.Literal("and"),
    clauses: S.NonEmptyArray(EventMatcherRec).check(S.isMaxLength(16)),
  }),
  S.Struct({
    op: S.Literal("or"),
    clauses: S.NonEmptyArray(EventMatcherRec).check(S.isMaxLength(16)),
  }),
]).check(
  S.makeFilter(
    (m) =>
      (matcherDepth(m) <= MAX_EXPR_DEPTH && !hasForbiddenProtoKey(m)) ||
      "invalid or over-nested event matcher"
  )
);

export const LatchedProperty = S.Struct({
  kind: S.Literal("latched-property"),
  seamId: C.WellFormedString,
  predicate: StatePredicate,
  projection: StateProjection,
  resetEvent: S.optionalKey(EventMatcher),
  initialState: S.Json,
  steps: S.NonEmptyArray(LatchedPropertyStep).check(S.isMaxLength(256)),
});
export type LatchedProperty = typeof LatchedProperty.Type;

type PredEval =
  | { readonly ok: true; readonly holds: boolean }
  | { readonly ok: false; readonly reason: string };

const evalStatePredicate = (state: S.Json, pred: StatePredicate): PredEval => {
  switch (pred.op) {
    case "eq": {
      const res = resolveDotPath(state, pred.path);
      return {
        ok: true,
        holds:
          res.found &&
          canonicalJsonSignedZero(res.value) ===
            canonicalJsonSignedZero(pred.value),
      };
    }
    case "ne": {
      const res = resolveDotPath(state, pred.path);
      return {
        ok: true,
        holds:
          res.found &&
          canonicalJsonSignedZero(res.value) !==
            canonicalJsonSignedZero(pred.value),
      };
    }
    case "exists": {
      const res = resolveDotPath(state, pred.path);
      return { ok: true, holds: res.found && res.value !== null };
    }
    case "gt":
    case "gte":
    case "lt":
    case "lte": {
      const res = resolveDotPath(state, pred.path);
      if (!res.found || res.value === null) return { ok: true, holds: false };
      if (typeof res.value !== "number" || !Number.isFinite(res.value))
        return { ok: false, reason: `non-numeric value at ${pred.path}` };
      if (pred.op === "gt") return { ok: true, holds: res.value > pred.value };
      if (pred.op === "gte")
        return { ok: true, holds: res.value >= pred.value };
      if (pred.op === "lt") return { ok: true, holds: res.value < pred.value };
      return { ok: true, holds: res.value <= pred.value };
    }
    case "not": {
      const inner = evalStatePredicate(state, pred.clause);
      return inner.ok ? { ok: true, holds: !inner.holds } : inner;
    }
    case "and":
    case "or": {
      let acc = pred.op === "and";
      for (const clause of pred.clauses) {
        const res = evalStatePredicate(state, clause);
        if (!res.ok) return res;
        acc = pred.op === "and" ? acc && res.holds : acc || res.holds;
      }
      return { ok: true, holds: acc };
    }
  }
};

const evalStateProjection = (
  state: S.Json,
  proj: StateProjection
):
  | {
      readonly ok: true;
      readonly value: S.Json;
      readonly canonical: string;
    }
  | { readonly ok: false; readonly reason: string } => {
  if (proj.kind === "root")
    return {
      ok: true,
      value: state,
      canonical: canonicalJsonSignedZero(state),
    };
  if (proj.kind === "path") {
    const res = resolveDotPath(state, proj.path);
    if (!res.found)
      return {
        ok: false,
        reason: `missing projection ${proj.path}: ${res.reason}`,
      };
    return {
      ok: true,
      value: res.value,
      canonical: canonicalJsonSignedZero(res.value),
    };
  }
  const sorted = A.sort(A.dedupe(proj.paths), Order.String);
  const out: Record<string, S.Json> = {};
  for (const p of sorted) {
    const res = resolveDotPath(state, p);
    if (!res.found)
      return { ok: false, reason: `missing projection ${p}: ${res.reason}` };
    out[p] = res.value;
  }
  return { ok: true, value: out, canonical: canonicalJsonSignedZero(out) };
};

export const checkLatchedProperty = (
  spec: LatchedProperty
): C.WitnessEnvelope | undefined => {
  const prep = prepareLatchedSteps({
    seamId: spec.seamId,
    initialState: spec.initialState,
    predicate: spec.predicate,
    projection: spec.projection,
    steps: spec.steps,
    hasForbiddenProtoKey,
    evalStatePredicate,
    evalStateProjection,
  });
  if (!prep.ok) return prep.witness;
  let latched = prep.initialLatched;
  const { prepared } = prep;
  let verifiedPostLatchSteps = 0;
  const prefix: Array<S.Json> = [];
  for (let i = 0; i < prepared.length; i += 1) {
    const step = prepared[i];
    if (step === undefined) break;
    const isReset =
      spec.resetEvent !== undefined &&
      matchesEvent(step.event, spec.resetEvent);
    const predRes = step;
    if (isReset) {
      if (predRes.holds) {
        const projRes = predRes.proj;
        latched = {
          value: projRes.value,
          canonical: projRes.canonical,
          latchedAtStep: i,
        };
      } else {
        latched = undefined;
      }
    } else if (latched !== undefined) {
      if (!predRes.holds)
        return nonEmptyTrace(
          spec.seamId,
          "unlatched-without-reset",
          spec.initialState,
          prefix,
          {
            step: i,
            event: step.event,
            latchedAtStep: latched.latchedAtStep,
            expectedLatched: true,
            observedLatched: false,
          }
        );
      const projRes = predRes.proj;
      if (projRes.canonical !== latched.canonical)
        return nonEmptyTrace(
          spec.seamId,
          "latched-projection-drift",
          spec.initialState,
          prefix,
          {
            step: i,
            event: step.event,
            latchedAtStep: latched.latchedAtStep,
            expected: latched.value,
            observed: projRes.value,
          }
        );
      verifiedPostLatchSteps += 1;
    } else if (predRes.holds) {
      const projRes = predRes.proj;
      latched = {
        value: projRes.value,
        canonical: projRes.canonical,
        latchedAtStep: i,
      };
    }
    prefix.push({ step: i, event: step.event });
  }
  if (verifiedPostLatchSteps === 0)
    return nonEmptyTrace(
      spec.seamId,
      "vacuous-latch-check",
      spec.initialState,
      prefix,
      {
        reason:
          latched === undefined
            ? "latch predicate never held during the trace"
            : "zero post-latch non-reset transitions verified the latched projection",
        verifiedPostLatchSteps,
      }
    );
  return undefined;
};
