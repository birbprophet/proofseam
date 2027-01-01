import * as A from "effect/Array";
import * as Num from "effect/Number";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";
import {
  canonicalJsonSignedZero,
  driftTraceOps,
  envelope,
} from "./stateful-drift-migration.ts";

const { nonEmptyTrace } = driftTraceOps;

export const FORBIDDEN_PROTO_KEYS = new Set([
  "__proto__",
  "constructor",
  "prototype",
]);
export const MAX_EXPR_DEPTH = 8;
export const MAX_JSON_DEPTH = 64;

export const isSafePropertyKey = (key: string): boolean =>
  key.length > 0 &&
  key.isWellFormed() &&
  !FORBIDDEN_PROTO_KEYS.has(key) &&
  !(key in {});

const isPlainJsonObject = (
  value: unknown
): value is Readonly<Record<string, S.Json>> =>
  typeof value === "object" && value !== null && !A.isArray(value);

export const asJsonRecord = (
  value: unknown
): Readonly<Record<string, S.Json>> | undefined =>
  isPlainJsonObject(value) ? value : undefined;

export const SafeDotPath = C.WellFormedString.check(
  S.makeFilter((raw) => {
    const segments = Str.split(".")(raw);
    return (
      (segments.length > 0 &&
        segments.length <= 16 &&
        A.every(segments, isSafePropertyKey)) ||
      "unsafe or malformed dot path"
    );
  })
);
export type SafeDotPath = typeof SafeDotPath.Type;

export const KeyedIsolationStep = S.Struct({
  event: S.Json,
  targetKey: S.optionalKey(S.Json),
  state: S.Json,
});
export type KeyedIsolationStep = typeof KeyedIsolationStep.Type;

export const KeyedIsolation = S.Struct({
  kind: S.Literal("keyed-isolation"),
  seamId: C.WellFormedString,
  keyMapPath: S.optionalKey(SafeDotPath),
  targetKeyPath: S.optionalKey(SafeDotPath),
  initialState: S.Json,
  steps: S.NonEmptyArray(KeyedIsolationStep).check(S.isMaxLength(256)),
});
export type KeyedIsolation = typeof KeyedIsolation.Type;

export type EventMatcher =
  | { readonly op: "eq"; readonly value: S.Json }
  | { readonly op: "field"; readonly path: string; readonly value: S.Json }
  | {
      readonly op: "and";
      readonly clauses: readonly [EventMatcher, ...Array<EventMatcher>];
    }
  | {
      readonly op: "or";
      readonly clauses: readonly [EventMatcher, ...Array<EventMatcher>];
    };

export const matcherDepth = (matcher: EventMatcher): number =>
  matcher.op === "and" || matcher.op === "or"
    ? 1 + A.max(A.map(matcher.clauses, matcherDepth), Num.Order)
    : 1;

export const StateProjection = S.Union([
  S.Struct({ kind: S.Literal("root") }),
  S.Struct({ kind: S.Literal("path"), path: SafeDotPath }),
  S.Struct({
    kind: S.Literal("paths"),
    paths: S.NonEmptyArray(SafeDotPath).check(S.isMaxLength(32)),
  }),
]);
export type StateProjection = typeof StateProjection.Type;

export const LatchedPropertyStep = S.Struct({
  event: S.Json,
  state: S.Json,
});
export type LatchedPropertyStep = typeof LatchedPropertyStep.Type;

type PreparedKeyedStep = {
  readonly key: string;
  readonly event: S.Json;
  readonly map: Readonly<Record<string, S.Json>>;
  readonly keys: ReadonlyArray<string>;
};

type PreparedLatchedStep =
  | { readonly event: S.Json; readonly holds: false }
  | {
      readonly event: S.Json;
      readonly holds: true;
      readonly proj: {
        readonly value: S.Json;
        readonly canonical: string;
      };
    };

const resolveDotPath = (
  root: S.Json,
  dotPath: string
):
  | { readonly found: true; readonly value: S.Json }
  | { readonly found: false; readonly reason: string } => {
  let cur: S.Json = root;
  for (const seg of Str.split(".")(dotPath)) {
    const rec = asJsonRecord(cur);
    if (rec === undefined)
      return { found: false, reason: `non-object before ${seg}` };
    if (!Rec.has(rec, seg))
      return { found: false, reason: `missing key ${seg}` };
    const next = rec[seg];
    if (next === undefined)
      return { found: false, reason: `missing key ${seg}` };
    cur = next;
  }
  return { found: true, value: cur };
};

const matchesEvent = (event: S.Json, matcher: EventMatcher): boolean => {
  switch (matcher.op) {
    case "eq":
      return (
        canonicalJsonSignedZero(event) ===
        canonicalJsonSignedZero(matcher.value)
      );
    case "field": {
      const res = resolveDotPath(event, matcher.path);
      return (
        res.found &&
        canonicalJsonSignedZero(res.value) ===
          canonicalJsonSignedZero(matcher.value)
      );
    }
    case "and":
      return A.every(matcher.clauses, (c) => matchesEvent(event, c));
    case "or":
      return A.some(matcher.clauses, (c) => matchesEvent(event, c));
  }
};

export const statefulDriftOps = {
  resolveDotPath,
  matchesEvent,
  extractKeyMap: (
    state: S.Json,
    keyMapPath: string | undefined,
    hasForbiddenProtoKey: (value: unknown) => boolean
  ):
    | {
        readonly ok: true;
        readonly map: Readonly<Record<string, S.Json>>;
        readonly keys: ReadonlyArray<string>;
      }
    | {
        readonly ok: false;
        readonly property: "missing-key-map" | "malformed-key-map";
        readonly reason: string;
      } => {
    if (hasForbiddenProtoKey(state))
      return {
        ok: false,
        property: "malformed-key-map",
        reason: "prototype-polluting key in state",
      };
    const resolved =
      keyMapPath === undefined
        ? { found: true as const, value: state }
        : resolveDotPath(state, keyMapPath);
    if (!resolved.found)
      return {
        ok: false,
        property: "missing-key-map",
        reason: resolved.reason,
      };
    const map = asJsonRecord(resolved.value);
    if (map === undefined)
      return {
        ok: false,
        property: "malformed-key-map",
        reason: "key map must be a JSON object",
      };
    const keys = A.sort(Rec.keys(map), Order.String);
    for (const key of keys) {
      if (!isSafePropertyKey(key))
        return {
          ok: false,
          property: "malformed-key-map",
          reason: `unsafe key ${key}`,
        };
    }
    return { ok: true, map, keys };
  },
  prepareKeyedSteps: (args: {
    readonly spec: KeyedIsolation;
    readonly initMap: Readonly<Record<string, S.Json>>;
    readonly resolveTargetKey: (
      step: KeyedIsolationStep,
      targetKeyPath: string | undefined
    ) =>
      | { readonly ok: true; readonly key: string }
      | { readonly ok: false; readonly reason: string };
    readonly extractKeyMap: (
      state: S.Json,
      keyMapPath: string | undefined
    ) =>
      | {
          readonly ok: true;
          readonly map: Readonly<Record<string, S.Json>>;
          readonly keys: ReadonlyArray<string>;
        }
      | {
          readonly ok: false;
          readonly property: "missing-key-map" | "malformed-key-map";
          readonly reason: string;
        };
  }):
    | { readonly ok: true; readonly prepared: ReadonlyArray<PreparedKeyedStep> }
    | { readonly ok: false; readonly witness: C.WitnessEnvelope } => {
    const { spec, initMap, resolveTargetKey, extractKeyMap } = args;
    const prepared: Array<PreparedKeyedStep> = [];
    let validPrevMap = initMap;
    const validPrefix: Array<S.Json> = [];
    for (let i = 0; i < spec.steps.length; i += 1) {
      const step = spec.steps[i];
      if (step === undefined) break;
      const tk = resolveTargetKey(step, spec.targetKeyPath);
      if (!tk.ok)
        return {
          ok: false,
          witness: nonEmptyTrace(
            spec.seamId,
            "ambiguous-target-key",
            spec.initialState,
            validPrefix,
            {
              step: i,
              event: step.event,
              ...(step.targetKey === undefined
                ? {}
                : { targetKey: step.targetKey }),
              reason: tk.reason,
            }
          ),
        };
      const extracted = extractKeyMap(step.state, spec.keyMapPath);
      if (!extracted.ok)
        return {
          ok: false,
          witness: nonEmptyTrace(
            spec.seamId,
            extracted.property,
            spec.initialState,
            validPrefix,
            {
              step: i,
              targetKey: tk.key,
              event: step.event,
              reason: extracted.reason,
            }
          ),
        };
      if (extracted.keys.length < 2)
        return {
          ok: false,
          witness: nonEmptyTrace(
            spec.seamId,
            "malformed-key-map",
            spec.initialState,
            validPrefix,
            {
              step: i,
              targetKey: tk.key,
              event: step.event,
              reason:
                extracted.keys.length === 0
                  ? "empty key map"
                  : "key map must contain at least 2 keys",
            }
          ),
        };
      if (!Rec.has(validPrevMap, tk.key) && !Rec.has(extracted.map, tk.key))
        return {
          ok: false,
          witness: nonEmptyTrace(
            spec.seamId,
            "unknown-target-key",
            spec.initialState,
            validPrefix,
            {
              step: i,
              targetKey: tk.key,
              event: step.event,
              reason: `targetKey ${tk.key} does not exist in prior or post state map`,
            }
          ),
        };
      prepared.push({
        key: tk.key,
        event: step.event,
        map: extracted.map,
        keys: extracted.keys,
      });
      validPrefix.push({ step: i, targetKey: tk.key, event: step.event });
      validPrevMap = extracted.map;
    }
    return { ok: true, prepared };
  },
  prepareLatchedSteps: <P>(args: {
    readonly seamId: string;
    readonly initialState: S.Json;
    readonly predicate: P;
    readonly projection: StateProjection;
    readonly steps: ReadonlyArray<LatchedPropertyStep>;
    readonly hasForbiddenProtoKey: (value: unknown) => boolean;
    readonly evalStatePredicate: (
      state: S.Json,
      pred: P
    ) =>
      | { readonly ok: true; readonly holds: boolean }
      | { readonly ok: false; readonly reason: string };
    readonly evalStateProjection: (
      state: S.Json,
      proj: StateProjection
    ) =>
      | {
          readonly ok: true;
          readonly value: S.Json;
          readonly canonical: string;
        }
      | { readonly ok: false; readonly reason: string };
  }):
    | {
        readonly ok: true;
        readonly initialLatched:
          | {
              readonly value: S.Json;
              readonly canonical: string;
              readonly latchedAtStep: number;
            }
          | undefined;
        readonly prepared: ReadonlyArray<PreparedLatchedStep>;
      }
    | { readonly ok: false; readonly witness: C.WitnessEnvelope } => {
    const {
      seamId,
      initialState,
      predicate,
      projection,
      steps,
      hasForbiddenProtoKey,
      evalStatePredicate,
      evalStateProjection,
    } = args;
    if (hasForbiddenProtoKey(initialState))
      return {
        ok: false,
        witness: envelope({
          kind: "counterexample",
          seamId,
          property: "malformed-state",
          input: initialState,
          observed: "prototype-polluting key in initialState",
        }),
      };
    if (!isPlainJsonObject(initialState))
      return {
        ok: false,
        witness: envelope({
          kind: "counterexample",
          seamId,
          property: "malformed-state",
          input: initialState,
          observed: "initialState must be a JSON object",
        }),
      };
    const initPred = evalStatePredicate(initialState, predicate);
    if (!initPred.ok)
      return {
        ok: false,
        witness: envelope({
          kind: "counterexample",
          seamId,
          property: "malformed-predicate",
          input: initialState,
          observed: initPred.reason,
        }),
      };
    let initialLatched:
      | {
          readonly value: S.Json;
          readonly canonical: string;
          readonly latchedAtStep: number;
        }
      | undefined;
    if (initPred.holds) {
      const initProj = evalStateProjection(initialState, projection);
      if (!initProj.ok)
        return {
          ok: false,
          witness: envelope({
            kind: "counterexample",
            seamId,
            property: "missing-projection",
            input: initialState,
            observed: initProj.reason,
          }),
        };
      initialLatched = {
        value: initProj.value,
        canonical: initProj.canonical,
        latchedAtStep: -1,
      };
    }
    const prepared: Array<PreparedLatchedStep> = [];
    const validPrefix: Array<S.Json> = [];
    for (let i = 0; i < steps.length; i += 1) {
      const step = steps[i];
      if (step === undefined) break;
      if (hasForbiddenProtoKey(step.event) || hasForbiddenProtoKey(step.state))
        return {
          ok: false,
          witness: nonEmptyTrace(
            seamId,
            "malformed-state",
            initialState,
            validPrefix,
            {
              step: i,
              event: step.event,
              reason: "prototype-polluting key in step",
            }
          ),
        };
      if (!isPlainJsonObject(step.state))
        return {
          ok: false,
          witness: nonEmptyTrace(
            seamId,
            "malformed-state",
            initialState,
            validPrefix,
            {
              step: i,
              event: step.event,
              reason: "step state must be a JSON object",
            }
          ),
        };
      const evaluatedPred = evalStatePredicate(step.state, predicate);
      if (!evaluatedPred.ok)
        return {
          ok: false,
          witness: nonEmptyTrace(
            seamId,
            "malformed-predicate",
            initialState,
            validPrefix,
            {
              step: i,
              event: step.event,
              reason: evaluatedPred.reason,
            }
          ),
        };
      if (evaluatedPred.holds) {
        const evaluatedProj = evalStateProjection(step.state, projection);
        if (!evaluatedProj.ok)
          return {
            ok: false,
            witness: nonEmptyTrace(
              seamId,
              "missing-projection",
              initialState,
              validPrefix,
              {
                step: i,
                event: step.event,
                reason: evaluatedProj.reason,
              }
            ),
          };
        prepared.push({
          event: step.event,
          holds: true,
          proj: {
            value: evaluatedProj.value,
            canonical: evaluatedProj.canonical,
          },
        });
      } else {
        prepared.push({ event: step.event, holds: false });
      }
      validPrefix.push({ step: i, event: step.event });
    }
    return { ok: true, initialLatched, prepared };
  },
};
