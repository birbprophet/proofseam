import type * as C from "@proofseam/core/contract";
import type * as S from "effect/Schema";

export const CASES = [
  "keyedPass",
  "keyedSiblingBleed",
  "keyedAmbiguousTarget",
  "keyedMissingMap",
  "keyedValidNegCtrl",
  "keyedVacuousNegCtrl",
  "latchedPass",
  "latchedPassWithReset",
  "latchedDrift",
  "latchedUnlatchWithoutReset",
  "latchedValidNegCtrl",
  "latchedVacuousNegCtrl",
] as const;

export type CaseKind = (typeof CASES)[number];

const buildInput = (kind: CaseKind, id: number): S.Json => {
  const seamId = `seam-${kind}-${String(id)}`;
  switch (kind) {
    case "keyedPass":
      return {
        kind: "keyed-isolation",
        seamId,
        keyMapPath: "balls",
        initialState: { balls: { a: { x: id }, b: { x: 100 } } },
        steps: [
          {
            targetKey: "a",
            event: { op: "move", dx: 1 },
            state: { balls: { a: { x: id + 1 }, b: { x: 100 } } },
          },
        ],
      };
    case "keyedSiblingBleed":
      return {
        kind: "keyed-isolation",
        seamId,
        initialState: { a: { x: id }, b: { x: 100 } },
        steps: [
          {
            targetKey: "a",
            event: { op: "move" },
            state: { a: { x: id + 1 }, b: { x: 101 } },
          },
        ],
      };
    case "keyedAmbiguousTarget":
      return {
        kind: "keyed-isolation",
        seamId,
        initialState: { a: { x: id }, b: { x: 100 } },
        steps: [
          {
            targetKey: "a",
            event: { targetKey: "b" },
            state: { a: { x: id + 1 }, b: { x: 100 } },
          },
        ],
      };
    case "keyedMissingMap":
      return {
        kind: "keyed-isolation",
        seamId,
        keyMapPath: "balls",
        initialState: { balls: { a: 1, b: 2 } },
        steps: [{ targetKey: "a", event: {}, state: {} }],
      };
    case "keyedValidNegCtrl":
      return {
        kind: "keyed-isolation",
        seamId,
        initialState: { a: id, b: 50 },
        steps: [{ targetKey: "a", event: "step", state: { a: id + 1, b: 50 } }],
        negativeControl: {
          step: { targetKey: "a", event: "bleed", state: { a: id + 2, b: 51 } },
        },
      };
    case "keyedVacuousNegCtrl":
      return {
        kind: "keyed-isolation",
        seamId,
        initialState: { a: id, b: 50 },
        steps: [{ targetKey: "a", event: "step", state: { a: id + 1, b: 50 } }],
        negativeControl: {
          step: { targetKey: "a", event: "safe", state: { a: id + 2, b: 50 } },
        },
      };
    case "latchedPass":
      return {
        kind: "latched-property",
        seamId,
        predicate: { op: "eq", path: "finished", value: true },
        projection: { kind: "path", path: "finishTick" },
        initialState: { finished: false, finishTick: null, sub: 0 },
        steps: [
          {
            event: "cross",
            state: { finished: true, finishTick: id, sub: 1 },
          },
          {
            event: "substep",
            state: { finished: true, finishTick: id, sub: 2 },
          },
        ],
      };
    case "latchedPassWithReset":
      return {
        kind: "latched-property",
        seamId,
        predicate: { op: "eq", path: "finished", value: true },
        projection: { kind: "paths", paths: ["rank", "finishTick"] },
        resetEvent: { op: "field", path: "type", value: "reset" },
        initialState: { finished: false, finishTick: null, rank: null },
        steps: [
          {
            event: { type: "cross" },
            state: { finished: true, finishTick: id, rank: 1 },
          },
          {
            event: { type: "substep" },
            state: { finished: true, finishTick: id, rank: 1 },
          },
          {
            event: { type: "reset" },
            state: { finished: false, finishTick: null, rank: null },
          },
          {
            event: { type: "cross" },
            state: { finished: true, finishTick: id + 5, rank: 2 },
          },
        ],
      };
    case "latchedDrift":
      return {
        kind: "latched-property",
        seamId,
        predicate: { op: "eq", path: "finished", value: true },
        projection: { kind: "path", path: "finishTick" },
        initialState: { finished: false, finishTick: null },
        steps: [
          { event: "cross", state: { finished: true, finishTick: id } },
          { event: "substep", state: { finished: true, finishTick: id + 1 } },
        ],
      };
    case "latchedUnlatchWithoutReset":
      return {
        kind: "latched-property",
        seamId,
        predicate: { op: "eq", path: "finished", value: true },
        projection: { kind: "path", path: "finishTick" },
        resetEvent: { op: "eq", value: "explicit-reset" },
        initialState: { finished: true, finishTick: id },
        steps: [
          { event: "other", state: { finished: false, finishTick: null } },
        ],
      };
    case "latchedValidNegCtrl":
      return {
        kind: "latched-property",
        seamId,
        predicate: { op: "eq", path: "finished", value: true },
        projection: { kind: "path", path: "finishTick" },
        initialState: { finished: true, finishTick: id },
        steps: [{ event: "sub", state: { finished: true, finishTick: id } }],
        negativeControl: {
          step: {
            event: "overwrite",
            state: { finished: true, finishTick: id + 1 },
          },
        },
      };
    case "latchedVacuousNegCtrl":
      return {
        kind: "latched-property",
        seamId,
        predicate: { op: "eq", path: "finished", value: true },
        projection: { kind: "path", path: "finishTick" },
        initialState: { finished: true, finishTick: id },
        steps: [{ event: "sub", state: { finished: true, finishTick: id } }],
        negativeControl: {
          step: { event: "noop", state: { finished: true, finishTick: id } },
        },
      };
  }
};

export const expected = (
  kind: CaseKind
): {
  readonly exitCode: number;
  readonly verdict: C.GateVerdict["verdict"];
} => {
  switch (kind) {
    case "keyedPass":
    case "keyedValidNegCtrl":
    case "latchedPass":
    case "latchedPassWithReset":
    case "latchedValidNegCtrl":
      return { exitCode: 0, verdict: "PASS_SEALED" };
    case "keyedVacuousNegCtrl":
    case "latchedVacuousNegCtrl":
      return { exitCode: 2, verdict: "VACUOUS_CHECK" };
    case "keyedSiblingBleed":
    case "keyedAmbiguousTarget":
    case "keyedMissingMap":
    case "latchedDrift":
    case "latchedUnlatchWithoutReset":
      return { exitCode: 2, verdict: "IMPL_VIOLATION" };
  }
};

export const statefulDriftCasesOps = { buildInput };

export const BAD_NEG_CONTROLS: ReadonlyArray<{
  readonly name: string;
  readonly raw: string;
}> = [
  {
    name: "keyed-unknown-target",
    raw: JSON.stringify({
      kind: "keyed-isolation",
      seamId: "s",
      initialState: { a: 1, b: 2 },
      steps: [{ targetKey: "a", event: {}, state: { a: 2, b: 2 } }],
      negativeControl: {
        step: { targetKey: "c", event: {}, state: { a: 2, b: 2 } },
      },
    }),
  },
  {
    name: "keyed-single-key",
    raw: JSON.stringify({
      kind: "keyed-isolation",
      seamId: "s",
      initialState: { a: 1, b: 2 },
      steps: [{ targetKey: "a", event: {}, state: { a: 2, b: 2 } }],
      negativeControl: {
        initialState: { a: 1 },
        steps: [{ targetKey: "a", event: {}, state: { a: 2 } }],
      },
    }),
  },
  {
    name: "keyed-ctor-target",
    raw: JSON.stringify({
      kind: "keyed-isolation",
      seamId: "s",
      initialState: { a: 1, b: 2 },
      steps: [{ targetKey: "a", event: {}, state: { a: 2, b: 2 } }],
      negativeControl: {
        step: {
          targetKey: "constructor",
          event: {},
          state: { a: 2, b: 2 },
        },
      },
    }),
  },
  {
    name: "keyed-nested-proto",
    raw: '{"kind":"keyed-isolation","seamId":"s","initialState":{"a":1,"b":2},"steps":[{"targetKey":"a","event":{},"state":{"a":2,"b":2}}],"negativeControl":{"step":{"targetKey":"a","event":{},"state":{"a":2,"b":2,"__proto__":{"bad":1}}}}}',
  },
  {
    name: "latched-missing-proj",
    raw: JSON.stringify({
      kind: "latched-property",
      seamId: "s",
      predicate: { op: "eq", path: "done", value: true },
      projection: { kind: "path", path: "tick" },
      initialState: { done: true, tick: 1 },
      steps: [{ event: "sub", state: { done: true, tick: 1 } }],
      negativeControl: {
        step: { event: "drop", state: { done: true } },
      },
    }),
  },
  {
    name: "latched-vacuous-ctrl",
    raw: JSON.stringify({
      kind: "latched-property",
      seamId: "s",
      predicate: { op: "eq", path: "done", value: true },
      projection: { kind: "path", path: "tick" },
      initialState: { done: true, tick: 1 },
      steps: [{ event: "sub", state: { done: true, tick: 1 } }],
      negativeControl: {
        initialState: { done: false, tick: 0 },
        steps: [{ event: "end", state: { done: true, tick: 1 } }],
      },
    }),
  },
  {
    name: "latched-nested-proto",
    raw: '{"kind":"latched-property","seamId":"s","predicate":{"op":"eq","path":"done","value":true},"projection":{"kind":"path","path":"tick"},"initialState":{"done":true,"tick":1},"steps":[{"event":"sub","state":{"done":true,"tick":1}}],"negativeControl":{"step":{"event":"bad","state":{"done":true,"tick":1,"constructor":{"x":1}}}}}',
  },
  {
    name: "keyed-malformed-suffix",
    raw: JSON.stringify({
      kind: "keyed-isolation",
      seamId: "s",
      initialState: { a: 1, b: 2 },
      steps: [{ event: 0, targetKey: "a", state: { a: 2, b: 2 } }],
      negativeControl: {
        steps: [
          { event: 0, targetKey: "a", state: { a: 2, b: 3 } },
          { event: 1, state: { a: 2, b: 3 } },
        ],
      },
    }),
  },
  {
    name: "latched-malformed-suffix",
    raw: JSON.stringify({
      kind: "latched-property",
      seamId: "s",
      predicate: { op: "eq", path: "done", value: true },
      projection: { kind: "path", path: "tick" },
      initialState: { done: true, tick: 1 },
      steps: [{ event: "sub", state: { done: true, tick: 1 } }],
      negativeControl: {
        steps: [
          { event: "drift", state: { done: true, tick: 2 } },
          { event: "corrupt", state: null },
        ],
      },
    }),
  },
  {
    name: "latched-missing-proj-suffix",
    raw: JSON.stringify({
      kind: "latched-property",
      seamId: "s",
      predicate: { op: "eq", path: "done", value: true },
      projection: { kind: "path", path: "tick" },
      initialState: { done: true, tick: 1 },
      steps: [{ event: "sub", state: { done: true, tick: 1 } }],
      negativeControl: {
        steps: [
          { event: "drift", state: { done: true, tick: 2 } },
          { event: "drop", state: { done: true } },
        ],
      },
    }),
  },
  {
    name: "keyed-null-init",
    raw: JSON.stringify({
      kind: "keyed-isolation",
      seamId: "s",
      initialState: { a: 1, b: 2 },
      steps: [{ event: 0, targetKey: "a", state: { a: 2, b: 2 } }],
      negativeControl: {
        initialState: null,
        steps: [{ event: 0, targetKey: "a", state: { a: 2, b: 3 } }],
      },
    }),
  },
  {
    name: "latched-null-init",
    raw: JSON.stringify({
      kind: "latched-property",
      seamId: "s",
      predicate: { op: "eq", path: "done", value: true },
      projection: { kind: "path", path: "tick" },
      initialState: { done: true, tick: 1 },
      steps: [{ event: "sub", state: { done: true, tick: 1 } }],
      negativeControl: {
        initialState: null,
        steps: [{ event: "drift", state: { done: true, tick: 2 } }],
      },
    }),
  },
];
