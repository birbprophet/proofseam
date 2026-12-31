import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import {
  checkKeyedIsolation,
  checkLatchedProperty,
  EventMatcher,
  KeyedIsolation,
  LatchedProperty,
  SafeDotPath,
  StatePredicate,
} from "@proofseam/core/witness/stateful-drift";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

const STRICT = { onExcessProperty: "error" } as const;

const decKeyed = S.decodeUnknownResult(KeyedIsolation);
const decLatched = S.decodeUnknownResult(LatchedProperty);
const decPath = S.decodeUnknownResult(SafeDotPath);
const decPred = S.decodeUnknownResult(StatePredicate);
const decMatcher = S.decodeUnknownResult(EventMatcher);

type BallEntry = {
  readonly x: number;
  readonly scored: boolean;
};

const buildNested = (
  nested: boolean,
  balls: Readonly<Record<string, S.Json>>
): S.Json => (nested ? { world: { balls } } : balls);

const protoMap = (
  protoKey: "__proto__" | "constructor" | "prototype"
): S.Json => {
  const obj = { ballA: { x: 1 }, ballB: { x: 2 } };
  Object.defineProperty(obj, protoKey, {
    value: { polluted: true },
    enumerable: true,
    configurable: true,
    writable: true,
  });
  return obj;
};

it.live(
  "keyed-isolation accepts sibling-invariant traces and fails closed on sibling mutations with canonical order-invariant witnesses",
  () =>
    Effect.gen(function* () {
      const modes = [
        "clean",
        "modifySibling",
        "addSibling",
        "deleteSibling",
        "targetLifecycle",
      ] as const;
      const seen = new Set<(typeof modes)[number]>();
      const verdict = yield* checkTape({
        seed: 0x563_0001,
        runs: 96,
        gen: (t) => ({
          mode: t.pick(modes) ?? "clean",
          nested: t.int(0, 1) === 1,
          useTargetKeyPath: t.int(0, 1) === 1,
          stepCount: t.int(1, 5),
          failAt: t.int(0, 4),
          delta: t.int(1, 20),
        }),
        prop: ({ mode, nested, useTargetKeyPath, stepCount, failAt, delta }) =>
          Effect.sync(() => {
            seen.add(mode);
            const targetIdx = failAt % stepCount;
            const initEntries: ReadonlyArray<readonly [string, BallEntry]> = [
              ["ballA", { x: 0, scored: false }],
              ["ballB", { x: 10, scored: false }],
              ["ballC", { x: 20, scored: false }],
            ];
            const initBalls = Rec.fromEntries(initEntries);
            const initBallsRev = Rec.fromEntries([
              ["ballC", { scored: false, x: 20 }],
              ["ballB", { scored: false, x: 10 }],
              ["ballA", { scored: false, x: 0 }],
            ]);
            let cur = Rec.fromEntries(initEntries);
            const steps: Array<{
              readonly event: S.Json;
              readonly targetKey?: S.Json;
              readonly state: S.Json;
            }> = [];
            const stepsRev: Array<{
              readonly event: S.Json;
              readonly targetKey?: S.Json;
              readonly state: S.Json;
            }> = [];
            for (let i = 0; i < stepCount; i += 1) {
              const target = i % 2 === 0 ? "ballA" : "ballB";
              const sibling = target === "ballA" ? "ballB" : "ballA";
              const next = Rec.fromEntries(Rec.toEntries(cur));
              if (mode === "targetLifecycle" && i === targetIdx) {
                delete next[target];
              } else {
                next[target] = { x: (i + 1) * delta, scored: false };
              }
              if (i === targetIdx) {
                if (mode === "modifySibling") {
                  next[sibling] = { x: 999 + delta, scored: true };
                  next["ballC"] = { x: -delta, scored: true };
                } else if (mode === "addSibling") {
                  next["ball0"] = { x: delta, scored: false };
                  next["ballC"] = { x: -delta, scored: true };
                } else if (mode === "deleteSibling") {
                  delete next["ballC"];
                }
              }
              const ev: S.Json = useTargetKeyPath
                ? { meta: { actor: target }, step: i }
                : { targetKey: target, step: i };
              const nextRev = Rec.fromEntries(A.reverse(Rec.toEntries(next)));
              steps.push({
                event: ev,
                ...(useTargetKeyPath ? {} : { targetKey: target }),
                state: buildNested(nested, next),
              });
              stepsRev.push({
                event: ev,
                ...(useTargetKeyPath ? {} : { targetKey: target }),
                state: buildNested(nested, nextRev),
              });
              cur = next;
            }
            const [s0, ...sRest] = steps;
            const [r0, ...rRest] = stepsRev;
            assert.isDefined(s0);
            assert.isDefined(r0);
            const spec: KeyedIsolation = {
              kind: "keyed-isolation",
              seamId: "twin-ball",
              ...(nested ? { keyMapPath: "world.balls" } : {}),
              ...(useTargetKeyPath ? { targetKeyPath: "meta.actor" } : {}),
              initialState: buildNested(nested, initBalls),
              steps: [s0, ...sRest],
            };
            const specRev: KeyedIsolation = {
              ...spec,
              initialState: buildNested(nested, initBallsRev),
              steps: [r0, ...rRest],
            };
            assert.isTrue(Result.isSuccess(decKeyed(spec, STRICT)));
            const hit = checkKeyedIsolation(spec);
            const hitRev = checkKeyedIsolation(specRev);
            if (mode === "clean" || mode === "targetLifecycle") {
              assert.isUndefined(hit);
              assert.isUndefined(hitRev);
              return;
            }
            assert.isDefined(hit);
            assert.isDefined(hitRev);
            assert.strictEqual(hit.kind, "trace");
            assert.strictEqual(hit.property, "keyed-isolation-violation");
            assert.strictEqual(hit.witnessDigest, hitRev.witnessDigest);
            assert.isTrue(S.is(C.WitnessEnvelope)(hit));
            if (hit.kind !== "trace") return;
            assert.strictEqual(hit.events.length, targetIdx + 1);
            const last = hit.events[hit.events.length - 1];
            assert.isObject(last);
            if (
              typeof last === "object" &&
              last !== null &&
              "mutatedSiblings" in last &&
              A.isArray(last.mutatedSiblings)
            ) {
              const keys = A.map(last.mutatedSiblings, (m) =>
                typeof m === "object" &&
                m !== null &&
                "key" in m &&
                typeof m.key === "string"
                  ? m.key
                  : ""
              );
              const sorted = A.sort(keys, Order.String);
              assert.deepStrictEqual(keys, sorted);
              if (mode === "modifySibling") assert.strictEqual(keys.length, 2);
              if (mode === "addSibling")
                assert.deepStrictEqual(keys, ["ball0", "ballC"]);
              if (mode === "deleteSibling")
                assert.deepStrictEqual(keys, ["ballC"]);
              if (mode === "addSibling" || mode === "deleteSibling") {
                const expectedChange =
                  mode === "addSibling" ? "added" : "deleted";
                assert.isTrue(
                  A.some(
                    last.mutatedSiblings,
                    (m) =>
                      typeof m === "object" &&
                      m !== null &&
                      "change" in m &&
                      m.change === expectedChange
                  )
                );
              }
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], [...modes]);
    })
);

it.live(
  "keyed-isolation fails closed on missing/malformed key maps, prototype pollution, and ambiguous target keys",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          fault: [
            "initNull",
            "initEmpty",
            "initMissingPath",
            "initProto",
            "stepMissingPath",
            "stepArray",
            "stepProto",
            "missingTarget",
            "arrayTarget",
            "conflictStepEvent",
            "conflictTargetPath",
            "missingTargetPath",
            "protoEvent",
            "unsafeKeyInMap",
          ],
        } as const,
        prop: ({ fault }) =>
          Effect.sync(() => {
            let spec: KeyedIsolation;
            let expectedProp: string;
            switch (fault) {
              case "initNull":
                expectedProp = "malformed-key-map";
                spec = {
                  kind: "keyed-isolation",
                  seamId: "s",
                  initialState: null,
                  steps: [{ targetKey: "a", event: {}, state: { a: 1, b: 2 } }],
                };
                break;
              case "initEmpty":
                expectedProp = "malformed-key-map";
                spec = {
                  kind: "keyed-isolation",
                  seamId: "s",
                  initialState: {},
                  steps: [{ targetKey: "a", event: {}, state: { a: 1, b: 2 } }],
                };
                break;
              case "initMissingPath":
                expectedProp = "missing-key-map";
                spec = {
                  kind: "keyed-isolation",
                  seamId: "s",
                  keyMapPath: "world.balls",
                  initialState: { world: {} },
                  steps: [
                    {
                      targetKey: "a",
                      event: {},
                      state: { world: { balls: { a: 1 } } },
                    },
                  ],
                };
                break;
              case "initProto":
                expectedProp = "malformed-key-map";
                spec = {
                  kind: "keyed-isolation",
                  seamId: "s",
                  initialState: protoMap("__proto__"),
                  steps: [
                    {
                      targetKey: "ballA",
                      event: {},
                      state: { ballA: { x: 2 }, ballB: { x: 2 } },
                    },
                  ],
                };
                break;
              case "stepMissingPath":
                expectedProp = "missing-key-map";
                spec = {
                  kind: "keyed-isolation",
                  seamId: "s",
                  keyMapPath: "balls",
                  initialState: { balls: { a: 1, b: 2 } },
                  steps: [{ targetKey: "a", event: {}, state: {} }],
                };
                break;
              case "stepArray":
                expectedProp = "malformed-key-map";
                spec = {
                  kind: "keyed-isolation",
                  seamId: "s",
                  initialState: { a: 1, b: 2 },
                  steps: [{ targetKey: "a", event: {}, state: [1, 2] }],
                };
                break;
              case "stepProto":
                expectedProp = "malformed-key-map";
                spec = {
                  kind: "keyed-isolation",
                  seamId: "s",
                  initialState: { ballA: { x: 1 }, ballB: { x: 2 } },
                  steps: [
                    {
                      targetKey: "ballA",
                      event: {},
                      state: protoMap("constructor"),
                    },
                  ],
                };
                break;
              case "missingTarget":
                expectedProp = "ambiguous-target-key";
                spec = {
                  kind: "keyed-isolation",
                  seamId: "s",
                  initialState: { a: 1, b: 2 },
                  steps: [{ event: { op: "tick" }, state: { a: 2, b: 2 } }],
                };
                break;
              case "arrayTarget":
                expectedProp = "ambiguous-target-key";
                spec = {
                  kind: "keyed-isolation",
                  seamId: "s",
                  initialState: { a: 1, b: 2 },
                  steps: [
                    {
                      targetKey: ["a", "b"],
                      event: {},
                      state: { a: 2, b: 2 },
                    },
                  ],
                };
                break;
              case "conflictStepEvent":
                expectedProp = "ambiguous-target-key";
                spec = {
                  kind: "keyed-isolation",
                  seamId: "s",
                  initialState: { a: 1, b: 2 },
                  steps: [
                    {
                      targetKey: "a",
                      event: { targetKey: "b" },
                      state: { a: 2, b: 2 },
                    },
                  ],
                };
                break;
              case "conflictTargetPath":
                expectedProp = "ambiguous-target-key";
                spec = {
                  kind: "keyed-isolation",
                  seamId: "s",
                  targetKeyPath: "actor",
                  initialState: { a: 1, b: 2 },
                  steps: [
                    {
                      targetKey: "a",
                      event: { actor: "b" },
                      state: { a: 2, b: 2 },
                    },
                  ],
                };
                break;
              case "missingTargetPath":
                expectedProp = "ambiguous-target-key";
                spec = {
                  kind: "keyed-isolation",
                  seamId: "s",
                  targetKeyPath: "actor",
                  initialState: { a: 1, b: 2 },
                  steps: [
                    {
                      targetKey: "a",
                      event: { other: "a" },
                      state: { a: 2, b: 2 },
                    },
                  ],
                };
                break;
              case "protoEvent":
                expectedProp = "ambiguous-target-key";
                spec = {
                  kind: "keyed-isolation",
                  seamId: "s",
                  initialState: { a: 1, b: 2 },
                  steps: [
                    {
                      targetKey: "a",
                      event: protoMap("prototype"),
                      state: { a: 2, b: 2 },
                    },
                  ],
                };
                break;
              case "unsafeKeyInMap":
                expectedProp = "malformed-key-map";
                spec = {
                  kind: "keyed-isolation",
                  seamId: "s",
                  initialState: { a: 1, toString: 2 },
                  steps: [
                    {
                      targetKey: "a",
                      event: {},
                      state: { a: 2, toString: 2 },
                    },
                  ],
                };
                break;
            }
            const hit = checkKeyedIsolation(spec);
            assert.isDefined(hit, fault);
            assert.strictEqual(hit.property, expectedProp, fault);
            assert.isTrue(S.is(C.WitnessEnvelope)(hit), fault);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.live(
  "latched-property enforces post-latch invariance, reset semantics, and fail-closed diagnostics",
  () =>
    Effect.gen(function* () {
      const cases = [
        "cleanLatch",
        "cleanWithReset",
        "cleanInitialLatch",
        "projectionDrift",
        "unlatchWithoutReset",
        "missingProjection",
        "nonNumericPredicate",
      ] as const;
      const seen = new Set<(typeof cases)[number]>();
      const verdict = yield* checkTape({
        seed: 0x563_0002,
        runs: 84,
        gen: (t) => ({
          mode: t.pick(cases) ?? "cleanLatch",
          multiPath: t.int(0, 1) === 1,
          finishTick: t.int(1, 50),
          driftDelta: t.int(1, 10),
        }),
        prop: ({ mode, multiPath, finishTick, driftDelta }) =>
          Effect.sync(() => {
            seen.add(mode);
            const predicate: StatePredicate = {
              op: "and",
              clauses: [
                { op: "gte", path: "ball.x", value: 100 },
                { op: "exists", path: "ball.finishTick" },
              ],
            };
            const projection = multiPath
              ? ({
                  kind: "paths",
                  paths: ["ball.finishPos", "ball.finishTick"],
                } as const)
              : ({ kind: "path", path: "ball.finishTick" } as const);
            const projectionRev = multiPath
              ? ({
                  kind: "paths",
                  paths: ["ball.finishTick", "ball.finishPos"],
                } as const)
              : projection;
            const resetEvent: EventMatcher = {
              op: "field",
              path: "type",
              value: "reset",
            };
            const preState: S.Json = {
              ball: { x: 50, finishTick: null, finishPos: 0, frame: 1 },
            };
            const latchedState: S.Json = {
              ball: {
                x: 105,
                finishTick,
                finishPos: 100,
                frame: 2,
              },
            };
            const latchedHoldState: S.Json = {
              ball: {
                x: 112,
                finishTick,
                finishPos: 100,
                frame: 3,
              },
            };
            let initialState: S.Json = preState;
            let steps: readonly [
              { readonly event: S.Json; readonly state: S.Json },
              ...Array<{ readonly event: S.Json; readonly state: S.Json }>,
            ];
            switch (mode) {
              case "cleanLatch":
                steps = [
                  { event: { type: "substep" }, state: latchedState },
                  { event: { type: "substep" }, state: latchedHoldState },
                ];
                break;
              case "cleanWithReset":
                steps = [
                  { event: { type: "substep" }, state: latchedState },
                  { event: { type: "substep" }, state: latchedHoldState },
                  { event: { type: "reset" }, state: preState },
                  {
                    event: { type: "substep" },
                    state: {
                      ball: {
                        x: 108,
                        finishTick: finishTick + driftDelta,
                        finishPos: 101,
                        frame: 4,
                      },
                    },
                  },
                ];
                break;
              case "cleanInitialLatch":
                initialState = latchedState;
                steps = [
                  { event: { type: "substep" }, state: latchedHoldState },
                ];
                break;
              case "projectionDrift":
                steps = [
                  { event: { type: "substep" }, state: latchedState },
                  {
                    event: { type: "substep" },
                    state: {
                      ball: {
                        x: 115,
                        finishTick: finishTick + driftDelta,
                        finishPos: 100,
                        frame: 3,
                      },
                    },
                  },
                ];
                break;
              case "unlatchWithoutReset":
                steps = [
                  { event: { type: "substep" }, state: latchedState },
                  { event: { type: "substep" }, state: preState },
                ];
                break;
              case "missingProjection":
                steps = [
                  { event: { type: "substep" }, state: latchedState },
                  {
                    event: { type: "substep" },
                    state: {
                      ball: { x: 115, finishTick },
                    },
                  },
                ];
                break;
              case "nonNumericPredicate":
                steps = [
                  {
                    event: { type: "substep" },
                    state: {
                      ball: {
                        x: "not-a-number",
                        finishTick,
                        finishPos: 100,
                      },
                    },
                  },
                ];
                break;
            }
            const spec: LatchedProperty = {
              kind: "latched-property",
              seamId: "post-line-latch",
              predicate,
              projection,
              resetEvent,
              initialState,
              steps,
            };
            const specRev: LatchedProperty = {
              ...spec,
              projection: projectionRev,
            };
            assert.isTrue(Result.isSuccess(decLatched(spec, STRICT)));
            const hit = checkLatchedProperty(spec);
            const hitRev = checkLatchedProperty(specRev);
            if (
              mode === "cleanLatch" ||
              mode === "cleanWithReset" ||
              mode === "cleanInitialLatch"
            ) {
              assert.isUndefined(hit);
              assert.isUndefined(hitRev);
              return;
            }
            if (mode === "missingProjection" && !multiPath) {
              assert.isUndefined(hit);
              return;
            }
            assert.isDefined(hit, mode);
            assert.isDefined(hitRev, mode);
            assert.strictEqual(hit.witnessDigest, hitRev.witnessDigest);
            assert.isTrue(S.is(C.WitnessEnvelope)(hit));
            if (mode === "projectionDrift")
              assert.strictEqual(hit.property, "latched-projection-drift");
            if (mode === "unlatchWithoutReset")
              assert.strictEqual(hit.property, "unlatched-without-reset");
            if (mode === "missingProjection")
              assert.strictEqual(hit.property, "missing-projection");
            if (mode === "nonNumericPredicate")
              assert.strictEqual(hit.property, "malformed-predicate");
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], [...cases]);
    })
);

it.live(
  "stateful-drift schemas reject unsafe paths, prototype pollution, excess keys, and over-nested expressions",
  () =>
    Effect.sync(() => {
      for (const bad of [
        "",
        "__proto__",
        "a.__proto__",
        "a.constructor.b",
        "a.prototype",
        "toString",
        ".a",
        "a.",
        "a..b",
      ]) {
        assert.isTrue(Result.isFailure(decPath(bad, STRICT)), bad);
      }
      assert.isTrue(Result.isSuccess(decPath("world.balls.ballA", STRICT)));

      let deepPred: StatePredicate = {
        op: "eq",
        path: "x",
        value: 1,
      };
      for (let i = 0; i < 9; i += 1) deepPred = { op: "not", clause: deepPred };
      assert.isTrue(Result.isFailure(decPred(deepPred, STRICT)));

      let deepMatcher: EventMatcher = { op: "eq", value: "reset" };
      for (let i = 0; i < 9; i += 1)
        deepMatcher = { op: "or", clauses: [deepMatcher] };
      assert.isTrue(Result.isFailure(decMatcher(deepMatcher, STRICT)));

      assert.isTrue(
        Result.isFailure(
          decPred({ op: "eq", path: "x", value: protoMap("__proto__") }, STRICT)
        )
      );
      assert.isTrue(
        Result.isFailure(
          decMatcher({ op: "eq", value: protoMap("constructor") }, STRICT)
        )
      );
      assert.isTrue(
        Result.isFailure(
          decKeyed(
            {
              kind: "keyed-isolation",
              seamId: "s",
              initialState: { a: 1 },
              steps: [],
            },
            STRICT
          )
        )
      );
      assert.isTrue(
        Result.isFailure(
          decKeyed(
            {
              kind: "keyed-isolation",
              seamId: "s",
              initialState: { a: 1 },
              steps: [{ targetKey: "a", event: {}, state: { a: 2 } }],
              extra: true,
            },
            STRICT
          )
        )
      );
      const protoInitHit = checkLatchedProperty({
        kind: "latched-property",
        seamId: "s",
        predicate: { op: "eq", path: "done", value: true },
        projection: { kind: "root" },
        initialState: protoMap("__proto__"),
        steps: [{ event: "tick", state: { done: true } }],
      });
      assert.isDefined(protoInitHit);
      assert.strictEqual(protoInitHit.property, "malformed-state");

      const noResetUnlatch = checkLatchedProperty({
        kind: "latched-property",
        seamId: "s",
        predicate: { op: "ne", path: "phase", value: "idle" },
        projection: { kind: "path", path: "score" },
        initialState: { phase: "locked", score: 7 },
        steps: [{ event: "reset", state: { phase: "idle", score: 7 } }],
      });
      assert.isDefined(noResetUnlatch);
      assert.strictEqual(noResetUnlatch.property, "unlatched-without-reset");

      const singleInit = checkKeyedIsolation({
        kind: "keyed-isolation",
        seamId: "s",
        initialState: { a: 1 },
        steps: [{ targetKey: "a", event: {}, state: { a: 2, b: 3 } }],
      });
      assert.isDefined(singleInit);
      assert.strictEqual(singleInit.property, "malformed-key-map");

      const singleStep = checkKeyedIsolation({
        kind: "keyed-isolation",
        seamId: "s",
        initialState: { a: 1, b: 2 },
        steps: [{ targetKey: "a", event: {}, state: { a: 2 } }],
      });
      assert.isDefined(singleStep);
      assert.strictEqual(singleStep.property, "malformed-key-map");

      const unknownTarget = checkKeyedIsolation({
        kind: "keyed-isolation",
        seamId: "s",
        initialState: { a: 1, b: 2 },
        steps: [{ targetKey: "c", event: {}, state: { a: 1, b: 2 } }],
      });
      assert.isDefined(unknownTarget);
      assert.strictEqual(unknownTarget.property, "unknown-target-key");

      const neverLatched = checkLatchedProperty({
        kind: "latched-property",
        seamId: "s",
        predicate: { op: "eq", path: "done", value: true },
        projection: { kind: "path", path: "tick" },
        initialState: { done: false, tick: 0 },
        steps: [
          { event: "a", state: { done: false, tick: 1 } },
          { event: "b", state: { done: false, tick: 2 } },
        ],
      });
      assert.isDefined(neverLatched);
      assert.strictEqual(neverLatched.property, "vacuous-latch-check");

      const finalStepLatch = checkLatchedProperty({
        kind: "latched-property",
        seamId: "s",
        predicate: { op: "eq", path: "done", value: true },
        projection: { kind: "path", path: "tick" },
        initialState: { done: false, tick: 0 },
        steps: [
          { event: "a", state: { done: false, tick: 1 } },
          { event: "latch", state: { done: true, tick: 2 } },
        ],
      });
      assert.isDefined(finalStepLatch);
      assert.strictEqual(finalStepLatch.property, "vacuous-latch-check");

      const keyedSignedZero = checkKeyedIsolation({
        kind: "keyed-isolation",
        seamId: "s",
        initialState: { a: 1, b: 0 },
        steps: [{ targetKey: "a", event: {}, state: { a: 2, b: -0 } }],
      });
      assert.isDefined(keyedSignedZero);
      assert.strictEqual(keyedSignedZero.property, "keyed-isolation-violation");

      const latchedSignedZero = checkLatchedProperty({
        kind: "latched-property",
        seamId: "s",
        predicate: { op: "eq", path: "done", value: true },
        projection: { kind: "path", path: "v" },
        initialState: { done: true, v: 0 },
        steps: [{ event: "sub", state: { done: true, v: -0 } }],
      });
      assert.isDefined(latchedSignedZero);
      assert.strictEqual(
        latchedSignedZero.property,
        "latched-projection-drift"
      );

      const latchedNegZeroPred = checkLatchedProperty({
        kind: "latched-property",
        seamId: "s",
        predicate: { op: "eq", path: "v", value: -0 },
        projection: { kind: "path", path: "tag" },
        initialState: { v: -0, tag: 1 },
        steps: [{ event: "sub", state: { v: 0, tag: 1 } }],
      });
      assert.isDefined(latchedNegZeroPred);
      assert.strictEqual(
        latchedNegZeroPred.property,
        "unlatched-without-reset"
      );

      const keyedMalformedSuffix = checkKeyedIsolation({
        kind: "keyed-isolation",
        seamId: "s",
        initialState: { a: 1, b: 2 },
        steps: [
          { event: 0, targetKey: "a", state: { a: 2, b: 3 } },
          { event: 1, state: { a: 2, b: 3 } },
        ],
      });
      assert.isDefined(keyedMalformedSuffix);
      assert.strictEqual(keyedMalformedSuffix.property, "ambiguous-target-key");

      const keyedUnknownSuffix = checkKeyedIsolation({
        kind: "keyed-isolation",
        seamId: "s",
        initialState: { a: 1, b: 2, c: 3 },
        steps: [
          { event: 0, targetKey: "a", state: { a: 2, c: 3 } },
          { event: 1, targetKey: "b", state: { a: 2, c: 3 } },
        ],
      });
      assert.isDefined(keyedUnknownSuffix);
      assert.strictEqual(keyedUnknownSuffix.property, "unknown-target-key");

      const latchedMalformedSuffix = checkLatchedProperty({
        kind: "latched-property",
        seamId: "s",
        predicate: { op: "eq", path: "done", value: true },
        projection: { kind: "path", path: "tick" },
        initialState: { done: true, tick: 1 },
        steps: [
          { event: "drift", state: { done: true, tick: 2 } },
          { event: "corrupt", state: null },
        ],
      });
      assert.isDefined(latchedMalformedSuffix);
      assert.strictEqual(latchedMalformedSuffix.property, "malformed-state");

      const latchedMissingProjSuffix = checkLatchedProperty({
        kind: "latched-property",
        seamId: "s",
        predicate: { op: "eq", path: "done", value: true },
        projection: { kind: "path", path: "tick" },
        initialState: { done: true, tick: 1 },
        steps: [
          { event: "drift", state: { done: true, tick: 2 } },
          { event: "drop", state: { done: true } },
        ],
      });
      assert.isDefined(latchedMissingProjSuffix);
      assert.strictEqual(
        latchedMissingProjSuffix.property,
        "missing-projection"
      );

      const latchedBadPredSuffix = checkLatchedProperty({
        kind: "latched-property",
        seamId: "s",
        predicate: { op: "gt", path: "x", value: 0 },
        projection: { kind: "path", path: "tick" },
        initialState: { x: 1, tick: 1 },
        steps: [
          { event: "unlatch", state: { x: 0, tick: 1 } },
          { event: "bad", state: { x: "oops", tick: 1 } },
        ],
      });
      assert.isDefined(latchedBadPredSuffix);
      assert.strictEqual(latchedBadPredSuffix.property, "malformed-predicate");
    })
);
