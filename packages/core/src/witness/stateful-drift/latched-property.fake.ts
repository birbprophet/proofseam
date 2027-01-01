import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import {
  checkLatchedProperty,
  type EventMatcher,
  type LatchedProperty,
  type StatePredicate,
} from "@proofseam/core/witness/stateful-drift";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { decLatched, STRICT } from "./fixtures.fake.ts";

export const registerLatchedPropertyTests = () => {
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
};
