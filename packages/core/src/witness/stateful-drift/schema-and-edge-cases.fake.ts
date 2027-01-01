import { assert, it } from "@effect/vitest";
import {
  checkKeyedIsolation,
  checkLatchedProperty,
  type EventMatcher,
  type StatePredicate,
} from "@proofseam/core/witness/stateful-drift";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import {
  decKeyed,
  decMatcher,
  decPath,
  decPred,
  protoMap,
  STRICT,
} from "./fixtures.fake.ts";

export const registerSchemaAndEdgeCaseTests = () => {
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
        for (let i = 0; i < 9; i += 1)
          deepPred = { op: "not", clause: deepPred };
        assert.isTrue(Result.isFailure(decPred(deepPred, STRICT)));

        let deepMatcher: EventMatcher = { op: "eq", value: "reset" };
        for (let i = 0; i < 9; i += 1)
          deepMatcher = { op: "or", clauses: [deepMatcher] };
        assert.isTrue(Result.isFailure(decMatcher(deepMatcher, STRICT)));

        assert.isTrue(
          Result.isFailure(
            decPred(
              { op: "eq", path: "x", value: protoMap("__proto__") },
              STRICT
            )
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
        assert.strictEqual(
          keyedSignedZero.property,
          "keyed-isolation-violation"
        );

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
        assert.strictEqual(
          keyedMalformedSuffix.property,
          "ambiguous-target-key"
        );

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
        assert.strictEqual(
          latchedBadPredSuffix.property,
          "malformed-predicate"
        );
      })
  );
};
