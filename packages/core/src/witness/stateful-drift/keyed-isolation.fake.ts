import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import {
  checkKeyedIsolation,
  type KeyedIsolation,
} from "@proofseam/core/witness/stateful-drift";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import {
  type BallEntry,
  decKeyed,
  protoMap,
  statefulDriftOps,
  STRICT,
} from "./fixtures.fake.ts";

const { buildNested } = statefulDriftOps;

export const registerKeyedIsolationTests = () => {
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
          prop: ({
            mode,
            nested,
            useTargetKeyPath,
            stepCount,
            failAt,
            delta,
          }) =>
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
              assert(hit.kind === "trace");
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
                if (mode === "modifySibling")
                  assert.strictEqual(keys.length, 2);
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
                    steps: [
                      { targetKey: "a", event: {}, state: { a: 1, b: 2 } },
                    ],
                  };
                  break;
                case "initEmpty":
                  expectedProp = "malformed-key-map";
                  spec = {
                    kind: "keyed-isolation",
                    seamId: "s",
                    initialState: {},
                    steps: [
                      { targetKey: "a", event: {}, state: { a: 1, b: 2 } },
                    ],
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
};
