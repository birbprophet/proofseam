import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";

import { exhaustive } from "../../exhaustive.fake.ts";
import type * as C from "../reconciliation-convergence-seam.ts";
import {
  BAD,
  codesOf,
  COLD,
  DRIFT,
  type Failure,
  FLIP,
  forgedJson,
  LOST,
  passes,
  reconcileSharedOps,
  SHORT,
  shortGoal,
  SMALL,
} from "./shared.fake.ts";
import { reconcileWitnessOps } from "./witness.fake.ts";

const { isExternalGoal, run } = reconcileSharedOps;
const { witnessCase } = reconcileWitnessOps;

export const registerCacheAndAliasingTests = () => {
  it.effect(
    "breaks shared-reference aliasing and fails closed on cyclic or oversized caches",
    () => {
      const scenario = SHORT;
      const containers = ["array", "object", "nested"] as const;
      type Container = (typeof containers)[number];
      const makeAliased = (
        container: Container,
        leaf: { readonly flag: number }
      ): S.Json => {
        if (container === "array") return [leaf, leaf];
        if (container === "object") return { left: leaf, right: leaf };
        return { items: [{ node: leaf }, { node: leaf }] };
      };
      const isObj = (
        value: unknown
      ): value is Readonly<Record<string, S.Json>> =>
        typeof value === "object" && value !== null && !Arr.isArray(value);
      const extractPair = (
        container: Container,
        cache: S.Json
      ): readonly [unknown, unknown] => {
        if (container === "array" && Arr.isArray(cache))
          return [cache[0], cache[1]];
        if (container === "object" && isObj(cache))
          return [cache.left, cache.right];
        if (isObj(cache) && Arr.isArray(cache.items)) {
          const [first, second] = cache.items;
          if (isObj(first) && isObj(second)) return [first.node, second.node];
        }
        return [undefined, undefined];
      };
      const reconcile = Effect.fnUntraced(function* (
        input: C.ReconciliationTickInput
      ) {
        for (let i = 0; i < input.truth.length; i += 1) {
          const item = input.truth[i];
          if (item === undefined) continue;
          const goal = shortGoal(item.state);
          if (!isExternalGoal(input.external, item.key, goal))
            yield* input.write({ _tag: "set", key: item.key, state: goal });
        }
      });
      const makeBadCache = (
        bad: "cyclic-array" | "cyclic-object" | "oversized-dag" | "date"
      ): S.Json => {
        if (bad === "cyclic-array") {
          const cycle: Array<unknown> = [];
          cycle.push(cycle);
          return forgedJson(cycle);
        }
        if (bad === "cyclic-object") {
          interface CyclicObj {
            self?: unknown;
          }
          const cycle: CyclicObj = {};
          cycle.self = cycle;
          return forgedJson(cycle);
        }
        if (bad === "oversized-dag") {
          let node: S.Json = { leaf: 0 };
          for (let depth = 0; depth < 14; depth += 1) node = [node, node];
          return node;
        }
        return forgedJson(new Date(0));
      };
      return Effect.gen(function* () {
        passes(
          yield* exhaustive({
            axes: {
              source: ["empty", "save"] as const,
              container: containers,
              requiresAlias: [true, false],
            },
            prop: ({ source, container, requiresAlias }) => {
              const sharedEmpty = { flag: 0 };
              const empty =
                source === "empty"
                  ? makeAliased(container, sharedEmpty)
                  : makeAliased(container, { flag: 0 });
              const seam: C.ReconciliationSeam<Failure> = {
                empty,
                tick: Effect.fnUntraced(function* (input) {
                  const [first, second] = extractPair(container, input.cache);
                  const aliased = first !== undefined && first === second;
                  if (!requiresAlias && isObj(first))
                    assert.strictEqual(first.flag, 0, `${source} ${container}`);
                  if (isObj(first)) Reflect.set(first, "flag", 99);
                  const leakedMutation = isObj(second) && second.flag === 99;
                  const sawLeak = aliased || leakedMutation;
                  if (requiresAlias && !sawLeak) {
                    const nextLeaf = { flag: 0 };
                    yield* input.save(makeAliased(container, nextLeaf));
                    return;
                  }
                  if (!requiresAlias && isObj(first) && !sawLeak) {
                    const prev = extractPair(container, input.cache)[1];
                    assert.isTrue(isObj(prev) && prev.flag === 0);
                  }
                  yield* reconcile(input);
                  const nextLeaf = { flag: 0 };
                  yield* input.save(makeAliased(container, nextLeaf));
                  Reflect.set(nextLeaf, "flag", 77);
                }),
              };
              return Effect.map(run(seam, scenario), (v) => {
                assert.strictEqual(
                  v.accepted,
                  !requiresAlias,
                  `${source} ${container}`
                );
                if (requiresAlias) assert.include(codesOf(v), DRIFT);
              });
            },
          })
        );
        passes(
          yield* exhaustive({
            axes: {
              variant: [
                "aliased-clean-unaliased-fault",
                "unaliased-clean-aliased-fault",
                "aliased-key-order-diverge",
              ] as const,
            },
            prop: ({ variant }) => {
              const seen = new Map<string, number>();
              const seam: C.ReconciliationSeam<Failure> = {
                empty: [
                  { a: 0, b: 0 },
                  { a: 0, b: 0 },
                ],
                tick: Effect.fnUntraced(function* (input) {
                  assert.isTrue(
                    Arr.isArray(input.cache) &&
                      input.cache[0] !== input.cache[1],
                    variant
                  );
                  const sig = JSON.stringify([
                    input.truth,
                    input.external,
                    input.cache,
                    input.nowMs,
                  ]);
                  const call = (seen.get(sig) ?? 0) + 1;
                  seen.set(sig, call);
                  yield* reconcile(input);
                  const ab = { a: 0, b: 0 };
                  const ba = { b: 0, a: 0 };
                  const saved = ((): S.Json => {
                    if (variant === "aliased-clean-unaliased-fault")
                      return call <= 2
                        ? [ab, ab]
                        : [
                            { a: 0, b: 0 },
                            { a: 0, b: 0 },
                          ];
                    if (variant === "unaliased-clean-aliased-fault")
                      return call <= 2
                        ? [
                            { a: 0, b: 0 },
                            { a: 0, b: 0 },
                          ]
                        : [ab, ab];
                    return call <= 2 ? [ab, ab] : [ba, ba];
                  })();
                  yield* input.save(saved);
                }),
              };
              return Effect.map(run(seam, scenario), (v) => {
                if (variant === "aliased-key-order-diverge") {
                  assert.isFalse(v.accepted, variant);
                  assert.include(codesOf(v), "nondeterministic-adapter");
                } else {
                  assert.isTrue(v.accepted, variant);
                }
              });
            },
          })
        );
        passes(
          yield* exhaustive({
            axes: {
              place: ["empty", "save"] as const,
              bad: [
                "cyclic-array",
                "cyclic-object",
                "oversized-dag",
                "date",
              ] as const,
            },
            prop: ({ place, bad }) => {
              const payload = makeBadCache(bad);
              const seam: C.ReconciliationSeam<Failure> = {
                empty: place === "empty" ? payload : { ok: true },
                tick: Effect.fnUntraced(function* (input) {
                  yield* reconcile(input);
                  yield* input.save(place === "save" ? payload : { ok: true });
                }),
              };
              return Effect.map(
                run(seam, { ...scenario, maxStates: 8 }),
                (v) => {
                  assert.isFalse(v.accepted, `${place} ${bad}`);
                  assert.deepStrictEqual(
                    codesOf(v),
                    [place === "empty" ? "invalid-input" : BAD],
                    `${place} ${bad}`
                  );
                }
              );
            },
          })
        );
      });
    },
    90_000
  );

  witnessCase(13, ["neverRemoves", SMALL, [DRIFT, FLIP]]);

  witnessCase(6, ["malformedRetry", SMALL, [BAD]]);

  witnessCase(9, ["assumesDone", SMALL, [COLD, LOST]]);

  it.effect(
    "distinguishes worker-observable cache representations without canonical collisions",
    () => {
      const scenario = SHORT;
      const shapes = [
        "top-ab-to-ba",
        "top-ba-to-ab",
        "nested",
        "array",
        "neg-zero",
        "proto-key",
      ] as const;
      const isJsonObject = (
        value: unknown
      ): value is Readonly<Record<string, S.Json>> =>
        typeof value === "object" && value !== null && !Arr.isArray(value);
      const firstKey = (value: Readonly<Record<string, S.Json>>) =>
        Rec.toEntries(value)[0]?.[0];
      const makeSpec = (shape: (typeof shapes)[number]) => {
        switch (shape) {
          case "top-ab-to-ba":
            return {
              empty: { a: 0, b: 0 } as S.Json,
              saved: { b: 0, a: 0 } as S.Json,
              isTrigger: (cache: S.Json) =>
                isJsonObject(cache) && firstKey(cache) === "b",
            };
          case "top-ba-to-ab":
            return {
              empty: { b: 0, a: 0 } as S.Json,
              saved: { a: 0, b: 0 } as S.Json,
              isTrigger: (cache: S.Json) =>
                isJsonObject(cache) && firstKey(cache) === "a",
            };
          case "nested":
            return {
              empty: { box: { a: 0, b: 0 } } as S.Json,
              saved: { box: { b: 0, a: 0 } } as S.Json,
              isTrigger: (cache: S.Json) => {
                if (!isJsonObject(cache)) return false;
                const box = cache.box;
                return isJsonObject(box) && firstKey(box) === "b";
              },
            };
          case "array":
            return {
              empty: [{ a: 0, b: 0 }] as S.Json,
              saved: [{ b: 0, a: 0 }] as S.Json,
              isTrigger: (cache: S.Json) => {
                if (!Arr.isArray(cache)) return false;
                const head = cache[0];
                return isJsonObject(head) && firstKey(head) === "b";
              },
            };
          case "neg-zero":
            return {
              empty: { z: 0 } as S.Json,
              saved: { z: -0 } as S.Json,
              isTrigger: (cache: S.Json) =>
                isJsonObject(cache) && Object.is(cache.z, -0),
            };
          case "proto-key":
            return {
              empty: S.decodeSync(S.fromJsonString(S.Json))(
                '{"a":0,"__proto__":0}'
              ),
              saved: S.decodeSync(S.fromJsonString(S.Json))(
                '{"__proto__":0,"a":0}'
              ),
              isTrigger: (cache: S.Json) =>
                isJsonObject(cache) && firstKey(cache) === "__proto__",
            };
        }
      };
      return Effect.map(
        exhaustive({
          axes: { shape: shapes, sensitive: [true, false] },
          prop: ({ shape, sensitive }) => {
            const spec = makeSpec(shape);
            const seam: C.ReconciliationSeam<Failure> = {
              empty: spec.empty,
              tick: Effect.fnUntraced(function* (input) {
                if (sensitive && spec.isTrigger(input.cache)) {
                  yield* input.save(spec.saved);
                  return;
                }
                for (let i = 0; i < input.truth.length; i += 1) {
                  const item = input.truth[i];
                  if (item === undefined) continue;
                  const goal = shortGoal(item.state);
                  if (!isExternalGoal(input.external, item.key, goal))
                    yield* input.write({
                      _tag: "set",
                      key: item.key,
                      state: goal,
                    });
                }
                yield* input.save(spec.saved);
              }),
            };
            return Effect.map(run(seam, scenario), (v) => {
              assert.strictEqual(v.accepted, !sensitive, shape);
              if (sensitive) {
                assert.include(codesOf(v), COLD, shape);
                assert.include(codesOf(v), DRIFT, shape);
                const cold = Arr.findFirst(
                  v.violations,
                  (f) => f.code === COLD
                );
                assert.isTrue(cold._tag === "Some", shape);
                if (cold._tag === "Some") {
                  const state = new Map([
                    ["peer", cold.value.initialState ?? ""],
                    ["probe", cold.value.initialState ?? ""],
                  ]);
                  for (const step of cold.value.witness)
                    if (step._tag === "flip") state.set(step.key, step.state);
                  const desired = JSON.stringify(
                    Arr.flatMap(["peer", "probe"], (key) =>
                      state.get(key) === "missing" ? [[key, "open"]] : []
                    )
                  );
                  assert.strictEqual(cold.value.expected, desired, shape);
                  assert.notStrictEqual(cold.value.actual, desired, shape);
                }
              } else {
                assert.deepStrictEqual(v.violations, [], shape);
              }
            });
          },
        }),
        passes
      );
    },
    90_000
  );
};
