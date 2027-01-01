import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { assertValidVerdict, codesOf, VALID_INPUT } from "./fixtures.fake.ts";

export const registerPermutationInvariance = (): void => {
  it.effect(
    "produces permutation-invariant diagnostics and verdict digests for schema-invalid manifests and exports public barrel API",
    () =>
      Effect.gen(function* () {
        assert.strictEqual(
          C.CACHE_SCOPE_KEY_SCHEMA_VERSION,
          "cache-scope-key-seam/1"
        );
        assert.isFunction(C.decodeCacheScopeKeyInput);
        assert.isFunction(C.decodeCacheScopeKeyInputJson);
        assert.isFunction(C.evaluateCacheScopeKeySeam);
        assert.isFunction(C.evaluateCacheScopeKeySeamJson);
        assert.isFunction(C.evaluateCacheScopeKeySeamWithSources);
        assert.isFunction(C.computeCacheScopeKeyInputDigest);
        assert.isFunction(C.computeCacheScopeKeySourcesDigest);
        assert.isFunction(C.cacheScopeKeySourcePaths);
        assert.isFunction(C.refuseCacheScopeKey);

        const entryA = {
          id: "entry-a",
          kind: "cache-key",
          scopeId: "quote-cache-scope",
          encoding: "canonical-json",
          components: [
            { name: "network", dimension: "network", binding: "dynamic" },
          ],
        };
        const entryBadEnc = {
          ...entryA,
          id: "entry-b",
          encoding: "oops",
        };
        const entryBadKind = {
          ...entryA,
          id: "entry-c",
          kind: "not-a-kind",
        };
        const entryBadComp = {
          ...entryA,
          id: "entry-d",
          components: [
            { name: "network", dimension: "network", binding: "dynamic" },
            { name: "program", dimension: "program", binding: "oops" },
          ],
        };

        const makeComps = (n: number) =>
          Arr.makeBy(n, (idx) => ({
            name: `c${String(idx)}`,
            binding: "dynamic" as const,
          }));
        const makeTrans = (n: number) =>
          Arr.makeBy(n, (idx) => ({
            state: `s${String(idx)}`,
            severity: "surplus" as const,
          }));

        const overCompsA = {
          ...entryA,
          id: "over-a",
          components: makeComps(C.MAX_CACHE_SCOPE_COMPONENTS + 1),
        };
        const overCompsB = {
          ...entryA,
          id: "over-b",
          components: makeComps(C.MAX_CACHE_SCOPE_COMPONENTS + 1),
        };
        const overTransA = {
          ...entryA,
          id: "trans-a",
          stateTransitions: makeTrans(C.MAX_CACHE_SCOPE_TRANSITIONS + 1),
        };

        const badEncAB = C.evaluateCacheScopeKeySeam({
          ...VALID_INPUT,
          entries: [entryA, entryBadEnc],
        });
        const badEncBA = C.evaluateCacheScopeKeySeam({
          ...VALID_INPUT,
          entries: [entryBadEnc, entryA],
        });
        assertValidVerdict(badEncAB);
        assertValidVerdict(badEncBA);
        assert.isFalse(badEncAB.accepted);
        assert.include(
          badEncAB.violations[0]?.message ?? "",
          "entries[*].encoding"
        );
        assert.notInclude(badEncAB.violations[0]?.message ?? "", "entries[0]");
        assert.notInclude(badEncAB.violations[0]?.message ?? "", "entries[1]");
        assert.deepStrictEqual(badEncAB.violations, badEncBA.violations);
        assert.strictEqual(badEncAB.verdictDigest, badEncBA.verdictDigest);

        const overAB = C.evaluateCacheScopeKeySeam({
          ...VALID_INPUT,
          entries: [overCompsA, overCompsB],
        });
        const overBA = C.evaluateCacheScopeKeySeam({
          ...VALID_INPUT,
          entries: [overCompsB, overCompsA],
        });
        assertValidVerdict(overAB);
        assertValidVerdict(overBA);
        assert.isFalse(overAB.accepted);
        assert.include(
          overAB.violations[0]?.message ?? "",
          "entry over-a exceeds"
        );
        assert.include(
          overAB.violations[0]?.message ?? "",
          "entry over-b exceeds"
        );
        assert.deepStrictEqual(overAB.violations, overBA.violations);
        assert.strictEqual(overAB.verdictDigest, overBA.verdictDigest);

        const scenarios = [
          "bad-encoding",
          "two-65-components",
          "mixed-encoding-and-kind",
          "nested-bad-component",
          "mixed-components-and-transitions",
        ] as const;

        const scenarioPairs = {
          "bad-encoding": [entryA, entryBadEnc],
          "two-65-components": [overCompsA, overCompsB],
          "mixed-encoding-and-kind": [entryBadEnc, entryBadKind],
          "nested-bad-component": [entryA, entryBadComp],
          "mixed-components-and-transitions": [overCompsA, overTransA],
        } as const;

        const invVerdict = yield* exhaustive({
          axes: { scenario: scenarios },
          prop: ({ scenario }) =>
            Effect.sync(() => {
              const pair = scenarioPairs[scenario];
              const forward = C.evaluateCacheScopeKeySeam({
                ...VALID_INPUT,
                entries: [pair[0], pair[1]],
              });
              const reverse = C.evaluateCacheScopeKeySeam({
                ...VALID_INPUT,
                entries: [pair[1], pair[0]],
              });
              assertValidVerdict(forward);
              assertValidVerdict(reverse);
              assert.isFalse(forward.accepted, scenario);
              assert.include(codesOf(forward), "invalid-input", scenario);
              assert.deepStrictEqual(
                forward.violations,
                reverse.violations,
                scenario
              );
              assert.strictEqual(
                forward.verdictDigest,
                reverse.verdictDigest,
                scenario
              );
            }),
        });
        assert.strictEqual(
          invVerdict._tag,
          "Passed",
          JSON.stringify(invVerdict)
        );

        const tapeVerdict = yield* checkTape({
          seed: 0xca5e_0571,
          runs: 40,
          gen: (t) => ({
            rev: t.int(0, 1) === 1,
            pick: t.int(0, 2),
          }),
          prop: ({ rev, pick }) =>
            Effect.sync(() => {
              const itemSets = [
                [entryA, entryBadEnc, entryBadKind],
                [overCompsA, overCompsB, overTransA],
                [entryA, entryBadComp, entryBadEnc],
              ] as const;
              const items = itemSets[pick] ?? itemSets[0];
              const ordered = rev ? Arr.reverse(items) : items;
              const baseline = C.evaluateCacheScopeKeySeam({
                ...VALID_INPUT,
                entries: items,
              });
              const actual = C.evaluateCacheScopeKeySeam({
                ...VALID_INPUT,
                entries: ordered,
              });
              assertValidVerdict(actual);
              assert.isFalse(actual.accepted);
              assert.deepStrictEqual(actual.violations, baseline.violations);
              assert.strictEqual(actual.verdictDigest, baseline.verdictDigest);
            }),
        });
        assert.strictEqual(
          tapeVerdict._tag,
          "Passed",
          JSON.stringify(tapeVerdict)
        );

        const dupBad = C.evaluateCacheScopeKeySeam({
          ...VALID_INPUT,
          entries: [
            { ...entryBadEnc, id: "b1" },
            { ...entryBadEnc, id: "b2" },
          ],
        });
        assertValidVerdict(dupBad);
        assert.deepStrictEqual(dupBad.violations, badEncAB.violations);
        assert.strictEqual(dupBad.verdictDigest, badEncAB.verdictDigest);

        const entryCtor = { ...entryA, id: "ctor-entry", constructor: 0 };
        const entryProto = { ...entryA, id: "proto-entry", prototype: 0 };
        const ctorThenProto = C.evaluateCacheScopeKeySeam({
          ...VALID_INPUT,
          entries: [entryCtor, entryProto],
        });
        const protoThenCtor = C.evaluateCacheScopeKeySeam({
          ...VALID_INPUT,
          entries: [entryProto, entryCtor],
        });
        assertValidVerdict(ctorThenProto);
        assertValidVerdict(protoThenCtor);
        assert.isFalse(ctorThenProto.accepted);
        assert.include(codesOf(ctorThenProto), "invalid-input");
        assert.include(
          ctorThenProto.violations[0]?.message ?? "",
          "constructor, prototype"
        );
        assert.deepStrictEqual(
          ctorThenProto.violations,
          protoThenCtor.violations
        );
        assert.strictEqual(
          ctorThenProto.verdictDigest,
          protoThenCtor.verdictDigest
        );

        const nestedAB = {
          ...entryA,
          constructor: { prototype: 0 },
        };
        const nestedBA = {
          ...entryA,
          prototype: { constructor: 0 },
        };
        const nestedResAB = C.evaluateCacheScopeKeySeam({
          ...VALID_INPUT,
          entries: [nestedAB],
        });
        const nestedResBA = C.evaluateCacheScopeKeySeam({
          ...VALID_INPUT,
          entries: [nestedBA],
        });
        assertValidVerdict(nestedResAB);
        assertValidVerdict(nestedResBA);
        assert.deepStrictEqual(nestedResAB.violations, nestedResBA.violations);
        assert.strictEqual(
          nestedResAB.verdictDigest,
          nestedResBA.verdictDigest
        );

        const withAllThree = (order: ReadonlyArray<string>) => {
          const entries = Arr.map(order, (k, idx) => {
            const obj = {
              ...entryA,
              id: `e-${String(idx)}`,
            };
            Object.defineProperty(obj, k, { value: 0, enumerable: false });
            return obj;
          });
          return C.evaluateCacheScopeKeySeam({ ...VALID_INPUT, entries });
        };
        const permOrders = [
          ["__proto__", "constructor", "prototype"],
          ["__proto__", "prototype", "constructor"],
          ["constructor", "__proto__", "prototype"],
          ["constructor", "prototype", "__proto__"],
          ["prototype", "__proto__", "constructor"],
          ["prototype", "constructor", "__proto__"],
        ] as const;
        const baseAllThree = withAllThree(permOrders[0]);
        assertValidVerdict(baseAllThree);
        assert.isFalse(baseAllThree.accepted);
        assert.include(
          baseAllThree.violations[0]?.message ?? "",
          "__proto__, constructor, prototype"
        );
        for (const order of permOrders) {
          const actual = withAllThree(order);
          assertValidVerdict(actual);
          assert.deepStrictEqual(actual.violations, baseAllThree.violations);
          assert.strictEqual(actual.verdictDigest, baseAllThree.verdictDigest);
        }

        const singleCtor = C.evaluateCacheScopeKeySeam({
          ...VALID_INPUT,
          entries: [entryCtor],
        });
        assertValidVerdict(singleCtor);
        assert.isFalse(singleCtor.accepted);
        assert.include(
          singleCtor.violations[0]?.message ?? "",
          "Forbidden prototype-pollution key: constructor"
        );
      })
  );
};
