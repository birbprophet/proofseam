import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { checkTapeRuns } from "../tape-replay.fake.ts";
import {
  assertFailClosedInputs,
  assertMappingFault,
  assertValidVerdict,
  codesOf,
  totalitySeamOps,
} from "./totality-seam/faults.fake.ts";

const { permute } = totalitySeamOps;

describe("totality seam contract MBT", () => {
  it.effect(
    "accepts cardinality-preserving, attributed-partition, and explicit-rejection outcomes with deterministic digests",
    () =>
      checkTapeRuns({
        seed: 0x2841_0001,
        runs: 80,
        concurrency: 4,
        gen: (t) => {
          const inputCount = t.int(1, 40);
          const mode = t.int(0, 2);
          const items = Arr.makeBy(inputCount, (i) => i);
          const permIn = permute(t, items);
          let rejectedCount = 0;
          if (mode === 1) rejectedCount = t.int(1, inputCount);
          else if (mode === 2)
            rejectedCount = t.int(1, Math.max(1, inputCount - 1));
          const rejectedIndices = permIn.slice(0, rejectedCount);
          const keptIndices = permIn.slice(rejectedCount);
          const permOut =
            keptIndices.length === 0
              ? []
              : permute(
                  t,
                  Arr.makeBy(keptIndices.length, (i) => i)
                );
          const mappings: ReadonlyArray<C.TotalityItemMapping> = Arr.map(
            keptIndices,
            (inIdx, i) => ({
              inputIndex: inIdx,
              outputIndex: permOut[i] ?? i,
            })
          );
          const rejections: ReadonlyArray<C.TotalityRejection> = Arr.map(
            rejectedIndices,
            (inIdx) => ({
              inputIndex: inIdx,
              reason: `invalid record at ${String(inIdx)}`,
              code: "E_BAD_ITEM",
            })
          );
          return { inputCount, mode, mappings, rejections, items };
        },
        prop: ({ inputCount, mode, mappings, rejections, items }) =>
          Effect.sync(() => {
            if (mode === 0) {
              const input: C.TotalitySeamInput = {
                schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
                seamId: "loader/cardinality",
                inputCount,
                outcome: {
                  _tag: "mapped",
                  outputCount: inputCount,
                  itemMappings: mappings,
                },
              };
              const v1 = C.evaluateTotalitySeam(input);
              const v2 = C.evaluateTotalitySeamJson(JSON.stringify(input));
              const v3 = C.verifyTotalityAdapter({
                seamId: "loader/cardinality",
                items,
                run: (xs) => ({
                  _tag: "ok",
                  items: Arr.map(xs, (x) => x * 2),
                  mappings,
                }),
              });
              assertValidVerdict(v1);
              assert.isTrue(v1.accepted);
              assert.strictEqual(v1.mode, "cardinality-preserved");
              assert.strictEqual(v1.silentDropCount, 0);
              assert.deepStrictEqual(v2, v1);
              assert.deepStrictEqual(v3, v1);
              return;
            }
            if (mode === 1) {
              const input: C.TotalitySeamInput = {
                schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
                seamId: "loader/explicit-reject",
                inputCount,
                outcome: { _tag: "rejected", rejections },
              };
              const v1 = C.evaluateTotalitySeam(input);
              const v2 = C.evaluateTotalitySeamJson(JSON.stringify(input));
              const v3 = C.verifyTotalityAdapter({
                seamId: "loader/explicit-reject",
                items,
                run: () => ({ _tag: "rejected", rejections }),
              });
              assertValidVerdict(v1);
              assert.isTrue(v1.accepted);
              assert.strictEqual(v1.mode, "explicit-rejection");
              assert.strictEqual(v1.outputCount, 0);
              assert.strictEqual(v1.rejectedCount, rejections.length);
              assert.strictEqual(v1.silentDropCount, 0);
              assert.deepStrictEqual(v2, v1);
              assert.deepStrictEqual(v3, v1);
              return;
            }
            const outputCount = inputCount - rejections.length;
            const input: C.TotalitySeamInput = {
              schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
              seamId: "loader/partition",
              inputCount,
              outcome: {
                _tag: "mapped",
                outputCount,
                itemMappings: mappings,
                rejections,
              },
            };
            const v1 = C.evaluateTotalitySeam(input);
            const v2 = C.evaluateTotalitySeamJson(JSON.stringify(input));
            const v3 = C.verifyTotalityAdapter({
              seamId: "loader/partition",
              items,
              run: () => ({
                _tag: "partial",
                items:
                  outputCount === 0 ? [] : Arr.makeBy(outputCount, (i) => i),
                mappings,
                rejections,
              }),
            });
            assertValidVerdict(v1);
            assert.isTrue(v1.accepted);
            assert.strictEqual(v1.mode, "attributed-partition");
            assert.strictEqual(v1.silentDropCount, 0);
            assert.deepStrictEqual(v2, v1);
            assert.deepStrictEqual(v3, v1);
          }),
      })
  );

  it.effect(
    "catches filter_map silent drops and unattributed partial outputs across arbitrary batch sizes",
    () =>
      checkTapeRuns({
        seed: 0x2841_0002,
        runs: 60,
        concurrency: 4,
        gen: (t) => {
          const total = t.int(2, 600);
          const dropCount = t.int(1, total);
          const items = Arr.makeBy(total, (i) => (i < dropCount ? null : i));
          return { total, dropCount, items };
        },
        prop: ({ total, dropCount, items }) =>
          Effect.sync(() => {
            const silentVerdict = C.verifyTotalityAdapter({
              seamId: "ffi/filter-map-bug",
              items,
              run: (xs) => ({
                _tag: "ok",
                items: Arr.flatMap(xs, (x) => (x === null ? [] : [x])),
              }),
            });
            assertValidVerdict(silentVerdict);
            assert.isFalse(silentVerdict.accepted);
            assert.strictEqual(silentVerdict.silentDropCount, dropCount);
            assert.include(codesOf(silentVerdict), "silent-drop");

            if (dropCount < total) {
              const partialUnattributed = C.evaluateTotalitySeam({
                schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
                seamId: "ffi/partial-unattributed",
                inputCount: total,
                outcome: {
                  _tag: "mapped",
                  outputCount: total - dropCount,
                  rejections: Arr.makeBy(dropCount, (i) => ({
                    inputIndex: i,
                    reason: "null item",
                  })),
                },
              });
              assertValidVerdict(partialUnattributed);
              assert.isFalse(partialUnattributed.accepted);
              assert.include(
                codesOf(partialUnattributed),
                "unattributed-partial-output"
              );
            }
          }),
      })
  );

  it.effect(
    "rejects forged, duplicate, overlapping, out-of-range, and overflowing item mappings and rejections",
    () =>
      checkTapeRuns({
        seed: 0x2841_0003,
        runs: 80,
        concurrency: 4,
        gen: (t) => ({
          inputCount: t.int(3, 25),
          fault: t.int(0, 8),
        }),
        prop: (sample) => Effect.sync(() => assertMappingFault(sample)),
      })
  );

  it.effect(
    "fails closed on NaN, negative, -0, fractional, empty, prototype-polluted, duplicate-JSON, and throwing inputs",
    () =>
      checkTapeRuns({
        seed: 0x2841_0004,
        runs: 40,
        concurrency: 4,
        gen: (t) => ({
          badCountIdx: t.int(0, 6),
          allowEmpty: t.int(0, 1) === 1,
        }),
        prop: (sample) => Effect.sync(() => assertFailClosedInputs(sample)),
      })
  );

  it.effect(
    "freezes inputs and preserves pre-call cardinality and item identities against mutating adapters",
    () =>
      checkTapeRuns({
        seed: 0x2841_0005,
        runs: 50,
        concurrency: 4,
        gen: (t) => ({
          total: t.int(2, 40),
          dropIdx: t.int(0, 1),
          seedVal: t.int(1, 50_000),
        }),
        prop: ({ total, dropIdx, seedVal }) =>
          Effect.sync(() => {
            const paramSource = Arr.makeBy(total, (i) => i + 100);
            const paramMutating = C.verifyTotalityAdapter({
              seamId: "ffi/param-mutating-adapter",
              target: "wasm",
              seed: seedVal,
              caseId: `case/mut-param/${String(seedVal)}`,
              items: paramSource,
              run: (xs) => {
                Array.prototype.pop.call(xs);
                return { _tag: "ok", items: xs };
              },
            });
            assertValidVerdict(paramMutating);
            assert.isFalse(paramMutating.accepted);
            assert.strictEqual(paramMutating.inputCount, total);
            assert.include(codesOf(paramMutating), "runtime-error");
            assert.strictEqual(paramSource.length, total);

            const closurePopSource = Arr.makeBy(total, (i) => i + 10);
            const closurePopVerdict = C.verifyTotalityAdapter({
              seamId: "ffi/closure-pop-adapter",
              target: "wasm",
              seed: seedVal,
              caseId: `case/mut-closure/${String(seedVal)}`,
              items: closurePopSource,
              run: () => {
                closurePopSource.pop();
                return { _tag: "ok", items: [...closurePopSource] };
              },
            });
            assertValidVerdict(closurePopVerdict);
            assert.isFalse(closurePopVerdict.accepted);
            assert.strictEqual(closurePopVerdict.inputCount, total);
            assert.strictEqual(closurePopVerdict.outputCount, total - 1);
            assert.strictEqual(closurePopVerdict.silentDropCount, 1);
            assert.include(codesOf(closurePopVerdict), "silent-drop");
            assert.include(codesOf(closurePopVerdict), "input-mutated");

            const closureMutateObjSource = Arr.makeBy(total, (i) => ({
              id: i,
              v: i * 2,
            }));
            const closureMutateObjVerdict = C.verifyTotalityAdapter({
              seamId: "ffi/closure-obj-mutate",
              target: "native-rust",
              seed: seedVal,
              caseId: `case/mut-obj/${String(seedVal)}`,
              items: closureMutateObjSource,
              run: (xs) => {
                const targetObj = closureMutateObjSource[dropIdx];
                if (targetObj !== undefined) {
                  targetObj.v = -999;
                }
                return { _tag: "ok", items: Arr.map(xs, (x) => x.id) };
              },
            });
            assertValidVerdict(closureMutateObjVerdict);
            assert.isFalse(closureMutateObjVerdict.accepted);
            assert.strictEqual(closureMutateObjVerdict.inputCount, total);
            assert.include(codesOf(closureMutateObjVerdict), "input-mutated");
          }),
      })
  );
});
