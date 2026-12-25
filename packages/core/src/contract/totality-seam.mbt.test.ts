import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { checkTapeRuns, type Tape } from "../tape-replay.fake.ts";

const codesOf = (v: C.TotalitySeamVerdict) =>
  Arr.dedupe(Arr.map(v.violations, (f) => f.code));

const assertValidVerdict = (v: C.TotalitySeamVerdict) => {
  assert.isTrue(Result.isSuccess(S.decodeResult(C.TotalitySeamVerdict)(v)));
  assert.strictEqual(v.accepted, v.violations.length === 0);
  assert.strictEqual(v.accepted, v.mode !== "rejected-invalid");
  assert.match(v.verdictDigest, /^sha256:[0-9a-f]{64}$/u);
};

const permute = <T>(t: Tape, xs: ReadonlyArray<T>): ReadonlyArray<T> => {
  const out = [...xs];
  for (let i = out.length - 1; i > 0; i -= 1) {
    const j = t.int(0, i);
    const a = out[i];
    const b = out[j];
    if (a !== undefined && b !== undefined) {
      out[i] = b;
      out[j] = a;
    }
  }
  return out;
};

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
        prop: ({ inputCount, fault }) =>
          Effect.sync(() => {
            if (fault === 0) {
              const v = C.evaluateTotalitySeam({
                schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
                seamId: "mut/overflow",
                inputCount,
                outcome: { _tag: "mapped", outputCount: inputCount + 1 },
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "cardinality-overflow");
              return;
            }
            if (fault === 1) {
              const v = C.evaluateTotalitySeam({
                schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
                seamId: "mut/dup-input-map",
                inputCount,
                outcome: {
                  _tag: "mapped",
                  outputCount: inputCount,
                  itemMappings: Arr.makeBy(inputCount, (i) => ({
                    inputIndex: i === 1 ? 0 : i,
                    outputIndex: i,
                  })),
                },
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "duplicate-input-index");
              assert.include(codesOf(v), "uncovered-input-index");
              return;
            }
            if (fault === 2) {
              const v = C.evaluateTotalitySeam({
                schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
                seamId: "mut/dup-output-map",
                inputCount,
                outcome: {
                  _tag: "mapped",
                  outputCount: inputCount,
                  itemMappings: Arr.makeBy(inputCount, (i) => ({
                    inputIndex: i,
                    outputIndex: i === 1 ? 0 : i,
                  })),
                },
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "duplicate-output-index");
              assert.include(codesOf(v), "unattributed-partial-output");
              return;
            }
            if (fault === 3) {
              const v = C.evaluateTotalitySeam({
                schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
                seamId: "mut/overlap",
                inputCount,
                outcome: {
                  _tag: "mapped",
                  outputCount: inputCount - 1,
                  itemMappings: Arr.makeBy(inputCount - 1, (i) => ({
                    inputIndex: i,
                    outputIndex: i,
                  })),
                  rejections: [{ inputIndex: 0, reason: "collides" }],
                },
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "duplicate-input-index");
              return;
            }
            if (fault === 4) {
              const v = C.evaluateTotalitySeam({
                schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
                seamId: "mut/out-of-range-map",
                inputCount,
                outcome: {
                  _tag: "mapped",
                  outputCount: inputCount,
                  itemMappings: Arr.makeBy(inputCount, (i) => ({
                    inputIndex: i === 0 ? inputCount : i,
                    outputIndex: i,
                  })),
                },
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "invalid-index");
              return;
            }
            if (fault === 5) {
              const v = C.evaluateTotalitySeam({
                schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
                seamId: "mut/dup-reject",
                inputCount,
                outcome: {
                  _tag: "rejected",
                  rejections: [
                    { inputIndex: 0, reason: "bad" },
                    { inputIndex: 0, reason: "bad again" },
                  ],
                },
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "duplicate-input-index");
              return;
            }
            if (fault === 6) {
              const v = C.evaluateTotalitySeam({
                schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
                seamId: "mut/empty-rejections",
                inputCount,
                outcome: { _tag: "rejected", rejections: [] },
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "missing-rejection-attribution");
              return;
            }
            if (fault === 7) {
              const v = C.evaluateTotalitySeam({
                schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
                seamId: "mut/blank-reason",
                inputCount,
                outcome: {
                  _tag: "rejected",
                  rejections: [{ inputIndex: 0, reason: "   " }],
                },
              });
              assertValidVerdict(v);
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "missing-rejection-attribution");

              const partialBlank = C.evaluateTotalitySeam({
                schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
                seamId: "mut/blank-reason-mapped",
                inputCount,
                outcome: {
                  _tag: "mapped",
                  outputCount: inputCount - 1,
                  itemMappings: Arr.makeBy(inputCount - 1, (i) => ({
                    inputIndex: i + 1,
                    outputIndex: i,
                  })),
                  rejections: [{ inputIndex: 0, reason: "   " }],
                },
              });
              assertValidVerdict(partialBlank);
              assert.isFalse(partialBlank.accepted);
              assert.strictEqual(partialBlank.silentDropCount, 1);
              assert.include(codesOf(partialBlank), "silent-drop");
              assert.include(
                codesOf(partialBlank),
                "missing-rejection-attribution"
              );
              return;
            }
            const v = C.evaluateTotalitySeam({
              schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
              seamId: "mut/out-of-range-reject",
              inputCount,
              outcome: {
                _tag: "rejected",
                rejections: [{ inputIndex: inputCount, reason: "oob" }],
              },
            });
            assertValidVerdict(v);
            assert.isFalse(v.accepted);
            assert.include(codesOf(v), "invalid-index");
          }),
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
        prop: ({ badCountIdx, allowEmpty }) =>
          Effect.sync(() => {
            const badCounts = [
              Number.NaN,
              -1,
              -0,
              1.5,
              Number.POSITIVE_INFINITY,
              Number.NEGATIVE_INFINITY,
              Number.MAX_SAFE_INTEGER + 1,
            ];
            const badCount = badCounts[badCountIdx] ?? Number.NaN;
            const badIn = C.evaluateTotalitySeam({
              schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
              seamId: "edge/bad-in",
              inputCount: badCount,
              outcome: { _tag: "mapped", outputCount: 0 },
            });
            assertValidVerdict(badIn);
            assert.isFalse(badIn.accepted);
            assert.include(codesOf(badIn), "invalid-input");

            const badOut = C.evaluateTotalitySeam({
              schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
              seamId: "edge/bad-out",
              inputCount: 3,
              outcome: { _tag: "mapped", outputCount: badCount },
            });
            assertValidVerdict(badOut);
            assert.isFalse(badOut.accepted);
            assert.include(codesOf(badOut), "invalid-input");

            const emptyV = C.evaluateTotalitySeam({
              schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
              seamId: "edge/empty",
              inputCount: 0,
              allowEmptyInput: allowEmpty,
              outcome: { _tag: "mapped", outputCount: 0 },
            });
            assertValidVerdict(emptyV);
            assert.strictEqual(emptyV.accepted, allowEmpty);
            if (!allowEmpty) assert.include(codesOf(emptyV), "empty-input");

            const dupJson =
              '{"schemaVersion":"totality-seam/1","seamId":"dup","inputCount":2,"inputCount":2,"outcome":{"_tag":"mapped","outputCount":2}}';
            const dupV = C.evaluateTotalitySeamJson(dupJson);
            assertValidVerdict(dupV);
            assert.isFalse(dupV.accepted);
            assert.include(codesOf(dupV), "invalid-input");

            const protoObj = {
              schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
              seamId: "edge/proto",
              inputCount: 1,
              outcome: { _tag: "mapped", outputCount: 1 },
            };
            Object.defineProperty(protoObj, "__proto__", {
              value: { polluted: true },
              enumerable: true,
              configurable: true,
              writable: true,
            });
            const protoV = C.evaluateTotalitySeam(protoObj);
            assertValidVerdict(protoV);
            assert.isFalse(protoV.accepted);
            assert.include(codesOf(protoV), "invalid-input");

            const thrownV = C.verifyTotalityAdapter({
              seamId: "edge/throw",
              items: [1, 2],
              run: () => {
                throw new Error("codec panic");
              },
            });
            assertValidVerdict(thrownV);
            assert.isFalse(thrownV.accepted);
            assert.include(codesOf(thrownV), "runtime-error");

            const emptyAdapter = C.verifyTotalityAdapter({
              seamId: "edge/empty-adapter",
              target: "native-rust",
              tick: 7,
              seed: 9001,
              caseId: "case/empty-adapter",
              items: [],
              run: () => ({ _tag: "ok", items: [] }),
            });
            assertValidVerdict(emptyAdapter);
            assert.isFalse(emptyAdapter.accepted);
            assert.include(codesOf(emptyAdapter), "empty-input");
            const finding = emptyAdapter.violations[0];
            assert.isDefined(finding);
            assert.strictEqual(finding.target, "native-rust");
            assert.strictEqual(finding.tick, 7);
            assert.strictEqual(finding.seed, 9001);
            assert.strictEqual(finding.caseId, "case/empty-adapter");
            assert.isNotEmpty(finding.entity);
            assert.isNotEmpty(finding.field);
            assert.isNotEmpty(finding.expected);
            assert.isNotEmpty(finding.actual);

            const badSeed = C.evaluateTotalitySeam({
              schemaVersion: C.TOTALITY_SEAM_SCHEMA_VERSION,
              seamId: "edge/bad-seed",
              seed: -0,
              inputCount: 2,
              outcome: { _tag: "mapped", outputCount: 2 },
            });
            assertValidVerdict(badSeed);
            assert.isFalse(badSeed.accepted);
            assert.include(codesOf(badSeed), "invalid-input");
          }),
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
