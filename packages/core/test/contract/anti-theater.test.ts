import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

type R = C.AntiTheaterReceipt;
type Check = C.AntiTheaterVerdict["refusals"][number]["check"];
const all = (p: Partial<R>) => (r: R) => ({ ...r, ...p });
const part =
  <K extends "surface" | "ratio" | "ledger">(k: K, p: Partial<R[K]>) =>
  (r: R): R => ({ ...r, [k]: { ...r[k], ...p } });

const FAULTS: ReadonlyArray<readonly [Check, (r: R) => R]> = [
  ["non-vacuity", all({ witness: null })],
  ["non-vacuity", all({ witness: 99 })],
  ["universal-statement", all({ kind: "groundRfl" })],
  ["callgraph-binding", part("surface", { calls: [[7, 1]] })],
  ["callgraph-binding", part("surface", { productionEntries: [] })],
  ["callgraph-binding", part("surface", { calls: [] })],
  ["callgraph-binding", part("surface", { flows: [[2, 4]] })],
  ["callgraph-binding", part("surface", { flows: [] })],
  ["callgraph-binding", part("surface", { liveSinks: [] })],
  [
    "mutant-floor",
    (r) => part("ratio", { mutantsKilled: r.ratio.mutantsKilled - 1 })(r),
  ],
  ["mutant-floor", part("ratio", { mutantsKilled: 201 })],
  ["mutant-floor", part("ratio", { mutantsKilled: 0, minPct: 0 })],
  [
    "mutant-floor",
    part("ratio", { mutantsKilled: 0, mutantsTotal: 0, minPct: 0 }),
  ],
  ["conclusive-status", all({ claimed: "assumed" })],
  ["conclusive-status", all({ observed: "inconclusive" })],
  ["assumptions-closed", part("ledger", { differentialWitnesses: [] })],
  ["assumptions-closed", part("ledger", { humanSignOffs: [] })],
  ["kernel-replay", all({ source: "static" })],
  ["kernel-replay", all({ replayDigest: null })],
  ["kernel-replay", all({ replayDigest: "" })],
  ["digest-integrity", all({ headHash: "drift" })],
];

describe("AntiTheaterReceipt MBT oracle", () => {
  it.effect(
    "enforces every anti-theater refusal gate under fault injection",
    () =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x51a7_c0de,
          runs: 60,
          gen: (t) => {
            const id = t.int(1, 50);
            const total = t.int(10, 200);
            const minPct = t.int(50, 95);
            const killed = Math.ceil((total * minPct) / 100);
            const hash = `h-${String(t.int(1, 999))}`;
            const surface = {
              productionEntries: [0],
              calls: [[0, 1]] as ReadonlyArray<readonly [number, number]>,
              verifiedFunction: 1,
              verifiedOutputField: 2,
              flows: [[2, 3]] as ReadonlyArray<readonly [number, number]>,
              liveSinks: [3],
            };
            const base: C.AntiTheaterReceipt = {
              premise: [id, id + 1],
              witness: id,
              kind: "universal",
              surface,
              ratio: { mutantsKilled: killed, mutantsTotal: total, minPct },
              observed: "proven",
              claimed: "proven",
              ledger: {
                entries: [
                  { id, active: true },
                  { id: id + 1, active: true },
                  { id: id + 2, active: false },
                ],
                differentialWitnesses: [id],
                humanSignOffs: [id + 1],
              },
              source: "kernel",
              replayDigest: `replay-${String(id)}`,
              baseHash: hash,
              headHash: hash,
            };
            const faults = Arr.filter(FAULTS, () => t.int(0, 5) === 0);
            return { base, faults };
          },
          prop: ({ base, faults }) =>
            Effect.sync(() => {
              const cases = [[], ...Arr.map(FAULTS, (f) => [f]), faults];
              for (const chosen of cases) {
                const v = C.acceptAntiTheaterReceipt(
                  Arr.reduce(chosen, base, (r, [, fault]) => fault(r))
                );
                assert.deepStrictEqual(
                  Arr.map(v.refusals, (r) => r.check),
                  Arr.dedupe(Arr.map(chosen, ([check]) => check))
                );
                assert.strictEqual(v.accepted, chosen.length === 0);
              }
              assert.isTrue(
                S.is(C.AntiTheaterReceipt)(base) &&
                  Result.isFailure(
                    C.decodeAntiTheaterReceipt({ ...base, extra: true })
                  ) &&
                  !S.is(C.AntiTheaterReceipt)({
                    ...base,
                    premise: ["\uD800"],
                  }) &&
                  !S.is(C.AntiTheaterVerdict)({
                    accepted: true,
                    refusals: [{ check: "kernel-replay", reason: "no" }],
                  })
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed");
      })
  );
});
