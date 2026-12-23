import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

const refused = (receipt: C.AntiTheaterReceipt, check: string) => {
  const v = C.acceptAntiTheaterReceipt(receipt);
  assert.isTrue(!v.accepted && Arr.some(v.refusals, (r) => r.check === check));
};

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
  [
    "callgraph-binding",
    part("surface", { productionEntries: [1], calls: [[1, 1]] }),
  ],
  ["callgraph-binding", part("surface", { liveSinks: [2], flows: [[2, 2]] })],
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
        let completed = 0;
        const verdict = yield* checkTape({
          seed: 0x51a7_c0de,
          runs: 120,
          gen: (t) => {
            const id = t.int(1, 50);
            const total = t.int(10, 200);
            const minPct = t.int(50, 95);
            const killed = Math.ceil((total * minPct) / 100);
            const badKilled = Math.max(
              0,
              Math.floor((total * minPct) / 100) - 1
            );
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
                  { id: id + 1, active: false },
                ],
                differentialWitnesses: [id],
                humanSignOffs: [],
              },
              source: "kernel",
              replayDigest: `replay-${String(id)}`,
              baseHash: hash,
              headHash: hash,
            };
            const faults = Arr.filter(FAULTS, () => t.int(0, 5) === 0);
            return {
              base,
              surface,
              badKilled,
              missingWitness: id + 99,
              faults,
            };
          },
          prop: ({ base, surface, badKilled, missingWitness, faults }) =>
            Effect.sync(() => {
              const clean = C.acceptAntiTheaterReceipt(base);
              assert.isTrue(clean.accepted && clean.refusals.length === 0);
              refused({ ...base, witness: null }, "non-vacuity");
              refused({ ...base, witness: missingWitness }, "non-vacuity");
              refused({ ...base, kind: "groundRfl" }, "universal-statement");
              refused(
                { ...base, surface: { ...surface, flows: [], liveSinks: [4] } },
                "callgraph-binding"
              );
              refused(
                { ...base, ratio: { ...base.ratio, mutantsKilled: badKilled } },
                "mutant-floor"
              );
              refused(
                {
                  ...base,
                  ledger: { ...base.ledger, differentialWitnesses: [] },
                },
                "assumptions-closed"
              );
              refused({ ...base, source: "static" }, "kernel-replay");
              refused(
                { ...base, headHash: `${base.baseHash}-drift` },
                "digest-integrity"
              );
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
              const [id, next] = base.premise;
              assert.isDefined(id);
              assert.isDefined(next);
              const active = Arr.map([id, next], (n) => ({
                id: n,
                active: true,
              }));
              const ledgers = [
                {
                  entries: active,
                  differentialWitnesses: [id],
                  humanSignOffs: [next],
                },
                {
                  entries: active,
                  differentialWitnesses: [],
                  humanSignOffs: [id, next],
                },
                {
                  entries: active,
                  differentialWitnesses: [id, next],
                  humanSignOffs: [],
                },
                { entries: [], differentialWitnesses: [], humanSignOffs: [] },
              ];
              for (const ledger of ledgers)
                assert.isTrue(
                  C.acceptAntiTheaterReceipt({ ...base, ledger }).accepted
                );
              const linked = part("ledger", ledgers[0] ?? {})(base);
              for (const chosen of [
                [],
                ...Arr.map(FAULTS, (x) => [x]),
                faults,
              ]) {
                const v = C.acceptAntiTheaterReceipt(
                  Arr.reduce(chosen, linked, (r, [, fault]) => fault(r))
                );
                assert.deepStrictEqual(
                  Arr.map(v.refusals, (r) => r.check),
                  Arr.dedupe(Arr.map(chosen, ([check]) => check))
                );
                assert.strictEqual(v.accepted, chosen.length === 0);
              }
              completed += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.strictEqual(completed, 120);
      }),
    30_000
  );
});
