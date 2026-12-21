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

describe("AntiTheaterReceipt MBT oracle", () => {
  it.effect(
    "enforces every anti-theater refusal gate under fault injection",
    () =>
      Effect.gen(function* () {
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
            return { base, surface, badKilled, missingWitness: id + 99 };
          },
          prop: ({ base, surface, badKilled, missingWitness }) =>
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
            }),
        });
        assert.strictEqual(verdict._tag, "Passed");
      })
  );
});
