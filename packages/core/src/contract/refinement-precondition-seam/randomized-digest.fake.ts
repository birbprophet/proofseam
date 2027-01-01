import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { makeValidInput } from "./fixtures.fake.ts";

export const registerRandomizedDigestTests = (): void => {
  it.effect(
    "verdict digest responds deterministically to randomized obligation check drops across all handlers",
    () =>
      Effect.gen(function* () {
        const baseline = makeValidInput();
        const baselineVerdict = C.evaluateRefinementPreconditionSeam(baseline);
        const verdict = yield* checkTape({
          seed: 0x0476_2026,
          runs: 36,
          gen: (t) => {
            const epIdx = t.int(0, 2);
            const maxOb = epIdx === 2 ? 1 : 2;
            const obIdx = t.int(0, maxOb);
            const maxCheck = epIdx === 2 && obIdx === 1 ? 0 : 1;
            return {
              epIdx,
              obIdx,
              dropCheckIdx: t.int(0, maxCheck),
            };
          },
          prop: ({ epIdx, obIdx, dropCheckIdx }) =>
            Effect.sync(() => {
              const mutated: C.RefinementPreconditionInput = {
                ...baseline,
                entrypoints: Arr.map(baseline.entrypoints, (ep, i) =>
                  i !== epIdx
                    ? ep
                    : {
                        ...ep,
                        discharges: Arr.map(ep.discharges, (d, j) =>
                          j !== obIdx
                            ? d
                            : {
                                ...d,
                                dischargedChecks: Arr.filter(
                                  d.dischargedChecks,
                                  (_, k) => k !== dropCheckIdx
                                ),
                              }
                        ),
                      }
                ),
              };
              const judged = C.evaluateRefinementPreconditionSeam(mutated);
              const again = C.evaluateRefinementPreconditionSeam(mutated);
              assert.isFalse(judged.accepted);
              assert.strictEqual(judged.verdictDigest, again.verdictDigest);
              assert.notStrictEqual(
                judged.verdictDigest,
                baselineVerdict.verdictDigest
              );
              assert.strictEqual(
                judged.violations[0]?.code,
                "precondition-partially-discharged"
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
  );
};
