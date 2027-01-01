import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as S from "effect/Schema";

import { makeValidInput, refinementOps } from "./fixtures.fake.ts";

const { flipPair, maybeReverse, maybeReverseNonEmpty } = refinementOps;

export const registerAcceptanceTests = (): void => {
  it.effect(
    "accepts fully discharged transitions and preserves canonical digests under permutation",
    () =>
      Effect.gen(function* () {
        const baseline = makeValidInput();
        const baselineVerdict = C.evaluateRefinementPreconditionSeam(baseline);
        assert.isTrue(baselineVerdict.accepted);
        assert.deepStrictEqual(baselineVerdict.violations, []);
        assert.isNotNull(baselineVerdict.inputDigest);
        assert.isNull(baselineVerdict.sourcesDigest);
        assert.deepStrictEqual(baselineVerdict.checkedTransitions, [
          "settle",
          "withdraw",
        ]);
        assert.deepStrictEqual(baselineVerdict.checkedEntrypoints, [
          "programs/vault/src/batch.rs#handle_batch_withdraw",
          "programs/vault/src/settle.rs#handle_settle",
          "programs/vault/src/withdraw.rs#handle_withdraw",
        ]);
        assert.deepStrictEqual(baselineVerdict.totals, {
          transitions: 2,
          obligations: 5,
          entrypoints: 3,
          checkedPairs: 8,
          dischargedPairs: 8,
        });
        assert.isTrue(S.is(C.RefinementPreconditionVerdict)(baselineVerdict));

        const verdict = yield* exhaustive({
          axes: {
            flipTransitions: [false, true],
            flipObligations: [false, true],
            flipChecks: [false, true],
            flipEntrypoints: [false, true],
            flipDischarges: [false, true],
          } as const,
          prop: ({
            flipTransitions,
            flipObligations,
            flipChecks,
            flipEntrypoints,
            flipDischarges,
          }) =>
            Effect.sync(() => {
              const permuted: C.RefinementPreconditionInput = {
                ...baseline,
                transitions: Arr.map(
                  maybeReverse(baseline.transitions, flipTransitions),
                  (t) => ({
                    ...t,
                    preconditions: Arr.map(
                      maybeReverseNonEmpty(t.preconditions, flipObligations),
                      (ob) => ({
                        ...ob,
                        requiredChecks: maybeReverseNonEmpty(
                          ob.requiredChecks,
                          flipChecks
                        ),
                        ...(ob.accounts === undefined
                          ? {}
                          : {
                              accounts: maybeReverseNonEmpty(
                                ob.accounts,
                                flipChecks
                              ),
                            }),
                        ...(ob.disjointPairs === undefined
                          ? {}
                          : {
                              disjointPairs: maybeReverseNonEmpty(
                                Arr.map(ob.disjointPairs, (p) =>
                                  flipPair(p, flipChecks)
                                ) as readonly [
                                  C.DisjointAccountPair,
                                  ...Array<C.DisjointAccountPair>,
                                ],
                                flipChecks
                              ),
                            }),
                      })
                    ),
                  })
                ),
                entrypoints: Arr.map(
                  maybeReverse(baseline.entrypoints, flipEntrypoints),
                  (ep) => ({
                    ...ep,
                    discharges: Arr.map(
                      maybeReverse(ep.discharges, flipDischarges),
                      (d) => ({
                        ...d,
                        dischargedChecks: maybeReverse(
                          d.dischargedChecks,
                          flipChecks
                        ),
                        ...(d.verifiedAccounts === undefined
                          ? {}
                          : {
                              verifiedAccounts: maybeReverse(
                                d.verifiedAccounts,
                                flipChecks
                              ),
                            }),
                        ...(d.verifiedDisjointPairs === undefined
                          ? {}
                          : {
                              verifiedDisjointPairs: maybeReverse(
                                Arr.map(d.verifiedDisjointPairs, (p) =>
                                  flipPair(p, flipChecks)
                                ),
                                flipChecks
                              ),
                            }),
                      })
                    ),
                  })
                ),
              };
              const got = C.evaluateRefinementPreconditionSeam(permuted);
              const fromJson = C.evaluateRefinementPreconditionSeamJson(
                JSON.stringify(permuted)
              );
              assert.deepStrictEqual(got, baselineVerdict);
              assert.deepStrictEqual(fromJson, baselineVerdict);
              assert.strictEqual(
                C.computeRefinementPreconditionInputDigest(permuted),
                baselineVerdict.inputDigest
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
  );
};
