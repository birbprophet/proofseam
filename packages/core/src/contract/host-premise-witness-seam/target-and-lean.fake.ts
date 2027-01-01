import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { codesOf, VALID_INPUT, VALID_THEOREM } from "./fixtures.fake.ts";

export const registerTargetAndLeanTests = (): void => {
  it.effect(
    "detects refinement-target weakening from lowered state t to abstract state u and tautologies",
    () =>
      Effect.gen(function* () {
        const cases = [
          "missingTarget",
          "missingObservedLhs",
          "sameLoweredAndAbstractVar",
          "weakenedRoleAbstract",
          "weakenedRolePreState",
          "weakenedVarToAbstract",
          "droppedPhaseBefore",
          "droppedPhaseDropped",
          "droppedRhsPhaseBefore",
          "lhsMissingFromSignature",
          "rhsMissingFromSignature",
          "tautologyAbstractSelf",
          "tautologyLoweredSelf",
          "signatureWeakenedToViewU",
          "signatureDropsAfterPhase",
          "exprVarMismatch",
          "exprPhaseMismatch",
          "signatureLhsMismatch",
        ] as const;

        const baseTarget = VALID_THEOREM.target;
        assert.isDefined(baseTarget);
        const sameVarRes = C.evaluateHostPremiseWitnessSeam({
          ...VALID_INPUT,
          theorems: [
            {
              ...VALID_THEOREM,
              target: {
                ...baseTarget,
                expectedLoweredVar: "u",
                abstractVar: "u",
                observedLhs: {
                  stateRole: "lowered",
                  stateVar: "u",
                  phase: "after",
                  expression: "view u after",
                },
                conclusionSignature: "view u after = dispatch u after",
              },
            },
          ],
        });
        assert.isTrue(
          Arr.some(sameVarRes.violations, (f) =>
            Str.includes("must be distinct from abstract variable")(f.message)
          )
        );
        const verdict = yield* exhaustive({
          axes: { kind: cases },
          prop: ({ kind }) =>
            Effect.sync(() => {
              let target: C.RefinementTargetSpec | undefined = baseTarget;
              let expected: ReadonlyArray<C.HostPremiseWitnessViolationCode> =
                [];

              switch (kind) {
                case "missingTarget":
                  target = undefined;
                  expected = ["refinement-target-missing"];
                  break;
                case "missingObservedLhs": {
                  const { observedLhs: _omitLhs, ...withoutLhs } = baseTarget;
                  target = withoutLhs;
                  expected = ["refinement-target-missing"];
                  break;
                }
                case "sameLoweredAndAbstractVar":
                  target = {
                    ...baseTarget,
                    expectedLoweredVar: "u",
                    abstractVar: "u",
                    observedLhs: {
                      stateRole: "lowered",
                      stateVar: "u",
                      phase: "after",
                      expression: "view u after",
                    },
                    conclusionSignature: "view u after = dispatch u after",
                  };
                  expected = ["refinement-target-weakened"];
                  break;
                case "weakenedRoleAbstract":
                  target = {
                    ...baseTarget,
                    observedLhs: {
                      stateRole: "abstract",
                      stateVar: "u",
                      phase: "after",
                      expression: "view u after",
                    },
                    conclusionSignature: "view u after = dispatch u after",
                  };
                  expected = [
                    "refinement-target-weakened",
                    "refinement-target-tautological",
                  ];
                  break;
                case "weakenedRolePreState":
                  target = {
                    ...baseTarget,
                    observedLhs: {
                      stateRole: "pre-state",
                      stateVar: "t",
                      phase: "after",
                      expression: "view t after",
                    },
                  };
                  expected = ["refinement-target-weakened"];
                  break;
                case "weakenedVarToAbstract":
                  target = {
                    ...baseTarget,
                    observedLhs: {
                      stateRole: "lowered",
                      stateVar: "u",
                      phase: "after",
                      expression: "view u after",
                    },
                    conclusionSignature: "view u after = dispatch u after",
                  };
                  expected = ["refinement-target-weakened"];
                  break;
                case "droppedPhaseBefore":
                  target = {
                    ...baseTarget,
                    observedLhs: {
                      stateRole: "lowered",
                      stateVar: "t",
                      phase: "before",
                      expression: "view t before",
                    },
                    conclusionSignature: "view t before = dispatch u after",
                  };
                  expected = ["refinement-target-dropped-post-state"];
                  break;
                case "droppedPhaseDropped":
                  target = {
                    ...baseTarget,
                    observedLhs: {
                      stateRole: "lowered",
                      stateVar: "t",
                      phase: "dropped",
                      expression: "view t",
                    },
                    conclusionSignature: "view t = dispatch u after",
                  };
                  expected = ["refinement-target-dropped-post-state"];
                  break;
                case "droppedRhsPhaseBefore":
                  target = {
                    ...baseTarget,
                    observedRhs: {
                      stateRole: "abstract",
                      stateVar: "u",
                      phase: "before",
                      expression: "dispatch u before",
                    },
                    conclusionSignature: "view t after = dispatch u before",
                  };
                  expected = ["refinement-target-dropped-post-state"];
                  break;
                case "lhsMissingFromSignature":
                  target = {
                    ...baseTarget,
                    conclusionSignature: "other t after = dispatch u after",
                  };
                  expected = ["refinement-target-signature-mismatch"];
                  break;
                case "rhsMissingFromSignature":
                  target = {
                    ...baseTarget,
                    conclusionSignature: "view t after = other u after",
                  };
                  expected = ["refinement-target-signature-mismatch"];
                  break;
                case "tautologyAbstractSelf":
                  target = {
                    ...baseTarget,
                    observedLhs: {
                      stateRole: "abstract",
                      stateVar: "u",
                      phase: "after",
                      expression: "view u after",
                    },
                    observedRhs: {
                      stateRole: "abstract",
                      stateVar: "u",
                      phase: "after",
                      expression: "view u after",
                    },
                    conclusionSignature: "view u after = view u after",
                  };
                  expected = [
                    "refinement-target-weakened",
                    "refinement-target-tautological",
                  ];
                  break;
                case "tautologyLoweredSelf": {
                  const { observedRhs: _omitRhs, ...targetNoRhs } = baseTarget;
                  target = {
                    ...targetNoRhs,
                    conclusionSignature: "view t after = view t after",
                  };
                  expected = ["refinement-target-tautological"];
                  break;
                }
                case "signatureWeakenedToViewU":
                  target = {
                    ...baseTarget,
                    observedLhs: {
                      stateRole: "lowered",
                      stateVar: "t",
                      phase: "after",
                      expression: "view t after",
                    },
                    conclusionSignature:
                      "view u after ∧ view t after = dispatch u after",
                  };
                  expected = ["refinement-target-weakened"];
                  break;
                case "signatureDropsAfterPhase":
                  target = {
                    ...baseTarget,
                    conclusionSignature:
                      "view t before ∧ view t after = dispatch u after",
                  };
                  expected = ["refinement-target-dropped-post-state"];
                  break;
                case "exprVarMismatch":
                  target = {
                    ...baseTarget,
                    observedLhs: {
                      stateRole: "lowered",
                      stateVar: "t",
                      phase: "after",
                      expression: "view u after",
                    },
                    conclusionSignature: "view u after = dispatch u after",
                  };
                  expected = ["refinement-target-weakened"];
                  break;
                case "exprPhaseMismatch":
                  target = {
                    ...baseTarget,
                    observedLhs: {
                      stateRole: "lowered",
                      stateVar: "t",
                      phase: "after",
                      expression: "view t before",
                    },
                    conclusionSignature: "view t before = dispatch u after",
                  };
                  expected = ["refinement-target-dropped-post-state"];
                  break;
                case "signatureLhsMismatch": {
                  const { observedRhs: _omitRhs, ...withoutRhs } = baseTarget;
                  target = {
                    ...withoutRhs,
                    conclusionSignature: "dispatch u after = view t after",
                  };
                  expected = ["refinement-target-signature-mismatch"];
                  break;
                }
              }
              const { target: _omitTarget, ...thmNoTarget } = VALID_THEOREM;
              const input: C.HostPremiseWitnessInput = {
                ...VALID_INPUT,
                theorems: [
                  target === undefined
                    ? thmNoTarget
                    : { ...thmNoTarget, target },
                ],
              };
              const res = C.evaluateHostPremiseWitnessSeam(input);
              assert.isFalse(res.accepted, kind);
              assert.sameMembers(codesOf(res), [...expected], kind);
              assert.strictEqual(res.totals.targetsIntact, 0);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
  );

  it.effect(
    "verifies declared Lean source theorem symbols outside comments and strings",
    () =>
      Effect.gen(function* () {
        const goodRef =
          "namespace OptionHouse\ntheorem lowered_agrees_dispatch : True := by trivial\nend OptionHouse\n";
        const goodInv =
          "theorem Next.Inv.solvent : True := by trivial\ntheorem Next.Inv.sober : True := by trivial\ntheorem Next.Inv.book_inv : True := by trivial\n";
        const okSources: ReadonlyArray<C.HostPremiseWitnessSource> = [
          { path: "lean/Refinement.lean", content: goodRef },
          { path: "lean/Invariants.lean", content: goodInv },
        ];
        const okRes = C.evaluateHostPremiseWitnessSeamWithSources({
          input: VALID_INPUT,
          sources: okSources,
        });
        assert.isTrue(okRes.accepted, JSON.stringify(okRes));
        assert.isNotNull(okRes.sourcesDigest);
        const s0 = okSources[0];
        const s1 = okSources[1];
        assert.isDefined(s0);
        assert.isDefined(s1);
        const revRes = C.evaluateHostPremiseWitnessSeamWithSources({
          input: VALID_INPUT,
          sources: [s1, s0],
        });
        assert.strictEqual(revRes.sourcesDigest, okRes.sourcesDigest);

        const sourceCases = [
          "missing",
          "lineComment",
          "nestedBlockComment",
          "stringLiteral",
          "suffixCollision",
          "malformedUtf16",
        ] as const;

        const verdict = yield* exhaustive({
          axes: { kind: sourceCases },
          prop: ({ kind }) =>
            Effect.sync(() => {
              let refContent: string | null = goodRef;
              let expected: C.HostPremiseWitnessViolationCode =
                "unwired-theorem-symbol";
              switch (kind) {
                case "missing":
                  refContent = null;
                  expected = "unresolved-source";
                  break;
                case "lineComment":
                  refContent = "-- theorem lowered_agrees_dispatch\n";
                  break;
                case "nestedBlockComment":
                  refContent =
                    "/- outer /- inner -/\nnamespace OptionHouse\ntheorem lowered_agrees_dispatch : True := by trivial\nend OptionHouse\n-/\n";
                  break;
                case "stringLiteral":
                  refContent =
                    'def s := "escaped \\" lowered_agrees_dispatch"\n';
                  break;
                case "suffixCollision":
                  refContent =
                    "theorem lowered_agrees_dispatch_v2 : True := by trivial\n";
                  break;
                case "malformedUtf16":
                  refContent = `${goodRef}\uD800`;
                  expected = "unresolved-source";
                  break;
              }
              const res = C.evaluateHostPremiseWitnessSeamWithSources({
                input: VALID_INPUT,
                sources: [
                  { path: "lean/Refinement.lean", content: refContent },
                  { path: "lean/Invariants.lean", content: goodInv },
                ],
              });
              assert.isFalse(res.accepted, kind);
              assert.sameMembers(codesOf(res), [expected], kind);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const badSources = C.evaluateHostPremiseWitnessSeamWithSources({
          input: VALID_INPUT,
          sources: [
            {
              path: "lean/Refinement.lean",
              content: Str.repeat(C.MAX_HOST_PREMISE_SOURCE_CHARS + 1)("a"),
            },
          ],
        });
        assert.isFalse(badSources.accepted);
        assert.sameMembers(codesOf(badSources), ["invalid-input"]);
      })
  );
};
