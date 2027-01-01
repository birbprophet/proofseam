import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Str from "effect/String";

import { codesOf, VALID_INPUT, VALID_THEOREM } from "./fixtures.fake.ts";

export const assertR1TargetAndLeanHardening = (): void => {
  assert.isFunction(C.evaluateHostPremiseWitnessSeam);
  assert.isFunction(C.evaluateHostPremiseWitnessSeamWithSources);
  assert.isFunction(C.evaluateHostPremiseWitnessSeamJson);
  assert.isFunction(C.decodeHostPremiseWitnessInputJson);
  assert.isFunction(C.hostPremiseWitnessSourcePaths);
  assert.isFunction(C.refuseHostPremiseWitness);

  const baseTarget = VALID_THEOREM.target;
  assert.isDefined(baseTarget);

  const targetGrammarCases = [
    [
      "parenWrappedTautology",
      {
        ...baseTarget,
        observedRhs: undefined,
        conclusionSignature: "view t after = (view t after)",
      },
      ["refinement-target-tautological"],
    ],
    [
      "doubleParenTautology",
      {
        ...baseTarget,
        observedRhs: undefined,
        conclusionSignature: "((view t after)) = ( view t after )",
      },
      ["refinement-target-tautological"],
    ],
    [
      "unrecognizedSigTrue",
      {
        ...baseTarget,
        observedRhs: undefined,
        conclusionSignature: "True",
      },
      ["refinement-target-signature-mismatch"],
    ],
    [
      "unrecognizedLhsViewU",
      {
        ...baseTarget,
        observedLhs: {
          stateRole: "lowered" as const,
          stateVar: "t",
          phase: "after" as const,
          expression: "view u",
        },
        conclusionSignature: "view u = dispatch u after",
      },
      ["refinement-target-signature-mismatch"],
    ],
    [
      "unrecognizedLhsParenVar",
      {
        ...baseTarget,
        observedLhs: {
          stateRole: "lowered" as const,
          stateVar: "t",
          phase: "after" as const,
          expression: "view (u) after",
        },
        conclusionSignature: "view (u) after = dispatch u after",
      },
      ["refinement-target-signature-mismatch"],
    ],
    [
      "unrecognizedLhsViewTNoPhase",
      {
        ...baseTarget,
        observedLhs: {
          stateRole: "lowered" as const,
          stateVar: "t",
          phase: "after" as const,
          expression: "view t",
        },
        conclusionSignature: "view t = dispatch u after",
      },
      ["refinement-target-signature-mismatch"],
    ],
    [
      "unrecognizedLhsTrue",
      {
        ...baseTarget,
        observedLhs: {
          stateRole: "lowered" as const,
          stateVar: "t",
          phase: "after" as const,
          expression: "True",
        },
        conclusionSignature: "True = dispatch u after",
      },
      ["refinement-target-signature-mismatch"],
    ],
    [
      "unrecognizedRhsTrue",
      {
        ...baseTarget,
        observedRhs: {
          stateRole: "abstract" as const,
          stateVar: "u",
          phase: "after" as const,
          expression: "True",
        },
        conclusionSignature: "view t after = True",
      },
      ["refinement-target-signature-mismatch"],
    ],
    [
      "unrecognizedRhsNoObservedRhs",
      {
        ...baseTarget,
        observedRhs: undefined,
        conclusionSignature: "view t after = True",
      },
      ["refinement-target-signature-mismatch"],
    ],
    [
      "rhsRoleLowered",
      {
        ...baseTarget,
        observedRhs: {
          stateRole: "lowered" as const,
          stateVar: "u",
          phase: "after" as const,
          expression: "dispatch u after",
        },
      },
      ["refinement-target-weakened"],
    ],
    [
      "rhsVarMismatch",
      {
        ...baseTarget,
        observedRhs: {
          stateRole: "abstract" as const,
          stateVar: "v",
          phase: "after" as const,
          expression: "dispatch v after",
        },
        conclusionSignature: "view t after = dispatch v after",
      },
      ["refinement-target-weakened"],
    ],
    [
      "rhsExprVarMismatch",
      {
        ...baseTarget,
        observedRhs: {
          stateRole: "abstract" as const,
          stateVar: "u",
          phase: "after" as const,
          expression: "dispatch w after",
        },
        conclusionSignature: "view t after = dispatch w after",
      },
      ["refinement-target-weakened"],
    ],
    [
      "rhsNoObsVarMismatch",
      {
        ...baseTarget,
        observedRhs: undefined,
        conclusionSignature: "view t after = dispatch w after",
      },
      ["refinement-target-weakened"],
    ],
    [
      "rhsNoObsPhaseBefore",
      {
        ...baseTarget,
        observedRhs: undefined,
        conclusionSignature: "view t after = dispatch u before",
      },
      ["refinement-target-dropped-post-state"],
    ],
    [
      "validOuterParensAccepted",
      {
        ...baseTarget,
        observedLhs: {
          stateRole: "lowered" as const,
          stateVar: "t",
          phase: "after" as const,
          expression: "(view t after)",
        },
        conclusionSignature: "(view t after) = (dispatch u after)",
      },
      [],
    ],
  ] as const;

  for (const [label, spec, expected] of targetGrammarCases) {
    const { observedRhs: _unused, ...stripped } = baseTarget;
    const target: C.RefinementTargetSpec =
      spec.observedRhs === undefined
        ? {
            expectedLoweredVar: spec.expectedLoweredVar,
            abstractVar: spec.abstractVar,
            ...(spec.observedLhs === undefined
              ? {}
              : { observedLhs: spec.observedLhs }),
            conclusionSignature: spec.conclusionSignature,
          }
        : { ...stripped, ...spec };
    const res = C.evaluateHostPremiseWitnessSeam({
      ...VALID_INPUT,
      theorems: [{ ...VALID_THEOREM, target }],
    });
    assert.strictEqual(res.accepted, expected.length === 0, label);
    assert.sameMembers(codesOf(res), [...expected], label);
    if (label === "rhsVarMismatch") {
      assert.isTrue(
        Arr.some(res.violations, (v) =>
          Str.includes("observes RHS state 'v'")(v.message)
        ),
        label
      );
    }
  }

  const goodRef =
    "namespace OptionHouse\nprivate theorem lowered_agrees_dispatch : True := by\n  have sorry_free := true\n  -- sorry\n  trivial\nend OptionHouse\n";
  const leanCases = [
    [
      "axiomRejected",
      "axiom Next.Inv.solvent : False\ntheorem Next.Inv.sober : True := by trivial\ntheorem Next.Inv.book_inv : True := by trivial\n",
      ["unwired-theorem-symbol"],
    ],
    [
      "defRejected",
      "def Next.Inv.solvent := 0\ntheorem Next.Inv.sober : True := by trivial\ntheorem Next.Inv.book_inv : True := by trivial\n",
      ["unwired-theorem-symbol"],
    ],
    [
      "opaqueRejected",
      "opaque Next.Inv.solvent : Nat\ntheorem Next.Inv.sober : True := by trivial\ntheorem Next.Inv.book_inv : True := by trivial\n",
      ["unwired-theorem-symbol"],
    ],
    [
      "sorryBodyRejected",
      "theorem Next.Inv.solvent : True := by trivial\ntheorem Next.Inv.sober : True := by trivial\ntheorem Next.Inv.book_inv : False := by sorry\n",
      ["completeness-discharge-sorry"],
    ],
    [
      "admitBodyRejected",
      "theorem Next.Inv.solvent : True := by trivial\ntheorem Next.Inv.sober : True := by trivial\ntheorem Next.Inv.book_inv : False := by\n  admit\n",
      ["completeness-discharge-sorry"],
    ],
    [
      "unicodeBoundaryRejected",
      "theorem Next.Inv.solventα : True := by trivial\ntheorem Next.Inv.sober : True := by trivial\ntheorem Next.Inv.book_inv : True := by trivial\n",
      ["unwired-theorem-symbol"],
    ],
    [
      "wrongNamespaceRejected",
      "namespace Other\ntheorem solvent : True := by trivial\nend Other\ntheorem Next.Inv.sober : True := by trivial\ntheorem Next.Inv.book_inv : True := by trivial\n",
      ["unwired-theorem-symbol"],
    ],
    [
      "rootShortNameRejected",
      "theorem solvent : True := by trivial\ntheorem Next.Inv.sober : True := by trivial\ntheorem Next.Inv.book_inv : True := by trivial\n",
      ["unwired-theorem-symbol"],
    ],
    [
      "nestedNamespaceLemmaAccepted",
      'namespace Next\nnamespace Inv\n@[simp] lemma solvent : True := by\n  have h := "admit"\n  trivial\ntheorem sober : True := by trivial\ntheorem book_inv : True := by trivial\nend Inv\nend Next\n',
      [],
    ],
    [
      "multiSegNamespaceAccepted",
      "namespace Next.Inv\ntheorem solvent : True := by trivial\ntheorem sober : True := by trivial\ntheorem book_inv : True := by trivial\nend Next.Inv\n",
      [],
    ],
    [
      "setOptionInProofHidesSorryRejected",
      "theorem Next.Inv.solvent : True := by trivial\ntheorem Next.Inv.sober : True := by trivial\ntheorem Next.Inv.book_inv : False := by\n  set_option pp.all true in\n    sorry\n",
      ["completeness-discharge-sorry"],
    ],
    [
      "col0SetOptionInHidesSorryRejected",
      "theorem Next.Inv.solvent : True := by trivial\ntheorem Next.Inv.sober : True := by trivial\ntheorem Next.Inv.book_inv : False := by\nset_option pp.all true in\n  sorry\n",
      ["completeness-discharge-sorry"],
    ],
    [
      "indentedDeclDoesNotEndProofRejected",
      "theorem Next.Inv.solvent : True := by trivial\ntheorem Next.Inv.sober : True := by trivial\ntheorem Next.Inv.book_inv : False := by\n  def helper := 1\n  sorry\n",
      ["completeness-discharge-sorry"],
    ],
    [
      "col0SetOptionValidAccepted",
      "theorem Next.Inv.solvent : True := by trivial\nset_option pp.all true in\ntheorem Next.Inv.sober : True := by trivial\ntheorem Next.Inv.book_inv : True := by trivial\n",
      [],
    ],
    [
      "prooflessTheoremRejected",
      "theorem Next.Inv.solvent : True := by trivial\ntheorem Next.Inv.sober : True := by trivial\ntheorem Next.Inv.book_inv : False\n",
      ["unwired-theorem-symbol"],
    ],
    [
      "emptyAssignProofRejected",
      "theorem Next.Inv.solvent : True := by trivial\ntheorem Next.Inv.sober : True := by trivial\ntheorem Next.Inv.book_inv : False :=\n",
      ["unwired-theorem-symbol"],
    ],
    [
      "emptyByProofRejected",
      "theorem Next.Inv.solvent : True := by trivial\ntheorem Next.Inv.sober : True := by trivial\ntheorem Next.Inv.book_inv : False := by\n",
      ["unwired-theorem-symbol"],
    ],
    [
      "prooflessWithLetInTypeRejected",
      "theorem Next.Inv.solvent : True := by trivial\ntheorem Next.Inv.sober : True := by trivial\ntheorem Next.Inv.book_inv : (let x := 1; x = 1)\n",
      ["unwired-theorem-symbol"],
    ],
    [
      "charLitDoubleQuoteHidesSorryRejected",
      "theorem Next.Inv.solvent : True := by trivial\ntheorem Next.Inv.sober : True := by trivial\ntheorem Next.Inv.book_inv : False := by\n  let c := '\"'\n  sorry\n",
      ["completeness-discharge-sorry"],
    ],
    [
      "charLitEscapesHideSorryRejected",
      "theorem Next.Inv.solvent : True := by trivial\ntheorem Next.Inv.sober : True := by trivial\ntheorem Next.Inv.book_inv : False := by\n  let a := '\\''\n  let b := '\\\\'\n  let c := '\\n'\n  let d := '\\x22'\n  let e := '\\u0022'\n  let f := '\"'\n  sorry\n",
      ["completeness-discharge-sorry"],
    ],
    [
      "primeIdentifierAccepted",
      "theorem Next.Inv.solvent : True := by trivial\ntheorem Next.Inv.sober : True := by trivial\ntheorem Next.Inv.book_inv : True := by\n  let x' := 1\n  let y' := x'\n  trivial\n",
      [],
    ],
    [
      "equationCompilerProofAccepted",
      "theorem Next.Inv.solvent : True := by trivial\ntheorem Next.Inv.sober : True := by trivial\ntheorem Next.Inv.book_inv : Nat → True\n  | 0 => trivial\n  | _ => trivial\n",
      [],
    ],
    [
      "equationCompilerEmptyArmRejected",
      "theorem Next.Inv.solvent : True := by trivial\ntheorem Next.Inv.sober : True := by trivial\ntheorem Next.Inv.book_inv : Nat → True\n  | _ =>\n",
      ["unwired-theorem-symbol"],
    ],
    [
      "booleanOrInTypeNoProofRejected",
      "theorem Next.Inv.solvent : True := by trivial\ntheorem Next.Inv.sober : True := by trivial\ntheorem Next.Inv.book_inv : a || b\n",
      ["unwired-theorem-symbol"],
    ],
  ] as const;

  for (const [label, invContent, expected] of leanCases) {
    const res = C.evaluateHostPremiseWitnessSeamWithSources({
      input: VALID_INPUT,
      sources: [
        { path: "lean/Refinement.lean", content: goodRef },
        { path: "lean/Invariants.lean", content: invContent },
      ],
    });
    assert.strictEqual(res.accepted, expected.length === 0, label);
    assert.sameMembers(codesOf(res), [...expected], label);
    if (label === "axiomRejected") {
      assert.isTrue(
        Arr.some(res.violations, (v) =>
          Str.includes("not found outside comments and strings")(v.message)
        ),
        label
      );
    }
    if (label === "prooflessTheoremRejected") {
      assert.isTrue(
        Arr.some(res.violations, (v) =>
          Str.includes("has no proof body")(v.message)
        ),
        label
      );
    }
  }

  const dupSourcesAB = C.evaluateHostPremiseWitnessSeamWithSources({
    input: VALID_INPUT,
    sources: [
      { path: "lean/Refinement.lean", content: goodRef },
      { path: "lean/Refinement.lean", content: null },
    ],
  });
  const dupSourcesBA = C.evaluateHostPremiseWitnessSeamWithSources({
    input: VALID_INPUT,
    sources: [
      { path: "lean/Refinement.lean", content: null },
      { path: "lean/Refinement.lean", content: goodRef },
    ],
  });
  assert.isFalse(dupSourcesAB.accepted);
  assert.sameMembers(codesOf(dupSourcesAB), ["invalid-input"]);
  assert.strictEqual(dupSourcesAB.verdictDigest, dupSourcesBA.verdictDigest);
};
