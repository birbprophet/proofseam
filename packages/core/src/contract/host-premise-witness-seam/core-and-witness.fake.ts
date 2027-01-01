import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import {
  codesOf,
  CORE_INV_THEOREM,
  hostPremiseOps,
  SOLVENT_THEOREM,
  VALID_INPUT,
  VALID_THEOREM,
} from "./fixtures.fake.ts";
import {
  assertHostWitnessCase,
  HOST_WITNESS_CASES,
} from "./host-witness-cases.fake.ts";

const { rotate } = hostPremiseOps;

export const registerCoreAndWitnessTests = (): void => {
  it.effect(
    "accepts valid witnessed refinement proofs and preserves permutation-invariant digests",
    () =>
      Effect.gen(function* () {
        const baseline = C.evaluateHostPremiseWitnessSeam(VALID_INPUT);
        assert.isTrue(baseline.accepted, JSON.stringify(baseline));
        assert.deepStrictEqual(baseline.violations, []);
        assert.isNotNull(baseline.inputDigest);
        assert.isNull(baseline.sourcesDigest);
        assert.deepStrictEqual(baseline.totals, {
          theorems: 1,
          hostPremises: 4,
          witnessedHostPremises: 4,
          completenessPremises: 3,
          dischargedCompletenessPremises: 3,
          targetsChecked: 1,
          targetsIntact: 1,
        });
        assert.strictEqual(
          baseline.inputDigest,
          C.computeHostPremiseWitnessInputDigest(VALID_INPUT)
        );

        const verdict = yield* checkTape({
          seed: 0x555_0001,
          runs: 80,
          gen: (t) => ({
            fixShift: t.int(0, 10),
            catShift: t.int(0, 10),
            hpShift: t.int(0, 10),
            cpShift: t.int(0, 10),
            acShift: t.int(0, 10),
            axShift: t.int(0, 10),
            eqForm:
              t.pick(["1", "1.0", "1.000", "2/2", "10/10"] as const) ?? "1.0",
          }),
          prop: ({
            fixShift,
            catShift,
            hpShift,
            cpShift,
            acShift,
            axShift,
            eqForm,
          }) =>
            Effect.sync(() => {
              const permuted: C.HostPremiseWitnessInput = {
                ...VALID_INPUT,
                fixtures: rotate(
                  Arr.map(VALID_INPUT.fixtures, (f) =>
                    f.fixtureId === "fx_rent_exemption_mainnet"
                      ? {
                          ...f,
                          recordedValue: { kind: "number", value: eqForm },
                        }
                      : f
                  ),
                  fixShift
                ),
                theoremCatalog: rotate(
                  Arr.map(VALID_INPUT.theoremCatalog, (c) =>
                    c.theorem === "Next.Inv.solvent"
                      ? { ...c, axioms: rotate(c.axioms, axShift) }
                      : c
                  ),
                  catShift
                ),
                theorems: [
                  {
                    ...VALID_THEOREM,
                    hostPremises: rotate(VALID_THEOREM.hostPremises, hpShift),
                    completenessPremises: rotate(
                      VALID_THEOREM.completenessPremises,
                      cpShift
                    ),
                    assumedHostConstants: rotate(
                      VALID_THEOREM.assumedHostConstants ?? [],
                      acShift
                    ),
                  },
                ],
              };
              const res = C.evaluateHostPremiseWitnessSeam(permuted);
              assert.isTrue(res.accepted, JSON.stringify(res));
              assert.strictEqual(res.inputDigest, baseline.inputDigest);
              assert.strictEqual(res.verdictDigest, baseline.verdictDigest);
              assert.strictEqual(res.accepted, res.violations.length === 0);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
  );

  it.effect(
    "enforces exact rational live-chain host/sysvar witnesses including Rent 1.0 vs 2.0",
    () =>
      Effect.gen(function* () {
        const { assumedHostConstants: _omitAc, ...thmNoConst } = VALID_THEOREM;
        const noWitnessIdRes = C.evaluateHostPremiseWitnessSeam({
          ...VALID_INPUT,
          theorems: [
            {
              ...thmNoConst,
              hostPremises: [
                {
                  premiseId: "p_no_witness",
                  parameter: "rent.exemption_threshold",
                  constraint: { kind: "gte", bound: "1.0" },
                  assumedExpression: "rent.exemption_threshold >= 1.0",
                },
              ],
            },
          ],
        });
        assert.isFalse(noWitnessIdRes.accepted);
        assert.include(
          noWitnessIdRes.violations[0]?.message ?? "",
          "has no witnessFixtureId"
        );

        const rentAssumed2: C.HostPremiseWitnessInput = {
          ...VALID_INPUT,
          theorems: [
            {
              ...VALID_THEOREM,
              hostPremises: [
                {
                  premiseId: "rent_exemption_assumed_2",
                  parameter: "rent.exemption_threshold",
                  constraint: { kind: "gte", bound: "2.0" },
                  assumedExpression: "rent.exemption_threshold >= 2.0",
                  witnessFixtureId: "fx_rent_exemption_mainnet",
                },
              ],
              assumedHostConstants: ["rent.exemption_threshold"],
            },
          ],
        };
        const rentVerdict = C.evaluateHostPremiseWitnessSeam(rentAssumed2);
        assert.isFalse(rentVerdict.accepted);
        assert.sameMembers(codesOf(rentVerdict), [
          "host-premise-unsatisfied",
          "host-constant-unwitnessed",
        ]);

        const verdict = yield* exhaustive({
          axes: { kind: HOST_WITNESS_CASES },
          prop: ({ kind }) =>
            Effect.sync(() => {
              assertHostWitnessCase(kind);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
  );

  it.effect(
    "enforces top-level invariant discharge of completeness premises without sorry, axioms, or cycles",
    () =>
      Effect.gen(function* () {
        const cases = [
          "missingField",
          "unknownTheorem",
          "unverified",
          "usesSorry",
          "sorryAxiom",
          "admitAxiom",
          "customAxiom",
          "premiseMismatch",
          "conclusionMismatch",
          "selfDischarge",
          "directCycleToRefinement",
          "transitiveCycleToRefinement",
          "catalogCycle",
        ] as const;

        const verdict = yield* exhaustive({
          axes: { kind: cases },
          prop: ({ kind }) =>
            Effect.sync(() => {
              let catalog: ReadonlyArray<C.DischargingTheoremRecord> =
                VALID_INPUT.theoremCatalog;
              let cp: C.CompletenessPremiseDeclaration = {
                premiseId: "solvent",
                predicate: "Solvent",
                topLevelInvariant: "Next.Inv",
                dischargingTheorem: "Next.Inv.solvent",
              };
              let expected: C.HostPremiseWitnessViolationCode =
                "completeness-discharge-missing";

              switch (kind) {
                case "missingField":
                  cp = {
                    premiseId: "solvent",
                    predicate: "Solvent",
                    topLevelInvariant: "Next.Inv",
                  };
                  expected = "completeness-discharge-missing";
                  break;
                case "unknownTheorem":
                  cp = { ...cp, dischargingTheorem: "Next.Inv.missing" };
                  expected = "completeness-discharge-missing";
                  break;
                case "unverified":
                  catalog = [
                    { ...SOLVENT_THEOREM, verified: false },
                    CORE_INV_THEOREM,
                  ];
                  expected = "completeness-discharge-unverified";
                  break;
                case "usesSorry":
                  catalog = [
                    { ...SOLVENT_THEOREM, usesSorry: true },
                    CORE_INV_THEOREM,
                  ];
                  expected = "completeness-discharge-sorry";
                  break;
                case "sorryAxiom":
                  catalog = [
                    { ...SOLVENT_THEOREM, axioms: ["propext", "sorryAx"] },
                    CORE_INV_THEOREM,
                  ];
                  expected = "completeness-discharge-sorry";
                  break;
                case "admitAxiom":
                  catalog = [
                    { ...SOLVENT_THEOREM, axioms: ["admit"] },
                    CORE_INV_THEOREM,
                  ];
                  expected = "completeness-discharge-sorry";
                  break;
                case "customAxiom":
                  catalog = [
                    {
                      ...SOLVENT_THEOREM,
                      axioms: ["propext", "Custom.unchecked_axiom"],
                    },
                    CORE_INV_THEOREM,
                  ];
                  expected = "completeness-discharge-axiom";
                  break;
                case "premiseMismatch":
                  catalog = [
                    { ...SOLVENT_THEOREM, premise: "Weaker.LocalInv" },
                    CORE_INV_THEOREM,
                  ];
                  expected = "completeness-discharge-premise-mismatch";
                  break;
                case "conclusionMismatch":
                  catalog = [
                    { ...SOLVENT_THEOREM, conclusion: "WeakSolvent" },
                    CORE_INV_THEOREM,
                  ];
                  expected = "completeness-discharge-conclusion-mismatch";
                  break;
                case "selfDischarge":
                  cp = {
                    ...cp,
                    dischargingTheorem: VALID_THEOREM.theorem,
                  };
                  catalog = [
                    {
                      ...SOLVENT_THEOREM,
                      theorem: VALID_THEOREM.theorem,
                    },
                  ];
                  expected = "completeness-discharge-circular";
                  break;
                case "directCycleToRefinement":
                  catalog = [
                    {
                      ...SOLVENT_THEOREM,
                      dependsOn: [VALID_THEOREM.theorem],
                    },
                  ];
                  expected = "completeness-discharge-circular";
                  break;
                case "transitiveCycleToRefinement":
                  catalog = [
                    SOLVENT_THEOREM,
                    {
                      ...CORE_INV_THEOREM,
                      dependsOn: [VALID_THEOREM.theorem],
                    },
                  ];
                  expected = "completeness-discharge-circular";
                  break;
                case "catalogCycle":
                  catalog = [
                    {
                      ...SOLVENT_THEOREM,
                      dependsOn: ["Next.Inv.core"],
                    },
                    {
                      ...CORE_INV_THEOREM,
                      dependsOn: ["Next.Inv.solvent"],
                    },
                  ];
                  expected = "completeness-discharge-circular";
                  break;
              }
              const input: C.HostPremiseWitnessInput = {
                ...VALID_INPUT,
                theoremCatalog: catalog,
                theorems: [
                  {
                    ...VALID_THEOREM,
                    completenessPremises: [cp],
                  },
                ],
              };
              const res = C.evaluateHostPremiseWitnessSeam(input);
              assert.isFalse(res.accepted, kind);
              assert.sameMembers(codesOf(res), [expected], kind);
              assert.strictEqual(res.totals.dischargedCompletenessPremises, 0);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
  );
};
