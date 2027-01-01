import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";

import {
  codesOf,
  CORE_INV_THEOREM,
  SOLVENT_THEOREM,
  VALID_INPUT,
  VALID_THEOREM,
} from "./fixtures.fake.ts";

export const assertR1ClosureAndExprHardening = (): void => {
  const a = () => {
    const b = () => {
      const c = () => {
        const transitiveCases = [
          [
            "missingDep",
            [
              { ...SOLVENT_THEOREM, dependsOn: ["Missing.Theorem"] },
              CORE_INV_THEOREM,
            ],
            ["completeness-discharge-missing"],
          ],
          [
            "sorryDep",
            [SOLVENT_THEOREM, { ...CORE_INV_THEOREM, usesSorry: true }],
            ["completeness-discharge-sorry"],
          ],
          [
            "sorryAxDep",
            [SOLVENT_THEOREM, { ...CORE_INV_THEOREM, axioms: ["sorryAx"] }],
            ["completeness-discharge-sorry"],
          ],
          [
            "unverifiedDep",
            [SOLVENT_THEOREM, { ...CORE_INV_THEOREM, verified: false }],
            ["completeness-discharge-unverified"],
          ],
          [
            "badAxiomDep",
            [
              SOLVENT_THEOREM,
              { ...CORE_INV_THEOREM, axioms: ["Custom.trans_axiom"] },
            ],
            ["completeness-discharge-axiom"],
          ],
          [
            "multiHopSorryDep",
            [
              SOLVENT_THEOREM,
              { ...CORE_INV_THEOREM, dependsOn: ["Next.Inv.leaf"] },
              {
                theorem: "Next.Inv.leaf",
                premise: "Next.Inv",
                conclusion: "Leaf",
                verified: true,
                usesSorry: true,
                axioms: [],
              },
            ],
            ["completeness-discharge-sorry"],
          ],
        ] as const;

        for (const [label, catalog, expected] of transitiveCases) {
          const res = C.evaluateHostPremiseWitnessSeam({
            ...VALID_INPUT,
            theoremCatalog: catalog,
            theorems: [
              {
                ...VALID_THEOREM,
                completenessPremises: [
                  {
                    premiseId: "solvent",
                    predicate: "Solvent",
                    topLevelInvariant: "Next.Inv",
                    dischargingTheorem: "Next.Inv.solvent",
                  },
                ],
              },
            ],
          });
          assert.isFalse(res.accepted, label);
          assert.sameMembers(codesOf(res), [...expected], label);
        }

        const emptyHost = C.evaluateHostPremiseWitnessSeam({
          ...VALID_INPUT,
          theorems: [
            {
              theorem: VALID_THEOREM.theorem,
              hostPremises: [],
              completenessPremises: VALID_THEOREM.completenessPremises,
              ...(VALID_THEOREM.target === undefined
                ? {}
                : { target: VALID_THEOREM.target }),
            },
          ],
        });
        assert.isFalse(emptyHost.accepted);
        assert.sameMembers(codesOf(emptyHost), [
          "host-premise-missing-witness",
        ]);

        const emptyComp = C.evaluateHostPremiseWitnessSeam({
          ...VALID_INPUT,
          theorems: [
            {
              theorem: VALID_THEOREM.theorem,
              hostPremises: VALID_THEOREM.hostPremises,
              completenessPremises: [],
              ...(VALID_THEOREM.target === undefined
                ? {}
                : { target: VALID_THEOREM.target }),
            },
          ],
        });
        assert.isFalse(emptyComp.accepted);
        assert.sameMembers(codesOf(emptyComp), [
          "completeness-discharge-missing",
        ]);

        const emptyBoth = C.evaluateHostPremiseWitnessSeam({
          ...VALID_INPUT,
          theorems: [
            {
              theorem: VALID_THEOREM.theorem,
              hostPremises: [],
              completenessPremises: [],
              ...(VALID_THEOREM.target === undefined
                ? {}
                : { target: VALID_THEOREM.target }),
            },
          ],
        });
        assert.isFalse(emptyBoth.accepted);
        assert.sameMembers(codesOf(emptyBoth), [
          "host-premise-missing-witness",
          "completeness-discharge-missing",
        ]);

        const exprCases = [
          [
            "contradictoryGte",
            "rent.exemption_threshold",
            { kind: "gte" as const, bound: "1.0" },
            "rent.exemption_threshold >= 2.0",
            false,
          ],
          [
            "wrongOperator",
            "rent.exemption_threshold",
            { kind: "gte" as const, bound: "1.0" },
            "rent.exemption_threshold > 1.0",
            false,
          ],
          [
            "wrongParameter",
            "rent.exemption_threshold",
            { kind: "gte" as const, bound: "1.0" },
            "other.param >= 1.0",
            false,
          ],
          [
            "unparseableExpr",
            "rent.exemption_threshold",
            { kind: "gte" as const, bound: "1.0" },
            "always holds",
            false,
          ],
          [
            "contradictoryEq",
            "rent.burn_percent",
            {
              kind: "eq" as const,
              expected: { kind: "number" as const, value: "100/2" },
            },
            "rent.burn_percent == 51",
            false,
          ],
          [
            "contradictoryRangeInclusivity",
            "rent.exemption_threshold",
            {
              kind: "range" as const,
              min: "1.0",
              max: "2.0",
              minInclusive: false,
              maxInclusive: true,
            },
            "1.0 <= rent.exemption_threshold <= 2.0",
            false,
          ],
          [
            "contradictoryOneOf",
            "runtime.cluster",
            {
              kind: "one-of" as const,
              values: [
                { kind: "string" as const, value: "mainnet-beta" },
                { kind: "string" as const, value: "devnet" },
              ],
            },
            "runtime.cluster in {mainnet-beta, testnet}",
            false,
          ],
          [
            "matchingOneOfBracketSyntax",
            "runtime.cluster",
            {
              kind: "one-of" as const,
              values: [
                { kind: "string" as const, value: "mainnet-beta" },
                { kind: "string" as const, value: "devnet" },
              ],
            },
            "runtime.cluster in [devnet, mainnet-beta]",
            true,
          ],
          [
            "matchingParenWrappedExpr",
            "rent.exemption_threshold",
            { kind: "gte" as const, bound: "1.0" },
            "(rent.exemption_threshold >= 2/2)",
            true,
          ],
        ] as const;

        for (const [
          label,
          parameter,
          constraint,
          assumedExpression,
          ok,
        ] of exprCases) {
          let witnessFixtureId = "fx_rent_exemption_mainnet";
          if (parameter === "rent.burn_percent") {
            witnessFixtureId = "fx_rent_burn_mainnet";
          } else if (parameter === "runtime.cluster") {
            witnessFixtureId = "fx_cluster_name";
          }
          const res = C.evaluateHostPremiseWitnessSeam({
            ...VALID_INPUT,
            theorems: [
              {
                theorem: VALID_THEOREM.theorem,
                hostPremises: [
                  {
                    premiseId: "p_expr",
                    parameter,
                    constraint,
                    assumedExpression,
                    witnessFixtureId,
                  },
                ],
                completenessPremises: VALID_THEOREM.completenessPremises,
                ...(VALID_THEOREM.target === undefined
                  ? {}
                  : { target: VALID_THEOREM.target }),
              },
            ],
          });
          assert.strictEqual(res.accepted, ok, label);
          if (!ok)
            assert.sameMembers(codesOf(res), ["malformed-constraint"], label);
        }
      };
      c();
    };
    b();
  };
  a();
};
