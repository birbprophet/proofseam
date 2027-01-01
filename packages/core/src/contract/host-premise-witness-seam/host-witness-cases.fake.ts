import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";

import {
  CLUSTER_FIXTURE,
  codesOf,
  RENT_FIXTURE,
  VALID_INPUT,
  VALID_THEOREM,
  ZERO_HASH,
} from "./fixtures.fake.ts";

export const HOST_WITNESS_CASES = [
  "eqPass",
  "eqFail",
  "gtePass",
  "gteFail",
  "gtPass",
  "gtFail",
  "ltePass",
  "lteFail",
  "ltPass",
  "ltFail",
  "rangeInclusivePass",
  "rangeExclusiveFail",
  "rangeBigIntPrecisionFail",
  "oneOfPass",
  "oneOfFail",
  "malformedRangeOrder",
  "malformedRangeDegenerate",
  "malformedOneOfDup",
  "missingWitnessId",
  "unknownFixtureId",
  "parameterMismatch",
  "typeMismatchNumeric",
  "typeMismatchEq",
  "typeMismatchOneOf",
  "unhashedZeroFixture",
  "staleFixturePerFixture",
  "staleFixtureGlobal",
  "futureFixture",
  "unwitnessedConstant",
] as const;

type HostWitnessCaseKind = (typeof HOST_WITNESS_CASES)[number];

export const assertHostWitnessCase = (kind: HostWitnessCaseKind): void => {
  const baseTheoremWithoutConstants: C.RefinementTheoremEntry = {
    theorem: VALID_THEOREM.theorem,
    ...(VALID_THEOREM.sourcePath === undefined
      ? {}
      : { sourcePath: VALID_THEOREM.sourcePath }),
    hostPremises: [
      {
        premiseId: "p1",
        parameter: "rent.exemption_threshold",
        constraint: { kind: "gte", bound: "1" },
        assumedExpression: "rent.exemption_threshold >= 1",
        witnessFixtureId: "fx_rent_exemption_mainnet",
      },
    ],
    completenessPremises: VALID_THEOREM.completenessPremises,
    ...(VALID_THEOREM.target === undefined
      ? {}
      : { target: VALID_THEOREM.target }),
  };
  let input: C.HostPremiseWitnessInput = {
    ...VALID_INPUT,
    fixtures: [
      {
        ...RENT_FIXTURE,
        recordedValue: {
          kind: "number",
          value: "100000000000000000001/100000000000000000000",
        },
      },
      CLUSTER_FIXTURE,
    ],
    theorems: [baseTheoremWithoutConstants],
  };
  let expected: ReadonlyArray<C.HostPremiseWitnessViolationCode> = [];
  const setPremise = (
    p: C.HostPremiseDeclaration,
    fx?: C.HostParameterFixture
  ): void => {
    input = {
      ...input,
      fixtures: fx === undefined ? input.fixtures : [fx, CLUSTER_FIXTURE],
      theorems: [
        {
          ...baseTheoremWithoutConstants,
          hostPremises: [p],
        },
      ],
    };
  };

  switch (kind) {
    case "eqPass":
      setPremise({
        premiseId: "p1",
        parameter: "rent.exemption_threshold",
        constraint: {
          kind: "eq",
          expected: {
            kind: "number",
            value: "1.00000000000000000001",
          },
        },
        assumedExpression: "rent.exemption_threshold == 1.00000000000000000001",
        witnessFixtureId: "fx_rent_exemption_mainnet",
      });
      break;
    case "eqFail":
      setPremise({
        premiseId: "p1",
        parameter: "rent.exemption_threshold",
        constraint: {
          kind: "eq",
          expected: { kind: "number", value: "1.0" },
        },
        assumedExpression: "rent.exemption_threshold == 1.0",
        witnessFixtureId: "fx_rent_exemption_mainnet",
      });
      expected = ["host-premise-unsatisfied"];
      break;
    case "gtePass":
      setPremise({
        premiseId: "p1",
        parameter: "rent.exemption_threshold",
        constraint: {
          kind: "gte",
          bound: "1.00000000000000000001",
        },
        assumedExpression: "rent.exemption_threshold >= 1.00000000000000000001",
        witnessFixtureId: "fx_rent_exemption_mainnet",
      });
      break;
    case "gteFail":
      setPremise({
        premiseId: "p1",
        parameter: "rent.exemption_threshold",
        constraint: {
          kind: "gte",
          bound: "1.00000000000000000002",
        },
        assumedExpression: "rent.exemption_threshold >= 1.00000000000000000002",
        witnessFixtureId: "fx_rent_exemption_mainnet",
      });
      expected = ["host-premise-unsatisfied"];
      break;
    case "gtPass":
      setPremise({
        premiseId: "p1",
        parameter: "rent.exemption_threshold",
        constraint: { kind: "gt", bound: "1" },
        assumedExpression: "rent.exemption_threshold > 1",
        witnessFixtureId: "fx_rent_exemption_mainnet",
      });
      break;
    case "gtFail":
      setPremise({
        premiseId: "p1",
        parameter: "rent.exemption_threshold",
        constraint: { kind: "gt", bound: "1.00000000000000000001" },
        assumedExpression: "rent.exemption_threshold > 1.00000000000000000001",
        witnessFixtureId: "fx_rent_exemption_mainnet",
      });
      expected = ["host-premise-unsatisfied"];
      break;
    case "ltePass":
      setPremise({
        premiseId: "p1",
        parameter: "rent.exemption_threshold",
        constraint: {
          kind: "lte",
          bound: "1.00000000000000000001",
        },
        assumedExpression: "rent.exemption_threshold <= 1.00000000000000000001",
        witnessFixtureId: "fx_rent_exemption_mainnet",
      });
      break;
    case "lteFail":
      setPremise({
        premiseId: "p1",
        parameter: "rent.exemption_threshold",
        constraint: { kind: "lte", bound: "1" },
        assumedExpression: "rent.exemption_threshold <= 1",
        witnessFixtureId: "fx_rent_exemption_mainnet",
      });
      expected = ["host-premise-unsatisfied"];
      break;
    case "ltPass":
      setPremise({
        premiseId: "p1",
        parameter: "rent.exemption_threshold",
        constraint: { kind: "lt", bound: "1.00000000000000000002" },
        assumedExpression: "rent.exemption_threshold < 1.00000000000000000002",
        witnessFixtureId: "fx_rent_exemption_mainnet",
      });
      break;
    case "ltFail":
      setPremise({
        premiseId: "p1",
        parameter: "rent.exemption_threshold",
        constraint: { kind: "lt", bound: "1.00000000000000000001" },
        assumedExpression: "rent.exemption_threshold < 1.00000000000000000001",
        witnessFixtureId: "fx_rent_exemption_mainnet",
      });
      expected = ["host-premise-unsatisfied"];
      break;
    case "rangeInclusivePass":
      setPremise({
        premiseId: "p1",
        parameter: "rent.exemption_threshold",
        constraint: {
          kind: "range",
          min: "1",
          max: "1.00000000000000000001",
          minInclusive: false,
          maxInclusive: true,
        },
        assumedExpression:
          "1 < rent.exemption_threshold <= 1.00000000000000000001",
        witnessFixtureId: "fx_rent_exemption_mainnet",
      });
      break;
    case "rangeExclusiveFail":
      setPremise({
        premiseId: "p1",
        parameter: "rent.exemption_threshold",
        constraint: {
          kind: "range",
          min: "1",
          max: "1.00000000000000000001",
          minInclusive: false,
          maxInclusive: false,
        },
        assumedExpression:
          "1 < rent.exemption_threshold < 1.00000000000000000001",
        witnessFixtureId: "fx_rent_exemption_mainnet",
      });
      expected = ["host-premise-unsatisfied"];
      break;
    case "rangeBigIntPrecisionFail":
      setPremise({
        premiseId: "p1",
        parameter: "rent.exemption_threshold",
        constraint: {
          kind: "range",
          min: "1.0",
          max: "1.0",
          minInclusive: true,
          maxInclusive: true,
        },
        assumedExpression: "rent.exemption_threshold in [1.0, 1.0]",
        witnessFixtureId: "fx_rent_exemption_mainnet",
      });
      expected = ["host-premise-unsatisfied"];
      break;
    case "oneOfPass":
      setPremise({
        premiseId: "p1",
        parameter: "rent.exemption_threshold",
        constraint: {
          kind: "one-of",
          values: [
            { kind: "number", value: "1.00000000000000000001" },
            { kind: "number", value: "2.0" },
          ],
        },
        assumedExpression:
          "rent.exemption_threshold in {1.00000000000000000001, 2.0}",
        witnessFixtureId: "fx_rent_exemption_mainnet",
      });
      break;
    case "oneOfFail":
      setPremise({
        premiseId: "p1",
        parameter: "rent.exemption_threshold",
        constraint: {
          kind: "one-of",
          values: [
            { kind: "number", value: "1.0" },
            { kind: "number", value: "2.0" },
          ],
        },
        assumedExpression: "rent.exemption_threshold in {1.0, 2.0}",
        witnessFixtureId: "fx_rent_exemption_mainnet",
      });
      expected = ["host-premise-unsatisfied"];
      break;
    case "malformedRangeOrder":
      setPremise({
        premiseId: "p1",
        parameter: "rent.exemption_threshold",
        constraint: {
          kind: "range",
          min: "3.0",
          max: "2.0",
          minInclusive: true,
          maxInclusive: true,
        },
        assumedExpression: "rent.exemption_threshold in [3, 2]",
        witnessFixtureId: "fx_rent_exemption_mainnet",
      });
      expected = ["malformed-constraint"];
      break;
    case "malformedRangeDegenerate":
      setPremise({
        premiseId: "p1",
        parameter: "rent.exemption_threshold",
        constraint: {
          kind: "range",
          min: "2.0",
          max: "2.0",
          minInclusive: true,
          maxInclusive: false,
        },
        assumedExpression: "rent.exemption_threshold in [2, 2)",
        witnessFixtureId: "fx_rent_exemption_mainnet",
      });
      expected = ["malformed-constraint"];
      break;
    case "malformedOneOfDup":
      setPremise({
        premiseId: "p1",
        parameter: "rent.exemption_threshold",
        constraint: {
          kind: "one-of",
          values: [
            { kind: "number", value: "1.0" },
            { kind: "number", value: "2/2" },
          ],
        },
        assumedExpression: "rent.exemption_threshold in {1.0, 2/2}",
        witnessFixtureId: "fx_rent_exemption_mainnet",
      });
      expected = ["malformed-constraint"];
      break;
    case "missingWitnessId":
      setPremise({
        premiseId: "p1",
        parameter: "rent.exemption_threshold",
        constraint: { kind: "gte", bound: "1.0" },
        assumedExpression: "rent.exemption_threshold >= 1.0",
      });
      expected = ["host-premise-missing-witness"];
      break;
    case "unknownFixtureId":
      setPremise({
        premiseId: "p1",
        parameter: "rent.exemption_threshold",
        constraint: { kind: "gte", bound: "1.0" },
        assumedExpression: "rent.exemption_threshold >= 1.0",
        witnessFixtureId: "fx_does_not_exist",
      });
      expected = ["host-premise-missing-witness"];
      break;
    case "parameterMismatch":
      setPremise({
        premiseId: "p1",
        parameter: "rent.burn_percent",
        constraint: { kind: "gte", bound: "1.0" },
        assumedExpression: "rent.burn_percent >= 1.0",
        witnessFixtureId: "fx_rent_exemption_mainnet",
      });
      expected = ["host-premise-parameter-mismatch"];
      break;
    case "typeMismatchNumeric":
      setPremise({
        premiseId: "p1",
        parameter: "runtime.cluster",
        constraint: { kind: "gte", bound: "1.0" },
        assumedExpression: "runtime.cluster >= 1.0",
        witnessFixtureId: "fx_cluster_name",
      });
      expected = ["host-premise-type-mismatch"];
      break;
    case "typeMismatchEq":
      setPremise({
        premiseId: "p1",
        parameter: "runtime.cluster",
        constraint: {
          kind: "eq",
          expected: { kind: "number", value: "1" },
        },
        assumedExpression: "runtime.cluster == 1",
        witnessFixtureId: "fx_cluster_name",
      });
      expected = ["host-premise-type-mismatch"];
      break;
    case "typeMismatchOneOf":
      setPremise({
        premiseId: "p1",
        parameter: "runtime.cluster",
        constraint: {
          kind: "one-of",
          values: [{ kind: "boolean", value: true }],
        },
        assumedExpression: "runtime.cluster in {true}",
        witnessFixtureId: "fx_cluster_name",
      });
      expected = ["host-premise-type-mismatch"];
      break;
    case "unhashedZeroFixture":
      setPremise(
        {
          premiseId: "p1",
          parameter: "rent.exemption_threshold",
          constraint: { kind: "gte", bound: "1.0" },
          assumedExpression: "rent.exemption_threshold >= 1.0",
          witnessFixtureId: "fx_rent_exemption_mainnet",
        },
        { ...RENT_FIXTURE, snapshotHash: ZERO_HASH }
      );
      expected = ["host-fixture-unhashed"];
      break;
    case "staleFixturePerFixture":
      input = { ...input, referenceSlot: 300_000_500 };
      setPremise(
        {
          premiseId: "p1",
          parameter: "rent.exemption_threshold",
          constraint: { kind: "gte", bound: "1.0" },
          assumedExpression: "rent.exemption_threshold >= 1.0",
          witnessFixtureId: "fx_rent_exemption_mainnet",
        },
        { ...RENT_FIXTURE, maxAgeSlots: 100 }
      );
      expected = ["host-fixture-stale"];
      break;
    case "staleFixtureGlobal": {
      input = {
        ...input,
        referenceSlot: 300_005_000,
        maxFixtureAgeSlots: 500,
      };
      const { maxAgeSlots: _omit, ...rentNoMax } = RENT_FIXTURE;
      setPremise(
        {
          premiseId: "p1",
          parameter: "rent.exemption_threshold",
          constraint: { kind: "gte", bound: "1.0" },
          assumedExpression: "rent.exemption_threshold >= 1.0",
          witnessFixtureId: "fx_rent_exemption_mainnet",
        },
        rentNoMax
      );
      expected = ["host-fixture-stale"];
      break;
    }
    case "futureFixture":
      input = { ...input, referenceSlot: 299_999_999 };
      setPremise(
        {
          premiseId: "p1",
          parameter: "rent.exemption_threshold",
          constraint: { kind: "gte", bound: "1.0" },
          assumedExpression: "rent.exemption_threshold >= 1.0",
          witnessFixtureId: "fx_rent_exemption_mainnet",
        },
        RENT_FIXTURE
      );
      expected = ["host-fixture-stale"];
      break;
    case "unwitnessedConstant": {
      const first = input.theorems[0];
      if (first !== undefined) {
        input = {
          ...input,
          theorems: [
            {
              ...first,
              assumedHostConstants: [
                "rent.exemption_threshold",
                "clock.epoch_warmup",
              ],
            },
          ],
        };
      }
      expected = ["host-constant-unwitnessed"];
      break;
    }
  }
  const res = C.evaluateHostPremiseWitnessSeam(input);
  assert.strictEqual(res.accepted, expected.length === 0, kind);
  assert.sameMembers(codesOf(res), [...expected], kind);
  if (kind === "malformedOneOfDup") {
    assert.include(
      res.violations[0]?.message ?? "",
      "one-of constraint contains duplicate values"
    );
  }
};
