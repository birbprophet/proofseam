import { assert, describe, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const SNAP_RENT = C.sha256Digest("mainnet-beta:rent-sysvar:slot-300000000");
const SNAP_BURN = C.sha256Digest("mainnet-beta:rent-burn:slot-300000000");
const SNAP_CLUSTER = C.sha256Digest("mainnet-beta:cluster-tag:slot-300000000");
const SNAP_ENABLED = C.sha256Digest("mainnet-beta:feature-flag:slot-300000000");
const ZERO_HASH: C.Sha256Digest = `sha256:${Str.repeat(64)("0")}`;

const RENT_FIXTURE: C.HostParameterFixture = {
  fixtureId: "fx_rent_exemption_mainnet",
  parameter: "rent.exemption_threshold",
  cluster: "mainnet-beta",
  slotOrBlock: 300_000_000,
  snapshotHash: SNAP_RENT,
  recordedValue: { kind: "number", value: "1.0" },
  sourceUrl: "rpc://mainnet-beta/SysvarRent111111111111111111111111111111111",
  maxAgeSlots: 1000,
};

const BURN_FIXTURE: C.HostParameterFixture = {
  fixtureId: "fx_rent_burn_mainnet",
  parameter: "rent.burn_percent",
  cluster: "mainnet-beta",
  slotOrBlock: 300_000_000,
  snapshotHash: SNAP_BURN,
  recordedValue: { kind: "number", value: "50" },
};

const CLUSTER_FIXTURE: C.HostParameterFixture = {
  fixtureId: "fx_cluster_name",
  parameter: "runtime.cluster",
  cluster: "mainnet-beta",
  slotOrBlock: 300_000_000,
  snapshotHash: SNAP_CLUSTER,
  recordedValue: { kind: "string", value: "mainnet-beta" },
};

const FEATURE_FIXTURE: C.HostParameterFixture = {
  fixtureId: "fx_feature_active",
  parameter: "feature.rent_v2",
  cluster: "mainnet-beta",
  slotOrBlock: 300_000_000,
  snapshotHash: SNAP_ENABLED,
  recordedValue: { kind: "boolean", value: true },
};

const SOLVENT_THEOREM: C.DischargingTheoremRecord = {
  theorem: "Next.Inv.solvent",
  premise: "Next.Inv",
  conclusion: "Solvent",
  verified: true,
  usesSorry: false,
  axioms: ["propext", "Classical.choice", "Quot.sound"],
  dependsOn: ["Next.Inv.core"],
  sourcePath: "lean/Invariants.lean",
};

const SOBER_THEOREM: C.DischargingTheoremRecord = {
  theorem: "Next.Inv.sober",
  premise: "Next.Inv",
  conclusion: "Sober",
  verified: true,
  usesSorry: false,
  axioms: ["propext"],
  dependsOn: ["Next.Inv.core"],
  sourcePath: "lean/Invariants.lean",
};

const BOOK_INV_THEOREM: C.DischargingTheoremRecord = {
  theorem: "Next.Inv.book_inv",
  premise: "Next.Inv",
  conclusion: "BookInv",
  verified: true,
  usesSorry: false,
  axioms: [],
  sourcePath: "lean/Invariants.lean",
};

const CORE_INV_THEOREM: C.DischargingTheoremRecord = {
  theorem: "Next.Inv.core",
  premise: "Next.Inv",
  conclusion: "CoreInv",
  verified: true,
  usesSorry: false,
  axioms: ["propext"],
};

const VALID_THEOREM: C.RefinementTheoremEntry = {
  theorem: "OptionHouse.lowered_agrees_dispatch",
  sourcePath: "lean/Refinement.lean",
  hostPremises: [
    {
      premiseId: "rent_min",
      parameter: "rent.exemption_threshold",
      constraint: { kind: "gte", bound: "1.0" },
      assumedExpression: "rent.exemption_threshold >= 1.0",
      witnessFixtureId: "fx_rent_exemption_mainnet",
    },
    {
      premiseId: "rent_burn_exact",
      parameter: "rent.burn_percent",
      constraint: { kind: "eq", expected: { kind: "number", value: "100/2" } },
      assumedExpression: "rent.burn_percent == 50",
      witnessFixtureId: "fx_rent_burn_mainnet",
    },
    {
      premiseId: "cluster_allowed",
      parameter: "runtime.cluster",
      constraint: {
        kind: "one-of",
        values: [
          { kind: "string", value: "mainnet-beta" },
          { kind: "string", value: "devnet" },
        ],
      },
      assumedExpression: "runtime.cluster in {mainnet-beta, devnet}",
      witnessFixtureId: "fx_cluster_name",
    },
    {
      premiseId: "feature_on",
      parameter: "feature.rent_v2",
      constraint: { kind: "eq", expected: { kind: "boolean", value: true } },
      assumedExpression: "feature.rent_v2 == true",
      witnessFixtureId: "fx_feature_active",
    },
  ],
  assumedHostConstants: [
    "rent.exemption_threshold",
    "rent.burn_percent",
    "runtime.cluster",
    "feature.rent_v2",
  ],
  completenessPremises: [
    {
      premiseId: "solvent",
      predicate: "Solvent",
      topLevelInvariant: "Next.Inv",
      dischargingTheorem: "Next.Inv.solvent",
    },
    {
      premiseId: "sober",
      predicate: "Sober",
      topLevelInvariant: "Next.Inv",
      dischargingTheorem: "Next.Inv.sober",
    },
    {
      premiseId: "book_inv",
      predicate: "BookInv",
      topLevelInvariant: "Next.Inv",
      dischargingTheorem: "Next.Inv.book_inv",
    },
  ],
  target: {
    expectedLoweredVar: "t",
    abstractVar: "u",
    observedLhs: {
      stateRole: "lowered",
      stateVar: "t",
      phase: "after",
      expression: "view t after",
    },
    observedRhs: {
      stateRole: "abstract",
      stateVar: "u",
      phase: "after",
      expression: "dispatch u after",
    },
    conclusionSignature: "view t after = dispatch u after",
  },
};

const VALID_INPUT: C.HostPremiseWitnessInput = {
  schemaVersion: C.HOST_PREMISE_WITNESS_SCHEMA_VERSION,
  seamId: "optionhouse-refinement-seam",
  referenceSlot: 300_000_500,
  maxFixtureAgeSlots: 1000,
  fixtures: [RENT_FIXTURE, BURN_FIXTURE, CLUSTER_FIXTURE, FEATURE_FIXTURE],
  theoremCatalog: [
    SOLVENT_THEOREM,
    SOBER_THEOREM,
    BOOK_INV_THEOREM,
    CORE_INV_THEOREM,
  ],
  theorems: [VALID_THEOREM],
};

const codesOf = (v: C.HostPremiseWitnessVerdict): Array<string> => [
  ...Arr.dedupe(Arr.map(v.violations, (f) => f.code)),
];

const rotate = <A>(xs: ReadonlyArray<A>, shift: number): Array<A> => {
  if (xs.length === 0) return [];
  const k = shift % xs.length;
  return [...xs.slice(k), ...xs.slice(0, k)];
};

describe("HostPremiseWitnessSeam", () => {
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

        const cases = [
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

        const verdict = yield* exhaustive({
          axes: { kind: cases },
          prop: ({ kind }) =>
            Effect.sync(() => {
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
              let expected: ReadonlyArray<C.HostPremiseWitnessViolationCode> =
                [];
              const setPremise = (
                p: C.HostPremiseDeclaration,
                fx?: C.HostParameterFixture
              ): void => {
                input = {
                  ...input,
                  fixtures:
                    fx === undefined ? input.fixtures : [fx, CLUSTER_FIXTURE],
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
                    assumedExpression:
                      "rent.exemption_threshold == 1.00000000000000000001",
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
                    assumedExpression:
                      "rent.exemption_threshold >= 1.00000000000000000001",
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
                    assumedExpression:
                      "rent.exemption_threshold >= 1.00000000000000000002",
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
                    assumedExpression:
                      "rent.exemption_threshold > 1.00000000000000000001",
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
                    assumedExpression:
                      "rent.exemption_threshold <= 1.00000000000000000001",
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
                    assumedExpression:
                      "rent.exemption_threshold < 1.00000000000000000002",
                    witnessFixtureId: "fx_rent_exemption_mainnet",
                  });
                  break;
                case "ltFail":
                  setPremise({
                    premiseId: "p1",
                    parameter: "rent.exemption_threshold",
                    constraint: { kind: "lt", bound: "1.00000000000000000001" },
                    assumedExpression:
                      "rent.exemption_threshold < 1.00000000000000000001",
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

  it.effect(
    "fails closed on vacuous, duplicate, unknown, prototype-pollution, and malformed inputs",
    () =>
      Effect.sync(() => {
        const emptyThm = C.evaluateHostPremiseWitnessSeam({
          ...VALID_INPUT,
          theorems: [],
        });
        assert.isFalse(emptyThm.accepted);
        assert.sameMembers(codesOf(emptyThm), ["empty-theorems"]);

        const emptyFix = C.evaluateHostPremiseWitnessSeam({
          ...VALID_INPUT,
          fixtures: [],
        });
        assert.isFalse(emptyFix.accepted);
        assert.include(codesOf(emptyFix), "empty-fixtures");

        const emptyCat = C.evaluateHostPremiseWitnessSeam({
          ...VALID_INPUT,
          theoremCatalog: [],
        });
        assert.isFalse(emptyCat.accepted);
        assert.include(codesOf(emptyCat), "empty-theorem-catalog");

        const dupFix = C.evaluateHostPremiseWitnessSeam({
          ...VALID_INPUT,
          fixtures: [
            RENT_FIXTURE,
            RENT_FIXTURE,
            BURN_FIXTURE,
            CLUSTER_FIXTURE,
            FEATURE_FIXTURE,
          ],
        });
        assert.sameMembers(codesOf(dupFix), [
          "duplicate-fixture",
          "host-constant-unwitnessed",
        ]);

        const dupCat = C.evaluateHostPremiseWitnessSeam({
          ...VALID_INPUT,
          theoremCatalog: [
            SOLVENT_THEOREM,
            SOLVENT_THEOREM,
            SOBER_THEOREM,
            BOOK_INV_THEOREM,
            CORE_INV_THEOREM,
          ],
        });
        assert.sameMembers(codesOf(dupCat), ["duplicate-theorem"]);

        const dupThm = C.evaluateHostPremiseWitnessSeam({
          ...VALID_INPUT,
          theorems: [VALID_THEOREM, VALID_THEOREM],
        });
        assert.sameMembers(codesOf(dupThm), ["duplicate-theorem"]);

        const firstHp = VALID_THEOREM.hostPremises[0];
        assert.isDefined(firstHp);
        const dupHp = C.evaluateHostPremiseWitnessSeam({
          ...VALID_INPUT,
          theorems: [
            {
              ...VALID_THEOREM,
              hostPremises: [
                firstHp,
                firstHp,
                ...VALID_THEOREM.hostPremises.slice(1),
              ],
            },
          ],
        });
        assert.sameMembers(codesOf(dupHp), [
          "duplicate-host-premise",
          "host-constant-unwitnessed",
        ]);

        const firstCp = VALID_THEOREM.completenessPremises[0];
        assert.isDefined(firstCp);
        const dupCp = C.evaluateHostPremiseWitnessSeam({
          ...VALID_INPUT,
          theorems: [
            {
              ...VALID_THEOREM,
              completenessPremises: [
                firstCp,
                firstCp,
                ...VALID_THEOREM.completenessPremises.slice(1),
              ],
            },
          ],
        });
        assert.sameMembers(codesOf(dupCp), ["duplicate-completeness-premise"]);

        const rawValid = JSON.stringify(VALID_INPUT);
        const badJsonCases = [
          `{"extra":true,${Str.slice(1)(rawValid)}`,
          `{"__proto__":{"polluted":true},${Str.slice(1)(rawValid)}`,
          `{"constructor":{"x":1},${Str.slice(1)(rawValid)}`,
          `{"prototype":{"x":1},${Str.slice(1)(rawValid)}`,
          `{"seamId":"dup",${Str.slice(1)(rawValid)}`,
          `{"referenceSlot":-0,${Str.slice(1)(rawValid)}`,
          JSON.stringify({
            ...VALID_INPUT,
            fixtures: [
              {
                ...RENT_FIXTURE,
                recordedValue: { kind: "number", value: "-0.0" },
              },
              BURN_FIXTURE,
              CLUSTER_FIXTURE,
              FEATURE_FIXTURE,
            ],
          }),
          JSON.stringify({
            ...VALID_INPUT,
            fixtures: [
              {
                ...RENT_FIXTURE,
                recordedValue: { kind: "number", value: "NaN" },
              },
              BURN_FIXTURE,
              CLUSTER_FIXTURE,
              FEATURE_FIXTURE,
            ],
          }),
          JSON.stringify({
            ...VALID_INPUT,
            fixtures: [
              {
                ...RENT_FIXTURE,
                recordedValue: { kind: "number", value: "1/0" },
              },
              BURN_FIXTURE,
              CLUSTER_FIXTURE,
              FEATURE_FIXTURE,
            ],
          }),
          JSON.stringify({
            ...VALID_INPUT,
            theorems: [{ ...VALID_THEOREM, sourcePath: "../escape.lean" }],
          }),
          JSON.stringify({
            ...VALID_INPUT,
            theorems: [
              {
                ...VALID_THEOREM,
                theorem: Str.repeat(C.MAX_HOST_PREMISE_SYMBOL_LENGTH + 1)("x"),
              },
            ],
          }),
          JSON.stringify({
            ...VALID_INPUT,
            fixtures: Arr.makeBy(C.MAX_HOST_PREMISE_RAW_ITEMS + 1, (i) => ({
              ...RENT_FIXTURE,
              fixtureId: `fx_${String(i)}`,
            })),
          }),
        ];

        for (const raw of badJsonCases) {
          const dec = C.decodeHostPremiseWitnessInputJson(raw);
          assert.isTrue(Result.isFailure(dec), raw);
          const v = C.evaluateHostPremiseWitnessSeamJson(raw);
          assert.isFalse(v.accepted, raw);
          assert.sameMembers(codesOf(v), ["invalid-input"], raw);
          assert.isNull(v.inputDigest, raw);
        }

        const nestedProto =
          '{"schemaVersion":"host-premise-witness-seam/1","seamId":"s","fixtures":[{"__proto__":{"a":1}}],"theoremCatalog":[],"theorems":[]}';
        const nestedRes = C.evaluateHostPremiseWitnessSeamJson(nestedProto);
        assert.isFalse(nestedRes.accepted);
        assert.include(
          nestedRes.violations[0]?.message ?? "",
          "forbidden prototype-pollution key"
        );
        assert.include(nestedRes.violations[0]?.message ?? "", "__proto__");

        const forgedVerdict = S.decodeResult(C.HostPremiseWitnessVerdict)({
          ...C.evaluateHostPremiseWitnessSeam(VALID_INPUT),
          accepted: true,
          violations: [
            {
              code: "empty-theorems",
              theorem: "<input>",
              subject: "theorems",
              message: "forged violation",
            },
          ],
        });
        assert.isTrue(Result.isFailure(forgedVerdict));

        const refused = C.refuseHostPremiseWitness("   ");
        assert.isFalse(refused.accepted);
        assert.sameMembers(codesOf(refused), ["invalid-input"]);
        assert.strictEqual(refused.seamId, "<input>");
        assert.strictEqual(
          refused.violations[0]?.message,
          "Host premise witness input was refused"
        );
      })
  );

  it.effect(
    "enforces R1 soundness hardening for target grammar, Lean declarations, transitive closure, premises, freshness, duplicate sources, and canonical invalid digests",
    () =>
      Effect.sync(() => {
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
                Str.includes("not found outside comments and strings")(
                  v.message
                )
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
        assert.strictEqual(
          dupSourcesAB.verdictDigest,
          dupSourcesBA.verdictDigest
        );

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

        const quoteCases = [
          [
            "doubleSpaceStringRejected",
            "a b",
            {
              kind: "eq" as const,
              expected: { kind: "string" as const, value: "a b" },
            },
            'runtime.cluster == "a  b"',
            false,
          ],
          [
            "adjacentQuotedLiteralsRejected",
            'a" "b',
            {
              kind: "eq" as const,
              expected: { kind: "string" as const, value: 'a" "b' },
            },
            'runtime.cluster == "a" "b"',
            false,
          ],
          [
            "singleSpaceStringAccepted",
            "a b",
            {
              kind: "eq" as const,
              expected: { kind: "string" as const, value: "a b" },
            },
            'runtime.cluster == "a b"',
            true,
          ],
          [
            "escapedQuotesStringAccepted",
            'a" "b',
            {
              kind: "eq" as const,
              expected: { kind: "string" as const, value: 'a" "b' },
            },
            'runtime.cluster == "a\\" \\"b"',
            true,
          ],
          [
            "parenWrappedDoubleSpaceRejected",
            "a b",
            {
              kind: "eq" as const,
              expected: { kind: "string" as const, value: "a b" },
            },
            'runtime.cluster == ("a  b")',
            false,
          ],
          [
            "escapedTabStringAccepted",
            "a\tb",
            {
              kind: "eq" as const,
              expected: { kind: "string" as const, value: "a\tb" },
            },
            'runtime.cluster == "a\\tb"',
            true,
          ],
          [
            "invalidEscapeRejected",
            "a\\z",
            {
              kind: "eq" as const,
              expected: { kind: "string" as const, value: "a\\z" },
            },
            'runtime.cluster == "a\\z"',
            false,
          ],
          [
            "oneOfDoubleSpaceRejected",
            "a b",
            {
              kind: "one-of" as const,
              values: [
                { kind: "string" as const, value: "a b" },
                { kind: "string" as const, value: "c" },
              ],
            },
            'runtime.cluster in {"a  b", "c"}',
            false,
          ],
          [
            "oneOfAdjacentQuotedRejected",
            'a" "b',
            {
              kind: "one-of" as const,
              values: [
                { kind: "string" as const, value: 'a" "b' },
                { kind: "string" as const, value: "c" },
              ],
            },
            'runtime.cluster in {"a" "b", "c"}',
            false,
          ],
          [
            "quotedParensAccepted",
            "a) (b",
            {
              kind: "eq" as const,
              expected: { kind: "string" as const, value: "a) (b" },
            },
            'runtime.cluster == ("a) (b")',
            true,
          ],
          [
            "outerParensWithQuotedStringAccepted",
            "a b",
            {
              kind: "eq" as const,
              expected: { kind: "string" as const, value: "a b" },
            },
            '(runtime.cluster == "a b")',
            true,
          ],
          [
            "escapedBackslashBeforeCloseAccepted",
            "a\\",
            {
              kind: "eq" as const,
              expected: { kind: "string" as const, value: "a\\" },
            },
            'runtime.cluster == "a\\\\"',
            true,
          ],
        ] as const;

        for (const [
          label,
          recorded,
          constraint,
          assumedExpression,
          ok,
        ] of quoteCases) {
          const res = C.evaluateHostPremiseWitnessSeam({
            ...VALID_INPUT,
            fixtures: [
              ...VALID_INPUT.fixtures,
              {
                ...CLUSTER_FIXTURE,
                fixtureId: "fx_quote_case",
                recordedValue: { kind: "string", value: recorded },
              },
            ],
            theorems: [
              {
                theorem: VALID_THEOREM.theorem,
                hostPremises: [
                  {
                    premiseId: "p_quote",
                    parameter: "runtime.cluster",
                    constraint,
                    assumedExpression,
                    witnessFixtureId: "fx_quote_case",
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

        const { referenceSlot: _omitRef, ...noRefGlobal } = VALID_INPUT;
        const missingRefGlobal = C.evaluateHostPremiseWitnessSeam(noRefGlobal);
        assert.isFalse(missingRefGlobal.accepted);
        assert.sameMembers(codesOf(missingRefGlobal), ["host-fixture-stale"]);

        const {
          referenceSlot: _omitRef2,
          maxFixtureAgeSlots: _omitGlobal,
          ...noRefPerFixture
        } = VALID_INPUT;
        const missingRefPerFixture =
          C.evaluateHostPremiseWitnessSeam(noRefPerFixture);
        assert.isFalse(missingRefPerFixture.accepted);
        assert.sameMembers(codesOf(missingRefPerFixture), [
          "host-fixture-stale",
        ]);

        const badA = { ...RENT_FIXTURE, snapshotHash: "not-a-hash" };
        const badB = { ...BURN_FIXTURE, slotOrBlock: -1 };
        const inv1 = C.evaluateHostPremiseWitnessSeam({
          ...VALID_INPUT,
          fixtures: [badA, badB],
        });
        const inv2 = C.evaluateHostPremiseWitnessSeam({
          ...VALID_INPUT,
          fixtures: [badB, badA],
        });
        assert.isFalse(inv1.accepted);
        assert.sameMembers(codesOf(inv1), ["invalid-input"]);
        assert.strictEqual(inv1.verdictDigest, inv2.verdictDigest);
        assert.include(inv1.violations[0]?.message ?? "", "[*]");

        const rawBad1 =
          '{"schemaVersion":"host-premise-witness-seam/1","seamId":"s","fixtures":[{"__proto__":{"a":1}},{"slotOrBlock":-0}],"theoremCatalog":[],"theorems":[]}';
        const rawBad2 =
          '{"schemaVersion":"host-premise-witness-seam/1","seamId":"s","fixtures":[{"slotOrBlock":-0},{"__proto__":{"a":1}}],"theoremCatalog":[],"theorems":[]}';
        const g1 = C.evaluateHostPremiseWitnessSeamJson(rawBad1);
        const g2 = C.evaluateHostPremiseWitnessSeamJson(rawBad2);
        assert.isFalse(g1.accepted);
        assert.strictEqual(g1.verdictDigest, g2.verdictDigest);
      })
  );
});
