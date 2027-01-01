import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Str from "effect/String";

const SNAP_RENT = C.sha256Digest("mainnet-beta:rent-sysvar:slot-300000000");
const SNAP_BURN = C.sha256Digest("mainnet-beta:rent-burn:slot-300000000");
const SNAP_CLUSTER = C.sha256Digest("mainnet-beta:cluster-tag:slot-300000000");
const SNAP_ENABLED = C.sha256Digest("mainnet-beta:feature-flag:slot-300000000");
export const ZERO_HASH: C.Sha256Digest = `sha256:${Str.repeat(64)("0")}`;

export const RENT_FIXTURE: C.HostParameterFixture = {
  fixtureId: "fx_rent_exemption_mainnet",
  parameter: "rent.exemption_threshold",
  cluster: "mainnet-beta",
  slotOrBlock: 300_000_000,
  snapshotHash: SNAP_RENT,
  recordedValue: { kind: "number", value: "1.0" },
  sourceUrl: "rpc://mainnet-beta/SysvarRent111111111111111111111111111111111",
  maxAgeSlots: 1000,
};

export const BURN_FIXTURE: C.HostParameterFixture = {
  fixtureId: "fx_rent_burn_mainnet",
  parameter: "rent.burn_percent",
  cluster: "mainnet-beta",
  slotOrBlock: 300_000_000,
  snapshotHash: SNAP_BURN,
  recordedValue: { kind: "number", value: "50" },
};

export const CLUSTER_FIXTURE: C.HostParameterFixture = {
  fixtureId: "fx_cluster_name",
  parameter: "runtime.cluster",
  cluster: "mainnet-beta",
  slotOrBlock: 300_000_000,
  snapshotHash: SNAP_CLUSTER,
  recordedValue: { kind: "string", value: "mainnet-beta" },
};

export const FEATURE_FIXTURE: C.HostParameterFixture = {
  fixtureId: "fx_feature_active",
  parameter: "feature.rent_v2",
  cluster: "mainnet-beta",
  slotOrBlock: 300_000_000,
  snapshotHash: SNAP_ENABLED,
  recordedValue: { kind: "boolean", value: true },
};

export const SOLVENT_THEOREM: C.DischargingTheoremRecord = {
  theorem: "Next.Inv.solvent",
  premise: "Next.Inv",
  conclusion: "Solvent",
  verified: true,
  usesSorry: false,
  axioms: ["propext", "Classical.choice", "Quot.sound"],
  dependsOn: ["Next.Inv.core"],
  sourcePath: "lean/Invariants.lean",
};

export const SOBER_THEOREM: C.DischargingTheoremRecord = {
  theorem: "Next.Inv.sober",
  premise: "Next.Inv",
  conclusion: "Sober",
  verified: true,
  usesSorry: false,
  axioms: ["propext"],
  dependsOn: ["Next.Inv.core"],
  sourcePath: "lean/Invariants.lean",
};

export const BOOK_INV_THEOREM: C.DischargingTheoremRecord = {
  theorem: "Next.Inv.book_inv",
  premise: "Next.Inv",
  conclusion: "BookInv",
  verified: true,
  usesSorry: false,
  axioms: [],
  sourcePath: "lean/Invariants.lean",
};

export const CORE_INV_THEOREM: C.DischargingTheoremRecord = {
  theorem: "Next.Inv.core",
  premise: "Next.Inv",
  conclusion: "CoreInv",
  verified: true,
  usesSorry: false,
  axioms: ["propext"],
};

export const VALID_THEOREM: C.RefinementTheoremEntry = {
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

export const VALID_INPUT: C.HostPremiseWitnessInput = {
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

export const codesOf = (v: C.HostPremiseWitnessVerdict): Array<string> => [
  ...Arr.dedupe(Arr.map(v.violations, (f) => f.code)),
];

const rotate = <A>(xs: ReadonlyArray<A>, shift: number): Array<A> => {
  if (xs.length === 0) return [];
  const k = shift % xs.length;
  return [...xs.slice(k), ...xs.slice(0, k)];
};

export const hostPremiseOps = { rotate };
