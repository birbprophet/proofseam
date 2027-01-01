import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as Rec from "effect/Record";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { putFile } from "../consumer-harness.fake.ts";

export const RENT_FIXTURE: C.HostParameterFixture = {
  fixtureId: "fx_rent_mainnet",
  parameter: "rent.exemption_threshold",
  cluster: "mainnet-beta",
  slotOrBlock: 300_000_000,
  snapshotHash: C.sha256Digest("mainnet-beta:rent:300000000"),
  recordedValue: { kind: "number", value: "1.0" },
};

const SOLVENT_THEOREM: C.DischargingTheoremRecord = {
  theorem: "Next.Inv.solvent",
  premise: "Next.Inv",
  conclusion: "Solvent",
  verified: true,
  usesSorry: false,
  axioms: ["propext"],
  sourcePath: "lean/Invariants.lean",
};

const BASE_RENT_PREMISE: C.HostPremiseDeclaration = {
  premiseId: "rent_min",
  parameter: "rent.exemption_threshold",
  constraint: { kind: "gte", bound: "1.0" },
  assumedExpression: "rent.exemption_threshold >= 1.0",
  witnessFixtureId: "fx_rent_mainnet",
};

const BASE_THEOREM: C.RefinementTheoremEntry = {
  theorem: "OptionHouse.lowered_agrees_dispatch",
  sourcePath: "lean/Refinement.lean",
  hostPremises: [BASE_RENT_PREMISE],
  assumedHostConstants: ["rent.exemption_threshold"],
  completenessPremises: [
    {
      premiseId: "solvent",
      predicate: "Solvent",
      topLevelInvariant: "Next.Inv",
      dischargingTheorem: "Next.Inv.solvent",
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
  seamId: "host-premise-cli-seam",
  fixtures: [RENT_FIXTURE],
  theoremCatalog: [SOLVENT_THEOREM],
  theorems: [BASE_THEOREM],
};

export const SOURCE_FILES = {
  "lean/Refinement.lean":
    "namespace OptionHouse\ntheorem lowered_agrees_dispatch : True := by trivial\nend OptionHouse\n",
  "lean/Invariants.lean": "theorem Next.Inv.solvent : True := by trivial\n",
} as const;

export const RAW_VALID = JSON.stringify(VALID_INPUT);

const RENT_FAILED: C.HostPremiseWitnessInput = {
  ...VALID_INPUT,
  theorems: [
    {
      ...BASE_THEOREM,
      hostPremises: [
        {
          ...BASE_RENT_PREMISE,
          constraint: { kind: "gte", bound: "2.0" },
          assumedExpression: "rent.exemption_threshold >= 2.0",
        },
      ],
    },
  ],
};

const MISSING_DISCHARGE: C.HostPremiseWitnessInput = {
  ...VALID_INPUT,
  theorems: [
    {
      ...BASE_THEOREM,
      completenessPremises: [
        {
          premiseId: "solvent",
          predicate: "Solvent",
          topLevelInvariant: "Next.Inv",
        },
      ],
    },
  ],
};

const WEAKENED_TARGET: C.HostPremiseWitnessInput = {
  ...VALID_INPUT,
  theorems: [
    {
      ...BASE_THEOREM,
      target: {
        expectedLoweredVar: "t",
        abstractVar: "u",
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
      },
    },
  ],
};

const CIRCULAR_DISCHARGE: C.HostPremiseWitnessInput = {
  ...VALID_INPUT,
  theoremCatalog: [{ ...SOLVENT_THEOREM, dependsOn: [BASE_THEOREM.theorem] }],
};

type InputFixture =
  | { readonly _tag: "text"; readonly raw: string }
  | { readonly _tag: "bytes"; readonly raw: Buffer }
  | { readonly _tag: "missing" }
  | { readonly _tag: "symlink" }
  | { readonly _tag: "symlinkAncestor" };

export type JsonCase = readonly [
  fixture: InputFixture,
  exitCode: number,
  codes: ReadonlyArray<C.HostPremiseWitnessViolationCode>,
];

export const JSON_CASES = {
  valid: [{ _tag: "text", raw: RAW_VALID }, 0, []],
  rentFailed: [
    { _tag: "text", raw: JSON.stringify(RENT_FAILED) },
    2,
    ["host-premise-unsatisfied", "host-constant-unwitnessed"],
  ],
  missingDischarge: [
    { _tag: "text", raw: JSON.stringify(MISSING_DISCHARGE) },
    2,
    ["completeness-discharge-missing"],
  ],
  circularDischarge: [
    { _tag: "text", raw: JSON.stringify(CIRCULAR_DISCHARGE) },
    2,
    ["completeness-discharge-circular"],
  ],
  weakenedTarget: [
    { _tag: "text", raw: JSON.stringify(WEAKENED_TARGET) },
    2,
    ["refinement-target-weakened", "refinement-target-tautological"],
  ],
  duplicateKey: [
    { _tag: "text", raw: `{"seamId":"dup",${Str.slice(1)(RAW_VALID)}` },
    2,
    ["invalid-input"],
  ],
  protoKey: [
    { _tag: "text", raw: `{"__proto__":{"x":1},${Str.slice(1)(RAW_VALID)}` },
    2,
    ["invalid-input"],
  ],
  unknownKey: [
    { _tag: "text", raw: `{"accepted":true,${Str.slice(1)(RAW_VALID)}` },
    2,
    ["invalid-input"],
  ],
  notJson: [{ _tag: "text", raw: "{" }, 2, ["invalid-input"]],
  invalidUtf8: [
    {
      _tag: "bytes",
      raw: Buffer.concat([Buffer.from(RAW_VALID), Buffer.from([0xff])]),
    },
    1,
    [],
  ],
  symlinkInput: [{ _tag: "symlink" }, 1, []],
  symlinkInputAncestor: [{ _tag: "symlinkAncestor" }, 1, []],
  missingFile: [{ _tag: "missing" }, 1, []],
} satisfies Readonly<Record<string, JsonCase>>;

export const JSON_CASE_NAMES = [
  "valid",
  "rentFailed",
  "missingDischarge",
  "circularDischarge",
  "weakenedTarget",
  "duplicateKey",
  "protoKey",
  "unknownKey",
  "notJson",
  "invalidUtf8",
  "symlinkInput",
  "symlinkInputAncestor",
  "missingFile",
] as const satisfies ReadonlyArray<keyof typeof JSON_CASES>;

export const ReportSchema = S.fromJsonString(
  S.Struct({
    gate: S.Literal("host-premise-witness"),
    ok: S.Boolean,
    verdict: S.NullOr(C.HostPremiseWitnessVerdict),
    error: S.NullOr(S.Struct({ code: S.String })),
  })
);

export const DISK_FAULTS = [
  "valid",
  "missingSource",
  "unwiredSymbol",
  "commentOnlySymbol",
  "stringOnlySymbol",
  "axiomDecl",
  "sorryDecl",
  "wrongNamespace",
  "unicodeSuffix",
  "symlinkSource",
  "symlinkSourceAncestor",
  "invalidUtf8Source",
  "symlinkCwd",
  "symlinkCwdAncestor",
  "malformedJson",
] as const;

type DiskFault = (typeof DISK_FAULTS)[number];

export const DISK_EXPECTED: Readonly<
  Record<
    DiskFault,
    readonly [number, ReadonlyArray<C.HostPremiseWitnessViolationCode>]
  >
> = {
  valid: [0, []],
  missingSource: [2, ["unresolved-source"]],
  unwiredSymbol: [2, ["unwired-theorem-symbol"]],
  commentOnlySymbol: [2, ["unwired-theorem-symbol"]],
  stringOnlySymbol: [2, ["unwired-theorem-symbol"]],
  axiomDecl: [2, ["unwired-theorem-symbol"]],
  sorryDecl: [2, ["completeness-discharge-sorry"]],
  wrongNamespace: [2, ["unwired-theorem-symbol"]],
  unicodeSuffix: [2, ["unwired-theorem-symbol"]],
  symlinkSource: [2, ["unresolved-source"]],
  symlinkSourceAncestor: [2, ["unresolved-source"]],
  invalidUtf8Source: [2, ["unresolved-source"]],
  symlinkCwd: [2, ["invalid-input"]],
  symlinkCwdAncestor: [2, ["invalid-input"]],
  malformedJson: [2, ["invalid-input"]],
};

const setupDiskFault = (
  work: string,
  realDir: string,
  fault: DiskFault
): string => {
  if (fault === "missingSource") {
    fs.rmSync(path.join(realDir, "lean/Refinement.lean"));
    return realDir;
  }
  if (fault === "unwiredSymbol") {
    putFile(realDir)(
      "lean/Refinement.lean",
      "theorem lowered_agrees_dispatch_v2 : True := by trivial\n"
    );
    return realDir;
  }
  if (fault === "commentOnlySymbol") {
    putFile(realDir)(
      "lean/Refinement.lean",
      "-- theorem lowered_agrees_dispatch\n"
    );
    return realDir;
  }
  if (fault === "stringOnlySymbol") {
    putFile(realDir)(
      "lean/Refinement.lean",
      'def s := "lowered_agrees_dispatch"\n'
    );
    return realDir;
  }
  if (fault === "axiomDecl") {
    putFile(realDir)(
      "lean/Refinement.lean",
      "namespace OptionHouse\naxiom lowered_agrees_dispatch : False\nend OptionHouse\n"
    );
    return realDir;
  }
  if (fault === "sorryDecl") {
    putFile(realDir)(
      "lean/Refinement.lean",
      "namespace OptionHouse\ntheorem lowered_agrees_dispatch : False := by sorry\nend OptionHouse\n"
    );
    return realDir;
  }
  if (fault === "wrongNamespace") {
    putFile(realDir)(
      "lean/Refinement.lean",
      "namespace Other\ntheorem lowered_agrees_dispatch : True := by trivial\nend Other\n"
    );
    return realDir;
  }
  if (fault === "unicodeSuffix") {
    putFile(realDir)(
      "lean/Refinement.lean",
      "namespace OptionHouse\ntheorem lowered_agrees_dispatchα : True := by trivial\nend OptionHouse\n"
    );
    return realDir;
  }
  if (fault === "symlinkSource") {
    const outside = path.join(work, "outside.lean");
    putFile(work)("outside.lean", SOURCE_FILES["lean/Refinement.lean"]);
    fs.rmSync(path.join(realDir, "lean/Refinement.lean"));
    fs.symlinkSync(outside, path.join(realDir, "lean/Refinement.lean"));
    return realDir;
  }
  if (fault === "symlinkSourceAncestor") {
    const outsideLean = path.join(work, "outside-lean");
    fs.mkdirSync(outsideLean, { recursive: true });
    for (const [rel, text] of Rec.toEntries(SOURCE_FILES)) {
      putFile(outsideLean)(path.basename(rel), text);
    }
    fs.rmSync(path.join(realDir, "lean"), { recursive: true, force: true });
    fs.symlinkSync(outsideLean, path.join(realDir, "lean"));
    return realDir;
  }
  if (fault === "invalidUtf8Source") {
    fs.writeFileSync(
      path.join(realDir, "lean/Refinement.lean"),
      Buffer.concat([
        Buffer.from(SOURCE_FILES["lean/Refinement.lean"]),
        Buffer.from([0xff]),
      ])
    );
    return realDir;
  }
  if (fault === "symlinkCwd") {
    const linkDir = path.join(work, "link");
    fs.symlinkSync(realDir, linkDir);
    return linkDir;
  }
  if (fault === "symlinkCwdAncestor") {
    const nestedBase = path.join(work, "nested-base");
    const nestedProj = path.join(nestedBase, "proj");
    fs.mkdirSync(nestedProj, { recursive: true });
    for (const [rel, text] of Rec.toEntries(SOURCE_FILES))
      putFile(nestedProj)(rel, text);
    const linkBase = path.join(work, "link-base");
    fs.symlinkSync(nestedBase, linkBase);
    return path.join(linkBase, "proj");
  }
  return realDir;
};

export const hostPremiseOps = { setupDiskFault };
