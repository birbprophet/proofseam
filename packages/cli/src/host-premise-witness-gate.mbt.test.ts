import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import * as PublicContract from "./contract.ts";
import { runCli } from "./index.ts";

const RENT_FIXTURE: C.HostParameterFixture = {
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

const VALID_INPUT: C.HostPremiseWitnessInput = {
  schemaVersion: C.HOST_PREMISE_WITNESS_SCHEMA_VERSION,
  seamId: "host-premise-cli-seam",
  fixtures: [RENT_FIXTURE],
  theoremCatalog: [SOLVENT_THEOREM],
  theorems: [BASE_THEOREM],
};

const SOURCE_FILES = {
  "lean/Refinement.lean":
    "namespace OptionHouse\ntheorem lowered_agrees_dispatch : True := by trivial\nend OptionHouse\n",
  "lean/Invariants.lean": "theorem Next.Inv.solvent : True := by trivial\n",
} as const;

const RAW_VALID = JSON.stringify(VALID_INPUT);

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
  theoremCatalog: [
    {
      ...SOLVENT_THEOREM,
      dependsOn: [BASE_THEOREM.theorem],
    },
  ],
};

type InputFixture =
  | { readonly _tag: "text"; readonly raw: string }
  | { readonly _tag: "bytes"; readonly raw: Buffer }
  | { readonly _tag: "missing" }
  | { readonly _tag: "symlink" }
  | { readonly _tag: "symlinkAncestor" };

type JsonCase = readonly [
  fixture: InputFixture,
  exitCode: number,
  codes: ReadonlyArray<C.HostPremiseWitnessViolationCode>,
];

const JSON_CASES = {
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

const JSON_CASE_NAMES = [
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

const ReportSchema = S.fromJsonString(
  S.Struct({
    gate: S.Literal("host-premise-witness"),
    ok: S.Boolean,
    verdict: S.NullOr(C.HostPremiseWitnessVerdict),
    error: S.NullOr(S.Struct({ code: S.String })),
  })
);

it.effect(
  "gates host premise witnesses fail-closed via CLI and enforces strict UTF-8 and unlinked inputs",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const realTarget = path.join(dir, "real-valid.json");
        putFile(dir)("real-valid.json", RAW_VALID);
        const realNested = path.join(dir, "real-nested");
        fs.mkdirSync(realNested, { recursive: true });
        putFile(realNested)("valid.json", RAW_VALID);
        const linkedParent = path.join(dir, "linked-parent");
        fs.symlinkSync(realNested, linkedParent);
        const verdict = yield* exhaustive({
          axes: {
            name: JSON_CASE_NAMES,
            form: ["positional", "--input"],
            json: [false, true],
          } as const,
          prop: ({ name, form, json }) =>
            Effect.gen(function* () {
              const [fixture, exitCode, codes]: JsonCase = JSON_CASES[name];
              let file = path.join(dir, `${name}.json`);
              if (fixture._tag === "symlinkAncestor") {
                file = path.join(linkedParent, "valid.json");
              } else {
                fs.rmSync(file, { force: true });
                if (fixture._tag === "symlink") {
                  fs.symlinkSync(realTarget, file);
                } else if (fixture._tag === "bytes") {
                  fs.writeFileSync(file, fixture.raw);
                } else if (fixture._tag === "text") {
                  putFile(dir)(`${name}.json`, fixture.raw);
                }
              }
              const result = yield* runCli([
                "gate",
                "host-premise-witness",
                ...(form === "positional" ? [file] : [form, file]),
                ...(json ? ["--json"] : []),
              ]);
              assert.strictEqual(result.exitCode, exitCode, result.output);
              const report = yield* S.decodeEffect(ReportSchema)(result.output);
              assert.strictEqual(report.ok, exitCode === 0);
              const ioError = fixture._tag !== "text";
              assert.strictEqual(
                report.error?.code,
                ioError ? "io" : undefined
              );
              if (fixture._tag !== "text") {
                assert.isNull(report.verdict);
                return;
              }
              assert.deepStrictEqual(
                report.verdict,
                C.evaluateHostPremiseWitnessSeamJson(fixture.raw)
              );
              assert.sameMembers(
                Arr.dedupe(
                  Arr.map(report.verdict?.violations ?? [], (v) => v.code)
                ),
                [...codes],
                name
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const validFile = path.join(dir, "valid.json");
        const disallowed = yield* exhaustive({
          axes: {
            flag: [
              "--input",
              "--manifest",
              "--base-manifest",
              "--observed",
              "--known-violations",
              "--base-receipt",
              "--head-receipt",
            ],
          } as const,
          prop: ({ flag }) =>
            Effect.gen(function* () {
              const result = yield* Effect.result(
                runCli([
                  "gate",
                  "host-premise-witness",
                  validFile,
                  flag,
                  validFile,
                ])
              );
              assert.isTrue(Result.isFailure(result), flag);
              if (Result.isFailure(result))
                assert.strictEqual(result.failure.code, "usage");
            }),
        });
        assert.strictEqual(
          disallowed._tag,
          "Passed",
          JSON.stringify(disallowed)
        );
        const replaceRejected = yield* Effect.result(
          runCli(["gate", "host-premise-witness", validFile, "--replace", "x"])
        );
        assert.isTrue(Result.isFailure(replaceRejected));
        if (Result.isFailure(replaceRejected))
          assert.strictEqual(replaceRejected.failure.code, "usage");

        const help = yield* runCli(["gate", "--help"]);
        assert.include(
          help.output,
          "proofseam gate host-premise-witness [INPUT] [--input PATH] [--cwd DIR] [--json]"
        );
        const usage = yield* runCli(["help"]);
        assert.include(usage.output, "|host-premise-witness");
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
);

const DISK_FAULTS = [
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

const DISK_EXPECTED: Readonly<
  Record<
    (typeof DISK_FAULTS)[number],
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

it.effect(
  "verifies declared Lean source theorem symbols on disk under --cwd with strict UTF-8 and symlink checks",
  () =>
    withConsumer((root) =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: { fault: DISK_FAULTS, positional: [false, true] },
          prop: ({ fault, positional }) =>
            Effect.gen(function* () {
              const work = fs.mkdtempSync(path.join(root, "disk-"));
              const realDir = path.join(work, "real");
              fs.mkdirSync(realDir, { recursive: true });
              for (const [rel, text] of Rec.toEntries(SOURCE_FILES))
                putFile(realDir)(rel, text);
              const inputPath = path.join(work, "input.json");
              putFile(work)(
                "input.json",
                fault === "malformedJson" ? "{" : RAW_VALID
              );
              let cwd = realDir;
              if (fault === "missingSource") {
                fs.rmSync(path.join(realDir, "lean/Refinement.lean"));
              } else if (fault === "unwiredSymbol") {
                putFile(realDir)(
                  "lean/Refinement.lean",
                  "theorem lowered_agrees_dispatch_v2 : True := by trivial\n"
                );
              } else if (fault === "commentOnlySymbol") {
                putFile(realDir)(
                  "lean/Refinement.lean",
                  "-- theorem lowered_agrees_dispatch\n"
                );
              } else if (fault === "stringOnlySymbol") {
                putFile(realDir)(
                  "lean/Refinement.lean",
                  'def s := "lowered_agrees_dispatch"\n'
                );
              } else if (fault === "axiomDecl") {
                putFile(realDir)(
                  "lean/Refinement.lean",
                  "namespace OptionHouse\naxiom lowered_agrees_dispatch : False\nend OptionHouse\n"
                );
              } else if (fault === "sorryDecl") {
                putFile(realDir)(
                  "lean/Refinement.lean",
                  "namespace OptionHouse\ntheorem lowered_agrees_dispatch : False := by sorry\nend OptionHouse\n"
                );
              } else if (fault === "wrongNamespace") {
                putFile(realDir)(
                  "lean/Refinement.lean",
                  "namespace Other\ntheorem lowered_agrees_dispatch : True := by trivial\nend Other\n"
                );
              } else if (fault === "unicodeSuffix") {
                putFile(realDir)(
                  "lean/Refinement.lean",
                  "namespace OptionHouse\ntheorem lowered_agrees_dispatchα : True := by trivial\nend OptionHouse\n"
                );
              } else if (fault === "symlinkSource") {
                const outside = path.join(work, "outside.lean");
                putFile(work)(
                  "outside.lean",
                  SOURCE_FILES["lean/Refinement.lean"]
                );
                fs.rmSync(path.join(realDir, "lean/Refinement.lean"));
                fs.symlinkSync(
                  outside,
                  path.join(realDir, "lean/Refinement.lean")
                );
              } else if (fault === "symlinkSourceAncestor") {
                const outsideLean = path.join(work, "outside-lean");
                fs.mkdirSync(outsideLean, { recursive: true });
                for (const [rel, text] of Rec.toEntries(SOURCE_FILES)) {
                  putFile(outsideLean)(path.basename(rel), text);
                }
                fs.rmSync(path.join(realDir, "lean"), {
                  recursive: true,
                  force: true,
                });
                fs.symlinkSync(outsideLean, path.join(realDir, "lean"));
              } else if (fault === "invalidUtf8Source") {
                fs.writeFileSync(
                  path.join(realDir, "lean/Refinement.lean"),
                  Buffer.concat([
                    Buffer.from(SOURCE_FILES["lean/Refinement.lean"]),
                    Buffer.from([0xff]),
                  ])
                );
              } else if (fault === "symlinkCwd") {
                const linkDir = path.join(work, "link");
                fs.symlinkSync(realDir, linkDir);
                cwd = linkDir;
              } else if (fault === "symlinkCwdAncestor") {
                const nestedBase = path.join(work, "nested-base");
                const nestedProj = path.join(nestedBase, "proj");
                fs.mkdirSync(nestedProj, { recursive: true });
                for (const [rel, text] of Rec.toEntries(SOURCE_FILES))
                  putFile(nestedProj)(rel, text);
                const linkBase = path.join(work, "link-base");
                fs.symlinkSync(nestedBase, linkBase);
                cwd = path.join(linkBase, "proj");
              }
              const result = yield* runCli([
                "gate",
                "host-premise-witness",
                ...(positional ? [inputPath] : ["--input", inputPath]),
                "--cwd",
                cwd,
                "--json",
              ]);
              const [exitCode, codes] = DISK_EXPECTED[fault];
              assert.strictEqual(result.exitCode, exitCode, result.output);
              const report = yield* S.decodeEffect(ReportSchema)(result.output);
              assert.strictEqual(report.ok, exitCode === 0, fault);
              assert.isNull(report.error, fault);
              assert.isNotNull(report.verdict, fault);
              assert.sameMembers(
                Arr.dedupe(Arr.map(report.verdict.violations, (v) => v.code)),
                [...codes],
                fault
              );
              if (codes[0] === "invalid-input") {
                assert.isNull(report.verdict.sourcesDigest, fault);
              } else {
                assert.isNotNull(report.verdict.sourcesDigest, fault);
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        assert.strictEqual(
          PublicContract.evaluateHostPremiseWitnessSeam,
          C.evaluateHostPremiseWitnessSeam
        );
        assert.strictEqual(
          PublicContract.evaluateHostPremiseWitnessSeamJson,
          C.evaluateHostPremiseWitnessSeamJson
        );
        assert.strictEqual(
          PublicContract.evaluateHostPremiseWitnessSeamWithSources,
          C.evaluateHostPremiseWitnessSeamWithSources
        );
        assert.strictEqual(
          PublicContract.refuseHostPremiseWitness,
          C.refuseHostPremiseWitness
        );
        const badA = { ...RENT_FIXTURE, snapshotHash: "bad" };
        const badB = { ...RENT_FIXTURE, fixtureId: "fx2", slotOrBlock: -1 };
        const rev1 = path.join(root, "rev1.json");
        const rev2 = path.join(root, "rev2.json");
        putFile(root)(
          "rev1.json",
          JSON.stringify({ ...VALID_INPUT, fixtures: [badA, badB] })
        );
        putFile(root)(
          "rev2.json",
          JSON.stringify({ ...VALID_INPUT, fixtures: [badB, badA] })
        );
        const out1 = yield* runCli([
          "gate",
          "host-premise-witness",
          rev1,
          "--json",
        ]);
        const out2 = yield* runCli([
          "gate",
          "host-premise-witness",
          rev2,
          "--json",
        ]);
        const rep1 = yield* S.decodeEffect(ReportSchema)(out1.output);
        const rep2 = yield* S.decodeEffect(ReportSchema)(out2.output);
        assert.strictEqual(out1.exitCode, 2);
        assert.strictEqual(out2.exitCode, 2);
        assert.strictEqual(
          rep1.verdict?.verdictDigest,
          rep2.verdict?.verdictDigest
        );
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
);
