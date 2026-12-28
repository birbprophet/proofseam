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
import { runCli } from "./index.ts";

const PDA_DISCHARGE: C.RuntimePreconditionDischarge = {
  obligationId: "pda_vault",
  kind: "canonical-pda-derivation",
  status: "discharged",
  unconditional: true,
  checkedAtEntrypoint: true,
  dischargedChecks: [
    "owner==program",
    "discriminator==VAULT",
    "pda==find_program_address(seeds,program)",
  ],
  verifiedAccounts: ["vault"],
  verifiedPdaSeeds: ["vault", "owner"],
  verifiedProgramId: "Vault11111111111111111111111111111111111111",
  guardSymbol: "assert_canonical_pda",
  sourcePath: "src/guards.rs",
};

const ALIAS_DISCHARGE: C.RuntimePreconditionDischarge = {
  obligationId: "disjoint_vaults",
  kind: "account-aliasing-disjointness",
  status: "discharged",
  unconditional: true,
  checkedAtEntrypoint: true,
  dischargedChecks: ["vault.key!=fee_vault.key"],
  verifiedAccounts: ["vault", "fee_vault"],
  verifiedDisjointPairs: [["vault", "fee_vault"]],
  guardSymbol: "require_disjoint_vaults",
};

const BASE_ENTRYPOINT: C.RuntimeEntrypointRecord = {
  entrypoint: "src/withdraw.rs#handle_withdraw",
  transition: "withdraw",
  target: "solana",
  sourcePath: "src/withdraw.rs",
  symbol: "handle_withdraw",
  discharges: [PDA_DISCHARGE, ALIAS_DISCHARGE],
};

const VALID_INPUT: C.RefinementPreconditionInput = {
  schemaVersion: C.REFINEMENT_PRECONDITION_SCHEMA_VERSION,
  seamId: "vault-cli-seam",
  transitions: [
    {
      transition: "withdraw",
      theorem: "Protocol.Next.step_withdraw",
      preconditions: [
        {
          id: "pda_vault",
          kind: "canonical-pda-derivation",
          predicate: "pda = find_program_address([b'vault', owner], prog)",
          requiredChecks: [
            "owner==program",
            "discriminator==VAULT",
            "pda==find_program_address(seeds,program)",
          ],
          accounts: ["vault"],
          pdaSeeds: ["vault", "owner"],
          programId: "Vault11111111111111111111111111111111111111",
        },
        {
          id: "disjoint_vaults",
          kind: "account-aliasing-disjointness",
          predicate: "vault.key != fee_vault.key",
          requiredChecks: ["vault.key!=fee_vault.key"],
          accounts: ["vault", "fee_vault"],
        },
      ],
    },
  ],
  entrypoints: [BASE_ENTRYPOINT],
};

const SOURCE_FILES = {
  "src/withdraw.rs":
    "pub fn handle_withdraw() { require_disjoint_vaults(); }\n",
  "src/guards.rs": "pub fn assert_canonical_pda() {}\n",
} as const;

const RAW_VALID = JSON.stringify(VALID_INPUT);

const PARTIAL_PDA: C.RefinementPreconditionInput = {
  ...VALID_INPUT,
  entrypoints: [
    {
      ...BASE_ENTRYPOINT,
      discharges: [
        {
          ...PDA_DISCHARGE,
          dischargedChecks: ["owner==program", "discriminator==VAULT"],
        },
        ALIAS_DISCHARGE,
      ],
    },
  ],
};

const CONDITIONAL_SKIP: C.RefinementPreconditionInput = {
  ...VALID_INPUT,
  entrypoints: [
    {
      ...BASE_ENTRYPOINT,
      discharges: [{ ...PDA_DISCHARGE, unconditional: false }, ALIAS_DISCHARGE],
    },
  ],
};

const MISSING_OBLIGATION: C.RefinementPreconditionInput = {
  ...VALID_INPUT,
  entrypoints: [
    {
      ...BASE_ENTRYPOINT,
      discharges: [PDA_DISCHARGE],
    },
  ],
};

const UNMATCHED_TRANSITION: C.RefinementPreconditionInput = {
  ...VALID_INPUT,
  entrypoints: [
    BASE_ENTRYPOINT,
    {
      entrypoint: "src/other.rs#handle_other",
      transition: "undeclared",
      target: "rust",
      discharges: [],
    },
  ],
};

const OVERSIZED_SYMBOL_INPUT = {
  ...VALID_INPUT,
  entrypoints: [
    {
      ...BASE_ENTRYPOINT,
      discharges: [
        { ...PDA_DISCHARGE, guardSymbol: Str.repeat(100_000)("x") },
        ALIAS_DISCHARGE,
      ],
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
  codes: ReadonlyArray<C.RefinementPreconditionViolationCode>,
];

const JSON_CASES = {
  valid: [{ _tag: "text", raw: RAW_VALID }, 0, []],
  partialPda: [
    { _tag: "text", raw: JSON.stringify(PARTIAL_PDA) },
    2,
    ["precondition-partially-discharged"],
  ],
  conditionalSkip: [
    { _tag: "text", raw: JSON.stringify(CONDITIONAL_SKIP) },
    2,
    ["precondition-conditionally-skipped"],
  ],
  missingObligation: [
    { _tag: "text", raw: JSON.stringify(MISSING_OBLIGATION) },
    2,
    ["precondition-missing"],
  ],
  unmatchedTransition: [
    { _tag: "text", raw: JSON.stringify(UNMATCHED_TRANSITION) },
    2,
    ["unmatched-runtime-transition"],
  ],
  oversizedGuardSymbol: [
    { _tag: "text", raw: JSON.stringify(OVERSIZED_SYMBOL_INPUT) },
    2,
    ["invalid-input"],
  ],
  duplicateKey: [
    { _tag: "text", raw: `{"seamId":"dup",${Str.slice(1)(RAW_VALID)}` },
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
  "partialPda",
  "conditionalSkip",
  "missingObligation",
  "unmatchedTransition",
  "oversizedGuardSymbol",
  "duplicateKey",
  "unknownKey",
  "notJson",
  "invalidUtf8",
  "symlinkInput",
  "symlinkInputAncestor",
  "missingFile",
] as const satisfies ReadonlyArray<keyof typeof JSON_CASES>;

const ReportSchema = S.fromJsonString(
  S.Struct({
    gate: S.Literal("refinement-precondition"),
    ok: S.Boolean,
    verdict: S.NullOr(C.RefinementPreconditionVerdict),
    error: S.NullOr(S.Struct({ code: S.String })),
  })
);

it.effect(
  "gates refinement preconditions fail-closed via CLI and enforces strict UTF-8 and unlinked inputs",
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
                "refinement-precondition",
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
                C.evaluateRefinementPreconditionSeamJson(fixture.raw)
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
                  "refinement-precondition",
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
          runCli([
            "gate",
            "refinement-precondition",
            validFile,
            "--replace",
            "x",
          ])
        );
        assert.isTrue(Result.isFailure(replaceRejected));
        if (Result.isFailure(replaceRejected))
          assert.strictEqual(replaceRejected.failure.code, "usage");

        const help = yield* runCli(["gate", "--help"]);
        assert.include(
          help.output,
          "proofseam gate refinement-precondition [INPUT] [--input PATH] [--cwd DIR] [--json]"
        );
        assert.include(help.output, "outside comments and string literals");
        const usage = yield* runCli(["help"]);
        assert.include(usage.output, "|refinement-precondition");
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
  "oversizedGuardSymbol",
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
    readonly [number, ReadonlyArray<C.RefinementPreconditionViolationCode>]
  >
> = {
  valid: [0, []],
  missingSource: [2, ["unresolved-source"]],
  unwiredSymbol: [2, ["unwired-guard-symbol"]],
  commentOnlySymbol: [2, ["unwired-guard-symbol"]],
  stringOnlySymbol: [2, ["unwired-guard-symbol"]],
  oversizedGuardSymbol: [2, ["invalid-input"]],
  symlinkSource: [2, ["unresolved-source"]],
  symlinkSourceAncestor: [2, ["unresolved-source"]],
  invalidUtf8Source: [2, ["unresolved-source"]],
  symlinkCwd: [2, ["invalid-input"]],
  symlinkCwdAncestor: [2, ["invalid-input"]],
  malformedJson: [2, ["invalid-input"]],
};

it.effect(
  "verifies declared source files and guard symbols on disk under --cwd with strict UTF-8 and symlink checks",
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
              let inputPayload = RAW_VALID;
              if (fault === "malformedJson") {
                inputPayload = "{";
              } else if (fault === "oversizedGuardSymbol") {
                inputPayload = JSON.stringify(OVERSIZED_SYMBOL_INPUT);
              }
              putFile(work)("input.json", inputPayload);
              let cwd = realDir;
              if (fault === "missingSource") {
                fs.rmSync(path.join(realDir, "src/guards.rs"));
              } else if (fault === "unwiredSymbol") {
                putFile(realDir)(
                  "src/guards.rs",
                  "pub fn assert_canonical_pda_v2() {}\n"
                );
              } else if (fault === "commentOnlySymbol") {
                putFile(realDir)("src/guards.rs", "// assert_canonical_pda\n");
              } else if (fault === "stringOnlySymbol") {
                putFile(realDir)(
                  "src/guards.rs",
                  'const S: &str = "assert_canonical_pda";\n'
                );
              } else if (fault === "symlinkSource") {
                const outside = path.join(work, "outside.rs");
                putFile(work)("outside.rs", SOURCE_FILES["src/guards.rs"]);
                fs.rmSync(path.join(realDir, "src/guards.rs"));
                fs.symlinkSync(outside, path.join(realDir, "src/guards.rs"));
              } else if (fault === "symlinkSourceAncestor") {
                const outsideSrc = path.join(work, "outside-src");
                fs.mkdirSync(outsideSrc, { recursive: true });
                for (const [rel, text] of Rec.toEntries(SOURCE_FILES)) {
                  putFile(outsideSrc)(path.basename(rel), text);
                }
                fs.rmSync(path.join(realDir, "src"), {
                  recursive: true,
                  force: true,
                });
                fs.symlinkSync(outsideSrc, path.join(realDir, "src"));
              } else if (fault === "invalidUtf8Source") {
                fs.writeFileSync(
                  path.join(realDir, "src/guards.rs"),
                  Buffer.concat([
                    Buffer.from(SOURCE_FILES["src/guards.rs"]),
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
                "refinement-precondition",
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
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
);
