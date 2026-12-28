import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import { runCli } from "./index.ts";

const VALID_INPUT: C.AdversarialRevertCostInput = {
  schemaVersion: C.ADVERSARIAL_REVERT_COST_SCHEMA_VERSION,
  seamId: "worker-cli-seam",
  identities: ["alice", "bob"],
  epochs: 1,
  pricing: {
    workerSuccessCost: "100",
    workerRevertCost: "100",
    identitySuccessCharge: "100",
    identityRevertCharge: "100",
    reservationAmount: "100",
  },
  caps: {
    maxDailyCostPerIdentity: "200",
    globalDailyBudget: "300",
    maxGlobalDailyDrain: "300",
  },
  settlement: {
    perIdentityOnRevert: "retain",
    globalOnRevert: "charge",
    reservationMode: "reserve-before-submit",
    releaseReservationOnRevert: true,
    perIdentityCapEnforcedOnAdmit: true,
    globalCapEnforcedOnAdmit: true,
    retryAccounting: "accumulate",
    epochRolloverResets: "both",
    crossEpochSettlement: "wait-drain",
    maxConcurrentInFlight: 2,
  },
  sources: [
    {
      path: "src/worker.rs",
      target: "rust",
      symbol: "debit_revert_budget",
      role: "settle-revert",
    },
  ],
};

const SOURCE_FILES = {
  "src/worker.rs": "pub fn settle() { debit_revert_budget(); }\n",
} as const;

const RAW_VALID = JSON.stringify(VALID_INPUT);

const REVERT_CAP_RESET: C.AdversarialRevertCostInput = {
  ...VALID_INPUT,
  identities: ["alice"],
  caps: {
    maxDailyCostPerIdentity: "100",
    globalDailyBudget: "500",
    maxGlobalDailyDrain: "500",
  },
  settlement: {
    ...VALID_INPUT.settlement,
    perIdentityOnRevert: "reset-to-zero",
    maxConcurrentInFlight: 1,
  },
};

const SYBIL_DRAIN: C.AdversarialRevertCostInput = {
  ...VALID_INPUT,
  identities: ["alice", "bob"],
  caps: {
    maxDailyCostPerIdentity: "100",
    globalDailyBudget: "300",
    maxGlobalDailyDrain: "150",
  },
  settlement: {
    ...VALID_INPUT.settlement,
    maxConcurrentInFlight: 1,
  },
};

const UNCHARGED_REVERT: C.AdversarialRevertCostInput = {
  ...VALID_INPUT,
  identities: ["alice"],
  pricing: {
    ...VALID_INPUT.pricing,
    identityRevertCharge: "0",
  },
  caps: {
    maxDailyCostPerIdentity: "100",
    globalDailyBudget: "500",
    maxGlobalDailyDrain: "500",
  },
  settlement: {
    ...VALID_INPUT.settlement,
    maxConcurrentInFlight: 1,
  },
};

const UNBOUNDED_CONCURRENT: C.AdversarialRevertCostInput = {
  ...VALID_INPUT,
  identities: ["alice"],
  caps: {
    maxDailyCostPerIdentity: "100",
    globalDailyBudget: "500",
    maxGlobalDailyDrain: "500",
  },
  settlement: {
    ...VALID_INPUT.settlement,
    reservationMode: "debit-on-settle",
    maxConcurrentInFlight: 2,
  },
};

const OVERSIZED_SYMBOL_INPUT = {
  ...VALID_INPUT,
  sources: [
    {
      path: "src/worker.rs",
      target: "rust",
      symbol: Str.repeat(1000)("x"),
      role: "settle-revert",
    },
  ],
};

const OVERSIZED_PATH_INPUT = {
  ...VALID_INPUT,
  sources: [
    {
      path: `src/${Str.repeat(C.MAX_REVERT_COST_SOURCE_PATH_LENGTH - 6)("p")}.rs`,
      target: "rust",
      symbol: "debit_revert_budget",
      role: "settle-revert",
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
  codes: ReadonlyArray<C.AdversarialRevertCostViolationCode>,
];

const JSON_CASES = {
  valid: [{ _tag: "text", raw: RAW_VALID }, 0, []],
  revertCapReset: [
    { _tag: "text", raw: JSON.stringify(REVERT_CAP_RESET) },
    2,
    ["per-identity-revert-cap-reset", "per-identity-daily-cost-exceeded"],
  ],
  sybilDrain: [
    { _tag: "text", raw: JSON.stringify(SYBIL_DRAIN) },
    2,
    ["global-drain-cap-exceeded"],
  ],
  unchargedRevert: [
    { _tag: "text", raw: JSON.stringify(UNCHARGED_REVERT) },
    2,
    ["per-identity-revert-undercharged", "per-identity-daily-cost-exceeded"],
  ],
  unboundedConcurrent: [
    { _tag: "text", raw: JSON.stringify(UNBOUNDED_CONCURRENT) },
    2,
    ["unbounded-concurrent-reservations", "per-identity-daily-cost-exceeded"],
  ],
  oversizedGuardSymbol: [
    { _tag: "text", raw: JSON.stringify(OVERSIZED_SYMBOL_INPUT) },
    2,
    ["invalid-input"],
  ],
  oversizedSourcePath: [
    { _tag: "text", raw: JSON.stringify(OVERSIZED_PATH_INPUT) },
    2,
    ["invalid-input"],
  ],
  negativeAmount: [
    {
      _tag: "text",
      raw: JSON.stringify({
        ...VALID_INPUT,
        pricing: { ...VALID_INPUT.pricing, workerRevertCost: "-10" },
      }),
    },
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
  "revertCapReset",
  "sybilDrain",
  "unchargedRevert",
  "unboundedConcurrent",
  "oversizedGuardSymbol",
  "oversizedSourcePath",
  "negativeAmount",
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
    gate: S.Literal("adversarial-revert-cost"),
    ok: S.Boolean,
    verdict: S.NullOr(C.AdversarialRevertCostVerdict),
    error: S.NullOr(S.Struct({ code: S.String })),
  })
);

it.effect(
  "gates adversarial revert cost fail-closed via CLI and enforces strict UTF-8 and unlinked inputs",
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
                "adversarial-revert-cost",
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
                C.evaluateAdversarialRevertCostSeamJson(fixture.raw)
              );
              assert.sameMembers(
                Arr.dedupe(
                  Arr.map(report.verdict?.violations ?? [], (v) => v.code)
                ),
                [...codes],
                name
              );
              if (name === "revertCapReset") {
                assert.isNotNull(report.verdict?.shortestCounterexample);
                assert.strictEqual(
                  report.verdict?.shortestCounterexample?.length,
                  4
                );
              }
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
                  "adversarial-revert-cost",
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

        const help = yield* runCli(["gate", "--help"]);
        assert.include(
          help.output,
          "proofseam gate adversarial-revert-cost [INPUT] [--input PATH] [--cwd DIR] [--json]"
        );
        const usage = yield* runCli(["help"]);
        assert.include(usage.output, "|adversarial-revert-cost");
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
  "symlinkSource",
  "symlinkSourceAncestor",
  "invalidUtf8Source",
  "oversizedSource",
  "oversizedInvalidUtf8Source",
  "symlinkCwd",
  "symlinkCwdAncestor",
  "malformedJson",
] as const;

const DISK_EXPECTED: Readonly<
  Record<
    (typeof DISK_FAULTS)[number],
    readonly [number, ReadonlyArray<C.AdversarialRevertCostViolationCode>]
  >
> = {
  valid: [0, []],
  missingSource: [2, ["unresolved-source"]],
  unwiredSymbol: [2, ["unwired-guard-symbol"]],
  commentOnlySymbol: [2, ["unwired-guard-symbol"]],
  stringOnlySymbol: [2, ["unwired-guard-symbol"]],
  symlinkSource: [2, ["unresolved-source"]],
  symlinkSourceAncestor: [2, ["unresolved-source"]],
  invalidUtf8Source: [2, ["unresolved-source"]],
  oversizedSource: [2, ["invalid-input"]],
  oversizedInvalidUtf8Source: [2, ["invalid-input"]],
  symlinkCwd: [2, ["invalid-input"]],
  symlinkCwdAncestor: [2, ["invalid-input"]],
  malformedJson: [2, ["invalid-input"]],
};

it.effect(
  "verifies optional revert-cost source guard symbols on disk under --cwd with strict UTF-8 and symlink checks",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: { fault: DISK_FAULTS },
          prop: ({ fault }) =>
            Effect.gen(function* () {
              const caseDir = path.join(dir, fault);
              const repo = path.join(caseDir, "repo");
              fs.mkdirSync(repo, { recursive: true });
              putFile(repo)("src/worker.rs", SOURCE_FILES["src/worker.rs"]);
              let cwd = repo;
              let raw = RAW_VALID;
              if (fault === "missingSource") {
                fs.rmSync(path.join(repo, "src/worker.rs"));
              } else if (fault === "unwiredSymbol") {
                putFile(repo)("src/worker.rs", "pub fn settle() {}\n");
              } else if (fault === "commentOnlySymbol") {
                putFile(repo)(
                  "src/worker.rs",
                  "// debit_revert_budget();\npub fn settle() {}\n"
                );
              } else if (fault === "stringOnlySymbol") {
                putFile(repo)(
                  "src/worker.rs",
                  'pub fn settle() { let _ = "debit_revert_budget"; }\n'
                );
              } else if (fault === "symlinkSource") {
                const outside = path.join(caseDir, "outside.rs");
                fs.writeFileSync(outside, SOURCE_FILES["src/worker.rs"]);
                fs.rmSync(path.join(repo, "src/worker.rs"));
                fs.symlinkSync(outside, path.join(repo, "src/worker.rs"));
              } else if (fault === "symlinkSourceAncestor") {
                const realSrc = path.join(caseDir, "real-src");
                fs.mkdirSync(realSrc, { recursive: true });
                putFile(realSrc)("worker.rs", SOURCE_FILES["src/worker.rs"]);
                fs.rmSync(path.join(repo, "src"), { recursive: true });
                fs.symlinkSync(realSrc, path.join(repo, "src"));
              } else if (fault === "invalidUtf8Source") {
                fs.writeFileSync(
                  path.join(repo, "src/worker.rs"),
                  Buffer.concat([
                    Buffer.from(SOURCE_FILES["src/worker.rs"]),
                    Buffer.from([0xff]),
                  ])
                );
              } else if (fault === "oversizedSource") {
                const target = path.join(repo, "src/worker.rs");
                fs.truncateSync(target, C.MAX_REVERT_COST_SOURCE_CHARS * 4 + 1);
              } else if (fault === "oversizedInvalidUtf8Source") {
                const target = path.join(repo, "src/worker.rs");
                fs.writeFileSync(target, Buffer.from([0xff]));
                fs.truncateSync(target, C.MAX_REVERT_COST_SOURCE_CHARS * 4 + 1);
              } else if (fault === "symlinkCwd") {
                cwd = path.join(caseDir, "repo-link");
                fs.symlinkSync(repo, cwd);
              } else if (fault === "symlinkCwdAncestor") {
                const realParent = path.join(caseDir, "real-parent");
                const nestedRepo = path.join(realParent, "repo");
                fs.mkdirSync(nestedRepo, { recursive: true });
                putFile(nestedRepo)(
                  "src/worker.rs",
                  SOURCE_FILES["src/worker.rs"]
                );
                const linkedParent = path.join(caseDir, "linked-parent");
                fs.symlinkSync(realParent, linkedParent);
                cwd = path.join(linkedParent, "repo");
              } else if (fault === "malformedJson") {
                raw = "{";
              }
              const inputFile = path.join(caseDir, "input.json");
              putFile(caseDir)("input.json", raw);
              const result = yield* runCli([
                "gate",
                "adversarial-revert-cost",
                inputFile,
                "--cwd",
                cwd,
                "--json",
              ]);
              const [expectedExit, expectedCodes] = DISK_EXPECTED[fault];
              assert.strictEqual(
                result.exitCode,
                expectedExit,
                `${fault}: ${result.output}`
              );
              const report = yield* S.decodeEffect(ReportSchema)(result.output);
              assert.strictEqual(report.ok, expectedExit === 0, fault);
              assert.sameMembers(
                Arr.dedupe(
                  Arr.map(report.verdict?.violations ?? [], (v) => v.code)
                ),
                [...expectedCodes],
                fault
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
);
