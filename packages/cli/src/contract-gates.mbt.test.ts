import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { NodeServices } from "@effect/platform-node";
import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Fiber from "effect/Fiber";
import * as Result from "effect/Result";
import * as Str from "effect/String";
import {
  init,
  Z3_error_code,
  Z3_lbool,
  type Z3_ast,
  type Z3LowLevel,
} from "z3-solver";

import { verifyAgainstBaseReceipt } from "./contract-gates.ts";
import { runCli } from "./index.ts";
import { makeZ3Runner } from "./stateful-drift.ts";

const SHA = "11d5960a326750d5838078e36cf38b85af677262";

const IMMUTABILITY_CASES = [
  "envelopePass",
  "envelopeDuplicateKey",
  "flagPairPass",
  "flagPairTheoremDeleted",
  "flagPairMissingHead",
  "flagPairInvalidPin",
  "flagPairMissingBaseFile",
  "verifyHelperPassJson",
  "verifyHelperPassText",
  "verifyHelperViolationText",
  "verifyHelperMissingBase",
  "verifyHelperInvalidPin",
  "verifyShowWithBaseReceipt",
  "verifyShowWithClosureDigest",
  "verifyShowWithPatchDigest",
  "verifyAssayWithBaseReceipt",
  "verifyCheckEmittersWithBaseReceipt",
  "immutabilityForeignManifestFlag",
  "immutabilityForeignKnownViolations",
  "immutabilityForeignCwdFlag",
] as const;

type ImmutabilityCase = (typeof IMMUTABILITY_CASES)[number];

const CONTRACT_CASES = [
  "envelopePass",
  "envelopeDuplicateKey",
  "flagModePass",
  "flagModeEscalation",
  "flagModeSymlinkEscape",
  "flagModeNarrowedBase",
  "flagModeMissingObserved",
  "flagModeMissingManifestFlag",
  "contractLockForeignBaseReceipt",
  "contractLockForeignKnownViolations",
  "boundaryForeignManifestFlag",
  "statefulDriftForeignBaseReceipt",
] as const;

type ContractCase = (typeof CONTRACT_CASES)[number];

const makeReceipt = (
  mod: string,
  spec: C.Sha256Digest,
  stmt: C.Sha256Digest
): C.VerificationReceipt => ({
  moduleName: mod,
  specHash: spec,
  backend: "lean4",
  toolchain: "leanprover/lean4:v4.36.0",
  tcbLoc: 100,
  deBruijnBudgetLoc: 2200,
  policy: C.DEFAULT_VERIFICATION_POLICY,
  theoremCount: 2,
  claims: [
    {
      name: "t0",
      status: "proven",
      evidence: `lean4 kernel proof; axioms: propext; stmt=${stmt}; mem=systemd; sandbox=bwrap`,
    },
    {
      name: "t1",
      status: "proven",
      evidence: `lean4 kernel: axiom-free proof; stmt=${stmt}; mem=systemd; sandbox=bwrap`,
    },
  ],
  mode: "strict",
});

it.effect(
  "CLI gate immutability and verifyAgainstBaseReceipt enforce fail-closed exit codes 0 and 2",
  () =>
    Effect.gen(function* () {
      const seen = new Set<ImmutabilityCase>();
      const dir = fs.mkdtempSync(
        path.join(fs.realpathSync(os.tmpdir()), "ps-imm-cli-")
      );
      try {
        const verdict = yield* checkTape({
          seed: 0xc11_0001,
          runs: 220,
          gen: (t) => ({
            kind: t.pick(IMMUTABILITY_CASES) ?? "envelopePass",
            id: t.int(1, 30),
          }),
          prop: ({ kind, id }) =>
            Effect.gen(function* () {
              seen.add(kind);
              const mod = `Proofseam.Cli${String(id)}`;
              const baseSpec = C.sha256Digest(`cli-base-${String(id)}`);
              const headSpec = C.sha256Digest(`cli-head-${String(id)}`);
              const stmt = C.sha256Digest(`cli-stmt-${String(id)}`);
              const baseRec = makeReceipt(mod, baseSpec, stmt);
              const headRec = makeReceipt(mod, headSpec, stmt);
              const baseFile = path.join(dir, `base-${String(id)}.json`);
              const headFile = path.join(dir, `head-${String(id)}.json`);
              fs.writeFileSync(baseFile, C.canonicalJson(baseRec), "utf8");
              fs.writeFileSync(headFile, C.canonicalJson(headRec), "utf8");

              if (kind === "verifyHelperPassJson") {
                const r = yield* verifyAgainstBaseReceipt({
                  baseReceiptPath: baseFile,
                  headReceipt: headRec,
                  json: true,
                });
                assert.strictEqual(r.exitCode, 0);
                return;
              }
              if (kind === "verifyHelperPassText") {
                const r = yield* verifyAgainstBaseReceipt({
                  baseReceiptPath: baseFile,
                  headReceipt: headRec,
                  json: false,
                });
                assert.strictEqual(r.exitCode, 0);
                assert.include(r.output, "immutability preserved");
                return;
              }
              if (kind === "verifyHelperViolationText") {
                const badHead: C.VerificationReceipt = {
                  ...headRec,
                  theoremCount: 1,
                  claims: headRec.claims.slice(0, 1),
                };
                const r = yield* verifyAgainstBaseReceipt({
                  baseReceiptPath: baseFile,
                  headReceipt: badHead,
                  json: false,
                });
                assert.strictEqual(r.exitCode, 2);
                assert.include(r.output, "theorem-deleted");
                return;
              }
              if (kind === "verifyHelperMissingBase") {
                const r = yield* verifyAgainstBaseReceipt({
                  baseReceiptPath: path.join(dir, "nope.json"),
                  headReceipt: headRec,
                  json: true,
                });
                assert.strictEqual(r.exitCode, 2);
                return;
              }
              if (kind === "verifyHelperInvalidPin") {
                const r = yield* verifyAgainstBaseReceipt({
                  baseReceiptPath: baseFile,
                  headReceipt: headRec,
                  closureDigest: "not-a-sha",
                  json: true,
                });
                assert.strictEqual(r.exitCode, 2);
                return;
              }
              if (
                kind === "verifyShowWithBaseReceipt" ||
                kind === "verifyShowWithClosureDigest" ||
                kind === "verifyShowWithPatchDigest" ||
                kind === "verifyAssayWithBaseReceipt" ||
                kind === "verifyCheckEmittersWithBaseReceipt" ||
                kind === "immutabilityForeignManifestFlag" ||
                kind === "immutabilityForeignKnownViolations" ||
                kind === "immutabilityForeignCwdFlag"
              ) {
                let usageArgv: ReadonlyArray<string>;
                switch (kind) {
                  case "verifyShowWithBaseReceipt":
                    usageArgv = [
                      "verify",
                      mod,
                      "--show",
                      "--base-receipt",
                      baseFile,
                    ];
                    break;
                  case "verifyShowWithClosureDigest":
                    usageArgv = [
                      "verify",
                      mod,
                      "--show",
                      "--base-receipt",
                      baseFile,
                      "--closure-digest",
                      baseSpec,
                    ];
                    break;
                  case "verifyShowWithPatchDigest":
                    usageArgv = [
                      "verify",
                      mod,
                      "--show",
                      "--base-receipt",
                      baseFile,
                      "--patch-digest",
                      headSpec,
                    ];
                    break;
                  case "verifyAssayWithBaseReceipt":
                    usageArgv = [
                      "verify",
                      mod,
                      "--assay",
                      "emit",
                      "--base-receipt",
                      baseFile,
                    ];
                    break;
                  case "verifyCheckEmittersWithBaseReceipt":
                    usageArgv = [
                      "verify",
                      mod,
                      "--check-emitters",
                      "--base-receipt",
                      baseFile,
                    ];
                    break;
                  case "immutabilityForeignManifestFlag":
                    usageArgv = [
                      "gate",
                      "immutability",
                      "--base-receipt",
                      baseFile,
                      "--head-receipt",
                      headFile,
                      "--manifest",
                      baseFile,
                      "--json",
                    ];
                    break;
                  case "immutabilityForeignKnownViolations":
                    usageArgv = [
                      "gate",
                      "immutability",
                      "--base-receipt",
                      baseFile,
                      "--head-receipt",
                      headFile,
                      "--known-violations",
                      baseFile,
                      "--json",
                    ];
                    break;
                  case "immutabilityForeignCwdFlag":
                    usageArgv = [
                      "gate",
                      "immutability",
                      "--base-receipt",
                      baseFile,
                      "--head-receipt",
                      headFile,
                      "--cwd",
                      dir,
                      "--json",
                    ];
                    break;
                }
                const usageRes = yield* Effect.result(
                  runCli(usageArgv).pipe(Effect.provide(NodeServices.layer))
                );
                assert.isTrue(Result.isFailure(usageRes));
                if (Result.isFailure(usageRes))
                  assert.strictEqual(usageRes.failure.code, "usage");
                return;
              }

              let argv: ReadonlyArray<string>;
              let expectedExit: number;
              switch (kind) {
                case "envelopePass": {
                  const envFile = path.join(dir, `env-${String(id)}.json`);
                  fs.writeFileSync(
                    envFile,
                    C.canonicalJson({
                      baseReceipt: baseRec,
                      headReceipt: headRec,
                    }),
                    "utf8"
                  );
                  argv = ["gate", "immutability", envFile, "--json"];
                  expectedExit = 0;
                  break;
                }
                case "envelopeDuplicateKey": {
                  const dupFile = path.join(dir, `dup-${String(id)}.json`);
                  const recJson = C.canonicalJson(baseRec);
                  fs.writeFileSync(
                    dupFile,
                    `{"baseReceipt":${recJson},"baseReceipt":${recJson},"headReceipt":${recJson}}`,
                    "utf8"
                  );
                  argv = ["gate", "immutability", dupFile, "--json"];
                  expectedExit = 2;
                  break;
                }
                case "flagPairPass":
                  argv = [
                    "gate",
                    "immutability",
                    "--base-receipt",
                    baseFile,
                    "--head-receipt",
                    headFile,
                    "--json",
                  ];
                  expectedExit = 0;
                  break;
                case "flagPairTheoremDeleted": {
                  const badHeadFile = path.join(
                    dir,
                    `head-del-${String(id)}.json`
                  );
                  fs.writeFileSync(
                    badHeadFile,
                    C.canonicalJson({
                      ...headRec,
                      theoremCount: 1,
                      claims: headRec.claims.slice(0, 1),
                    }),
                    "utf8"
                  );
                  argv = [
                    "gate",
                    "immutability",
                    "--base-receipt",
                    baseFile,
                    "--head-receipt",
                    badHeadFile,
                    "--json",
                  ];
                  expectedExit = 2;
                  break;
                }
                case "flagPairMissingHead":
                  argv = [
                    "gate",
                    "immutability",
                    "--base-receipt",
                    baseFile,
                    "--json",
                  ];
                  expectedExit = 2;
                  break;
                case "flagPairInvalidPin":
                  argv = [
                    "gate",
                    "immutability",
                    "--base-receipt",
                    baseFile,
                    "--head-receipt",
                    headFile,
                    "--patch-digest",
                    "bad",
                    "--json",
                  ];
                  expectedExit = 2;
                  break;
                case "flagPairMissingBaseFile":
                  argv = [
                    "gate",
                    "immutability",
                    "--base-receipt",
                    path.join(dir, "missing.json"),
                    "--head-receipt",
                    headFile,
                    "--json",
                  ];
                  expectedExit = 2;
                  break;
              }
              const res = yield* runCli(argv).pipe(
                Effect.provide(NodeServices.layer)
              );
              assert.strictEqual(res.exitCode, expectedExit);
              assert.strictEqual(res.gate?.gate, "immutability");
              assert.strictEqual(res.gate?.ok, expectedExit === 0);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.sameMembers([...seen], [...IMMUTABILITY_CASES]);
      } finally {
        fs.rmSync(dir, { recursive: true, force: true });
      }
    }),
  30_000
);

it.effect(
  "CLI gate contract-lock enforces workflow confinement, manifest monotonicity, and exit codes 0 and 2",
  () =>
    Effect.gen(function* () {
      const seen = new Set<ContractCase>();
      const dir = fs.mkdtempSync(
        path.join(fs.realpathSync(os.tmpdir()), "ps-cl-cli-")
      );
      try {
        const verdict = yield* checkTape({
          seed: 0xc11_0002,
          runs: 180,
          gen: (t) => ({
            kind: t.pick(CONTRACT_CASES) ?? "envelopePass",
            id: t.int(1, 25),
          }),
          prop: ({ kind, id }) =>
            Effect.gen(function* () {
              seen.add(kind);
              const repo = path.join(dir, `repo-${String(id)}-${kind}`);
              const wfRel = ".github/workflows/ci.yml";
              fs.mkdirSync(path.join(repo, ".github/workflows"), {
                recursive: true,
              });
              const wfYaml = `name: ci
on:
  pull_request: {}
permissions:
  contents: read
concurrency:
  group: \${{ github.workflow }}-\${{ github.ref }}
  cancel-in-progress: true
jobs:
  check:
    runs-on: ubuntu-latest
    permissions:
      contents: read
    steps:
      - uses: actions/checkout@${SHA}
`;
              const oracle = C.computeInvariantOracleDigest({
                id: `inv.${String(id)}`,
                category: "boundary",
                oracleText: "strict_parser_closed",
              });
              const wfRule: C.WorkflowContractRule = {
                id: "ci",
                path: wfRel,
                maxPermissions: { contents: "read" },
                requireExplicitWorkflowPermissions: true,
                requireExplicitJobPermissions: true,
                requiredConcurrencyGroupPatterns: ["github.workflow"],
                requireCancelInProgress: true,
                requirePinnedActionShas: true,
                requiredJobs: ["check"],
              };
              const manifestRes = C.makeContractLockManifest({
                workflows: [wfRule],
                invariants: [
                  {
                    id: `inv.${String(id)}`,
                    category: "boundary",
                    oracleDigest: oracle,
                    sourcePath: "packages/core/src/contract/strict-json.ts",
                    minAssertions: 10,
                    description: "Boundary lock",
                  },
                ],
              });
              assert.isTrue(Result.isSuccess(manifestRes));
              if (Result.isFailure(manifestRes)) return;
              const manifest = manifestRes.success;
              const obs: ReadonlyArray<C.ObservedInvariant> = [
                {
                  id: `inv.${String(id)}`,
                  category: "boundary",
                  oracleDigest: oracle,
                  sourcePath: "packages/core/src/contract/strict-json.ts",
                  assertions: 20,
                  passed: true,
                },
              ];

              const manifestFile = path.join(repo, "contract-lock.json");
              const obsFile = path.join(repo, "observed.json");
              fs.writeFileSync(manifestFile, C.canonicalJson(manifest), "utf8");
              fs.writeFileSync(obsFile, C.canonicalJson(obs), "utf8");
              fs.writeFileSync(path.join(repo, wfRel), wfYaml, "utf8");
              const source = path.join(
                repo,
                "packages/core/src/contract/strict-json.ts"
              );
              fs.mkdirSync(path.dirname(source), { recursive: true });
              fs.writeFileSync(source, "export {};\n", "utf8");

              if (
                kind === "contractLockForeignBaseReceipt" ||
                kind === "contractLockForeignKnownViolations" ||
                kind === "boundaryForeignManifestFlag" ||
                kind === "statefulDriftForeignBaseReceipt"
              ) {
                let usageArgv: ReadonlyArray<string>;
                switch (kind) {
                  case "contractLockForeignBaseReceipt":
                    usageArgv = [
                      "gate",
                      "contract-lock",
                      "--manifest",
                      manifestFile,
                      "--observed",
                      obsFile,
                      "--cwd",
                      repo,
                      "--base-receipt",
                      manifestFile,
                      "--json",
                    ];
                    break;
                  case "contractLockForeignKnownViolations":
                    usageArgv = [
                      "gate",
                      "contract-lock",
                      "--manifest",
                      manifestFile,
                      "--observed",
                      obsFile,
                      "--cwd",
                      repo,
                      "--known-violations",
                      obsFile,
                      "--json",
                    ];
                    break;
                  case "boundaryForeignManifestFlag":
                    usageArgv = [
                      "gate",
                      "boundary",
                      manifestFile,
                      "--manifest",
                      manifestFile,
                      "--json",
                    ];
                    break;
                  case "statefulDriftForeignBaseReceipt":
                    usageArgv = [
                      "gate",
                      "stateful-drift",
                      manifestFile,
                      "--base-receipt",
                      manifestFile,
                      "--json",
                    ];
                    break;
                }
                const usageRes = yield* Effect.result(
                  runCli(usageArgv).pipe(Effect.provide(NodeServices.layer))
                );
                assert.isTrue(Result.isFailure(usageRes));
                if (Result.isFailure(usageRes))
                  assert.strictEqual(usageRes.failure.code, "usage");
                return;
              }

              let argv: ReadonlyArray<string>;
              let expectedExit: number;
              switch (kind) {
                case "envelopePass": {
                  const envFile = path.join(repo, "env.json");
                  fs.writeFileSync(
                    envFile,
                    C.canonicalJson({
                      manifest,
                      workflows: { [wfRel]: wfYaml },
                      observedInvariants: obs,
                    }),
                    "utf8"
                  );
                  argv = [
                    "gate",
                    "contract-lock",
                    envFile,
                    "--cwd",
                    repo,
                    "--json",
                  ];
                  expectedExit = 0;
                  break;
                }
                case "envelopeDuplicateKey": {
                  const dupFile = path.join(repo, "dup.json");
                  const mJson = C.canonicalJson(manifest);
                  fs.writeFileSync(
                    dupFile,
                    `{"manifest":${mJson},"manifest":${mJson}}`,
                    "utf8"
                  );
                  argv = ["gate", "contract-lock", dupFile, "--json"];
                  expectedExit = 2;
                  break;
                }
                case "flagModePass":
                  argv = [
                    "gate",
                    "contract-lock",
                    "--manifest",
                    manifestFile,
                    "--observed",
                    obsFile,
                    "--cwd",
                    repo,
                    "--json",
                  ];
                  expectedExit = 0;
                  break;
                case "flagModeEscalation":
                  fs.writeFileSync(
                    path.join(repo, wfRel),
                    Str.replace(
                      "    permissions:\n      contents: read",
                      "    permissions:\n      contents: write"
                    )(wfYaml),
                    "utf8"
                  );
                  argv = [
                    "gate",
                    "contract-lock",
                    "--manifest",
                    manifestFile,
                    "--observed",
                    obsFile,
                    "--cwd",
                    repo,
                    "--json",
                  ];
                  expectedExit = 2;
                  break;
                case "flagModeSymlinkEscape": {
                  const outside = path.join(dir, `outside-${String(id)}.yml`);
                  fs.writeFileSync(outside, wfYaml, "utf8");
                  fs.unlinkSync(path.join(repo, wfRel));
                  fs.symlinkSync(outside, path.join(repo, wfRel));
                  argv = [
                    "gate",
                    "contract-lock",
                    "--manifest",
                    manifestFile,
                    "--observed",
                    obsFile,
                    "--cwd",
                    repo,
                    "--json",
                  ];
                  expectedExit = 2;
                  break;
                }
                case "flagModeNarrowedBase": {
                  const tighterBase = C.makeContractLockManifest({
                    workflows: [
                      {
                        ...wfRule,
                        requiredJobs: ["check", "extra"],
                      },
                    ],
                    invariants: manifest.invariants,
                  });
                  assert.isTrue(Result.isSuccess(tighterBase));
                  if (Result.isFailure(tighterBase)) return;
                  const baseFile = path.join(repo, "base-lock.json");
                  fs.writeFileSync(
                    baseFile,
                    C.canonicalJson(tighterBase.success),
                    "utf8"
                  );
                  argv = [
                    "gate",
                    "contract-lock",
                    "--manifest",
                    manifestFile,
                    "--base-manifest",
                    baseFile,
                    "--observed",
                    obsFile,
                    "--cwd",
                    repo,
                    "--json",
                  ];
                  expectedExit = 2;
                  break;
                }
                case "flagModeMissingObserved":
                  argv = [
                    "gate",
                    "contract-lock",
                    "--manifest",
                    manifestFile,
                    "--cwd",
                    repo,
                    "--json",
                  ];
                  expectedExit = 2;
                  break;
                case "flagModeMissingManifestFlag":
                  argv = [
                    "gate",
                    "contract-lock",
                    "--observed",
                    obsFile,
                    "--cwd",
                    repo,
                    "--json",
                  ];
                  expectedExit = 2;
                  break;
              }
              const res = yield* runCli(argv).pipe(
                Effect.provide(NodeServices.layer)
              );
              assert.strictEqual(res.exitCode, expectedExit);
              assert.strictEqual(res.gate?.gate, "contract-lock");
              assert.strictEqual(res.gate?.ok, expectedExit === 0);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.sameMembers([...seen], [...CONTRACT_CASES]);
      } finally {
        fs.rmSync(dir, { recursive: true, force: true });
      }
    }),
  30_000
);

const DRIFT_CASES = [
  "pass",
  "boundaryNarrow",
  "boundaryWiden",
  "violationOffset",
  "violationInvariant",
  "concurrentPassAndViolation",
  "unsupportedOffset",
] as const;

type DriftCase = (typeof DRIFT_CASES)[number];

const driftSpec = (kind: DriftCase, id: number) => {
  switch (kind) {
    case "pass":
    case "concurrentPassAndViolation":
      return {
        kind: "migration",
        seamId: `seam-pass-${String(id)}`,
        base: { x: { min: 0, max: 10 + id } },
        head: { x: { min: 0, max: 10 + id } },
      };
    case "boundaryNarrow":
      return {
        kind: "migration",
        seamId: `seam-narrow-${String(id)}`,
        base: { x: { min: 0, max: 10 + id } },
        head: { x: { min: 0, max: 5 } },
      };
    case "boundaryWiden":
      return {
        kind: "migration",
        seamId: `seam-widen-${String(id)}`,
        base: { x: { min: 0, max: 5 } },
        head: { x: { min: 0, max: 10 + id } },
      };
    case "violationOffset":
      return {
        kind: "migration",
        seamId: `seam-offset-${String(id)}`,
        base: { x: { min: -5, max: 5 + id } },
        head: { x: { min: -5, max: 5 + id } },
        offset: { x: 1 },
      };
    case "violationInvariant":
      return {
        kind: "migration",
        seamId: `seam-inv-${String(id)}`,
        base: { x: { min: 0, max: 10 + id } },
        head: { x: { min: 0, max: 10 + id } },
        invariant: { x: { min: 2, max: 8 } },
      };
    case "unsupportedOffset":
      return {
        kind: "migration",
        seamId: `seam-unsup-${String(id)}`,
        base: { s: ["a", "b"] },
        head: { s: ["a", "b"] },
        offset: { s: 1 },
      };
  }
};

const expectedDrift = (
  kind: DriftCase
): { readonly exitCode: number; readonly verdict: string | undefined } => {
  switch (kind) {
    case "pass":
    case "concurrentPassAndViolation":
      return { exitCode: 0, verdict: "PASS_SEALED" };
    case "boundaryNarrow":
    case "boundaryWiden":
      return { exitCode: 3, verdict: "BOUNDARY_CHANGE" };
    case "violationOffset":
    case "violationInvariant":
      return { exitCode: 2, verdict: "IMPL_VIOLATION" };
    case "unsupportedOffset":
      return { exitCode: 1, verdict: undefined };
  }
};

const driftVerdictTag = (value: unknown): string | undefined => {
  if (typeof value !== "object" || value === null || !("verdict" in value))
    return undefined;
  return typeof value.verdict === "string" ? value.verdict : undefined;
};

it.effect(
  "CLI gate stateful-drift reuses one Z3 module across repeated and concurrent in-process calls",
  () =>
    Effect.gen(function* () {
      const seen = new Set<DriftCase>();
      const dir = fs.mkdtempSync(
        path.join(fs.realpathSync(os.tmpdir()), "ps-drift-mem-")
      );
      try {
        const writeSpec = (
          name: string,
          spec: ReturnType<typeof driftSpec>
        ) => {
          const file = path.join(dir, name);
          fs.writeFileSync(file, C.canonicalJson(spec), "utf8");
          return file;
        };
        const warmup = yield* runCli([
          "gate",
          "stateful-drift",
          writeSpec("warmup.json", driftSpec("pass", 0)),
          "--json",
        ]).pipe(Effect.provide(NodeServices.layer));
        assert.strictEqual(warmup.exitCode, 0);
        const warmupAb = process.memoryUsage().arrayBuffers;
        const schedule: ReadonlyArray<DriftCase> = [
          ...DRIFT_CASES,
          "pass",
          "boundaryNarrow",
          "violationOffset",
        ];
        const verdict = yield* checkTape({
          seed: 0xc11_0408,
          runs: 24,
          gen: (t) => ({
            kind: t.pick(schedule) ?? "pass",
            id: t.int(1, 20),
          }),
          prop: ({ kind, id }) =>
            Effect.gen(function* () {
              seen.add(kind);
              const file = writeSpec(
                `s-${kind}-${String(id)}.json`,
                driftSpec(kind, id)
              );
              if (kind === "concurrentPassAndViolation") {
                const violFile = writeSpec(
                  `s-conc-${String(id)}-v.json`,
                  driftSpec("violationOffset", id)
                );
                const [passRes, violRes] = yield* Effect.all(
                  [
                    runCli(["gate", "stateful-drift", file, "--json"]),
                    runCli(["gate", "stateful-drift", violFile, "--json"]),
                  ],
                  { concurrency: 2 }
                ).pipe(Effect.provide(NodeServices.layer));
                assert.strictEqual(passRes.exitCode, 0);
                assert.strictEqual(violRes.exitCode, 2);
                assert.strictEqual(
                  driftVerdictTag(passRes.gate?.verdict),
                  "PASS_SEALED"
                );
                assert.strictEqual(
                  driftVerdictTag(violRes.gate?.verdict),
                  "IMPL_VIOLATION"
                );
                return;
              }
              const exp = expectedDrift(kind);
              const res = yield* runCli([
                "gate",
                "stateful-drift",
                file,
                "--json",
              ]).pipe(Effect.provide(NodeServices.layer));
              assert.strictEqual(res.exitCode, exp.exitCode);
              if (exp.verdict !== undefined) {
                assert.strictEqual(
                  driftVerdictTag(res.gate?.verdict),
                  exp.verdict
                );
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.sameMembers([...seen], [...DRIFT_CASES]);
        const growthBytes = process.memoryUsage().arrayBuffers - warmupAb;
        assert.isBelow(growthBytes, 64 * 1024 * 1024);
      } finally {
        fs.rmSync(dir, { recursive: true, force: true });
      }
    }),
  60_000
);

const RECOVERY_CASES = [
  "cleanUnsatAndSat",
  "syncAbortOptimizeFromString",
  "decRefErrorOnUnsatOptimizeDecRef",
  "paramsDecRefThrowOnUnsat",
  "delConfigThrow",
  "delContextThrowOnUnsat",
  "forcedTimeoutUnknown",
  "activeInterruptAndQueuedCancel",
] as const;

type RecoveryCase = (typeof RECOVERY_CASES)[number];

const UNSAT_SMT =
  "(declare-const x0 Int)\n(assert (= x0 0))\n(assert (= x0 1))";
const SAT_SMT =
  "(declare-const x0 Int)\n(declare-const x1 Int)\n(assert (= x0 0))\n(assert (= x1 7))";
const recoveryErr = (e: unknown): string => {
  if (typeof e === "string") return e;
  if (e instanceof Error) return e.message;
  return String(e);
};

it.effect(
  "makeZ3Runner fails closed on WASM faults, cleanup errors, timeouts, and interrupts with clean recovery",
  () =>
    Effect.gen(function* () {
      let realApi: Z3LowLevel | undefined;
      let realNeedsFresh = false;
      let loadCount = 0;
      let fault: RecoveryCase | undefined;
      let injectedErrorCode = Z3_error_code.Z3_OK;
      let delContextCount = 0;
      let optDecRefCount = 0;
      let sortIncCount = 0;
      let sortDecCount = 0;
      const pinnedSortAsts = new Set<Z3_ast>();
      let enteredResolve: (() => void) | undefined;
      let releaseBlocked: (() => void) | undefined;
      let activeCheckInFlight = false;
      let delContextWhileInFlight = 0;
      let optDecRefWhileInFlight = 0;
      const runner = makeZ3Runner(async () => {
        loadCount += 1;
        if (realApi === undefined || realNeedsFresh) {
          realApi = await init();
          realNeedsFresh = false;
        }
        const base = realApi;
        const wrappedZ3: Z3LowLevel["Z3"] = {
          ...base.Z3,
          get_error_code: (ctx) =>
            injectedErrorCode !== Z3_error_code.Z3_OK
              ? injectedErrorCode
              : base.Z3.get_error_code(ctx),
          get_error_msg: (ctx, code) =>
            code === Z3_error_code.Z3_DEC_REF_ERROR
              ? "injected dec_ref error"
              : base.Z3.get_error_msg(ctx, code),
          sort_to_ast: (ctx, sort) => {
            const ast = base.Z3.sort_to_ast(ctx, sort);
            pinnedSortAsts.add(ast);
            return ast;
          },
          inc_ref: (ctx, ast) => {
            if (pinnedSortAsts.has(ast)) sortIncCount += 1;
            base.Z3.inc_ref(ctx, ast);
          },
          dec_ref: (ctx, ast) => {
            if (pinnedSortAsts.has(ast)) sortDecCount += 1;
            base.Z3.dec_ref(ctx, ast);
          },
          del_config: (cfg) => {
            if (fault === "delConfigThrow") {
              fault = undefined;
              throw new Error("injected del_config throw");
            }
            base.Z3.del_config(cfg);
          },
          params_dec_ref: (ctx, params) => {
            if (fault === "paramsDecRefThrowOnUnsat") {
              fault = undefined;
              throw new Error("injected params_dec_ref throw");
            }
            base.Z3.params_dec_ref(ctx, params);
          },
          optimize_from_string: (ctx, opt, smt) => {
            if (fault === "syncAbortOptimizeFromString") {
              fault = undefined;
              throw new Error("injected wasm abort");
            }
            base.Z3.optimize_from_string(ctx, opt, smt);
          },
          optimize_check: async (ctx, opt, assumptions) => {
            if (fault === "forcedTimeoutUnknown") {
              fault = undefined;
              return Z3_lbool.Z3_L_UNDEF;
            }
            if (fault === "activeInterruptAndQueuedCancel") {
              fault = undefined;
              activeCheckInFlight = true;
              enteredResolve?.();
              return new Promise<Z3_lbool>((resolve) => {
                releaseBlocked = () => resolve(Z3_lbool.Z3_L_UNDEF);
              });
            }
            return base.Z3.optimize_check(ctx, opt, assumptions);
          },
          optimize_dec_ref: (ctx, opt) => {
            optDecRefCount += 1;
            if (activeCheckInFlight) optDecRefWhileInFlight += 1;
            base.Z3.optimize_dec_ref(ctx, opt);
            if (fault === "decRefErrorOnUnsatOptimizeDecRef") {
              fault = undefined;
              injectedErrorCode = Z3_error_code.Z3_DEC_REF_ERROR;
            }
          },
          del_context: (ctx) => {
            delContextCount += 1;
            if (activeCheckInFlight) delContextWhileInFlight += 1;
            if (fault === "delContextThrowOnUnsat") {
              fault = undefined;
              throw new Error("injected del_context throw");
            }
            base.Z3.del_context(ctx);
          },
        };
        return { ...base, Z3: wrappedZ3 };
      });
      const verifyRecovery = Effect.gen(function* () {
        injectedErrorCode = Z3_error_code.Z3_OK;
        pinnedSortAsts.clear();
        const unsatRes = yield* runner(UNSAT_SMT, 1, 60_000, recoveryErr);
        assert.isNull(unsatRes);
        const beforeInc = sortIncCount;
        const beforeDec = sortDecCount;
        const satRes = yield* runner(SAT_SMT, 2, 60_000, recoveryErr);
        assert.deepStrictEqual(satRes, [0, 7]);
        assert.isAbove(sortIncCount, beforeInc);
        assert.strictEqual(sortIncCount - beforeInc, sortDecCount - beforeDec);
      });
      const runCase = (kind: RecoveryCase) =>
        Effect.gen(function* () {
          if (kind === "cleanUnsatAndSat") {
            yield* verifyRecovery;
            return;
          }
          if (kind === "activeInterruptAndQueuedCancel") {
            const loadsBefore = loadCount;
            const delBefore = delContextCount;
            const optDecBefore = optDecRefCount;
            activeCheckInFlight = false;
            delContextWhileInFlight = 0;
            optDecRefWhileInFlight = 0;
            const entered = new Promise<void>((resolve) => {
              enteredResolve = resolve;
            });
            fault = "activeInterruptAndQueuedCancel";
            const activeFiber = yield* Effect.forkChild(
              runner(UNSAT_SMT, 1, 60_000, recoveryErr)
            );
            yield* Effect.tryPromise({
              try: () => entered,
              catch: recoveryErr,
            });
            const queuedFiber = yield* Effect.forkChild(
              runner(UNSAT_SMT, 1, 60_000, recoveryErr)
            );
            yield* Effect.tryPromise({
              try: () =>
                new Promise<void>((resolve) => {
                  setTimeout(resolve, 20);
                }),
              catch: recoveryErr,
            });
            yield* Fiber.interrupt(queuedFiber);
            const queuedExit = yield* Fiber.await(queuedFiber);
            assert.isTrue(
              Exit.isFailure(queuedExit) &&
                Cause.hasInterruptsOnly(queuedExit.cause)
            );
            yield* Fiber.interrupt(activeFiber);
            activeCheckInFlight = false;
            releaseBlocked?.();
            releaseBlocked = undefined;
            realNeedsFresh = true;
            assert.strictEqual(delContextWhileInFlight, 0);
            assert.strictEqual(optDecRefWhileInFlight, 0);
            assert.strictEqual(delContextCount, delBefore);
            assert.strictEqual(optDecRefCount, optDecBefore);
            yield* verifyRecovery;
            assert.isAbove(loadCount, loadsBefore);
            return;
          }
          const loadsBefore = loadCount;
          const delBefore = delContextCount;
          fault = kind;
          const res = yield* Effect.result(
            runner(UNSAT_SMT, 1, 60_000, recoveryErr)
          );
          assert.isTrue(Result.isFailure(res));
          if (kind === "delConfigThrow") {
            assert.strictEqual(delContextCount, delBefore + 1);
          }
          if (kind !== "forcedTimeoutUnknown") realNeedsFresh = true;
          yield* verifyRecovery;
          if (kind === "forcedTimeoutUnknown") {
            assert.strictEqual(loadCount, loadsBefore);
          } else {
            assert.isAbove(loadCount, loadsBefore);
          }
        });
      yield* verifyRecovery;
      yield* runCase("delContextThrowOnUnsat");
      const seen = new Set<RecoveryCase>();
      const verdict = yield* checkTape({
        seed: 0xc11_0416,
        runs: RECOVERY_CASES.length,
        gen: (t) => ({
          kind:
            RECOVERY_CASES[t.int(0, RECOVERY_CASES.length - 1)] ??
            "cleanUnsatAndSat",
        }),
        prop: ({ kind }) =>
          Effect.gen(function* () {
            seen.add(kind);
            yield* runCase(kind);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      for (const kind of RECOVERY_CASES) {
        if (!seen.has(kind)) yield* runCase(kind);
      }
    }),
  60_000
);
