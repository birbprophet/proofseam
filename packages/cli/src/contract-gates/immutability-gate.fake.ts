import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { NodeServices } from "@effect/platform-node";
import { assert } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { verifyAgainstBaseReceipt } from "../contract-gates.ts";
import { runCli } from "../index.ts";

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

export const testImmutabilityGate = () =>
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
  });
