import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  makeValidWorkflowYaml,
  type GovernanceEvalContext,
} from "./fixtures.fake.ts";
import { assertGovernanceEvalTape } from "./governance-eval-tape.fake.ts";
import { assertGovernanceHardeningA } from "./governance-hardening-a.fake.ts";
import { assertGovernanceHardeningB } from "./governance-hardening-b.fake.ts";

const INVALID_GOVERNANCE_PATHS = [
  "",
  "/AGENTS.md",
  "../AGENTS.md",
  "skills/../AGENTS.md",
  "./AGENTS.md",
  "skills/./SKILL.md",
  "skills//SKILL.md",
  "skills/",
  "skills\\SKILL.md",
  "C:/AGENTS.md",
  "AGENTS.md\0",
  "AGENTS.md\n",
  "a\u0080b",
  "a\u0085b",
  "a\u009fb",
  "__proto__",
  "constructor",
  "prototype",
  "skills/__proto__/SKILL.md",
] as const;

const INVALID_GOVERNANCE_DIGESTS = [
  "",
  Str.repeat(63)("a"),
  Str.repeat(65)("a"),
  Str.repeat(64)("A"),
  `sha256:${Str.repeat(64)("a")}`,
  `${Str.repeat(63)("a")}g`,
] as const;

const GOVERNANCE_DIFF_FAULTS = [
  "identical",
  "additiveFromOmitted",
  "additiveExtraEntry",
  "removedEntry",
  "removedAllEntries",
  "changedDigest",
  "duplicateInBase",
  "duplicateInHead",
  "forbiddenInBase",
  "forbiddenInHead",
] as const;
type GovernanceDiffFault = (typeof GOVERNANCE_DIFF_FAULTS)[number];

export const registerGovernanceTests = (): void => {
  it.effect(
    "contract-lock preserves legacy manifests without governanceFiles and validates governance paths and digests",
    () =>
      Effect.gen(function* () {
        const repoRoot = path.resolve(import.meta.dirname, "../../../../..");
        const raw = new TextDecoder("utf-8", { fatal: true }).decode(
          fs.readFileSync(path.join(repoRoot, ".github/contract-lock.json"))
        );
        const decoded = C.decodeContractLockManifestJson(raw);
        assert(Result.isSuccess(decoded));
        assert.isDefined(decoded.success.governanceFiles);
        const legacyJson = JSON.stringify({
          schemaVersion: decoded.success.schemaVersion,
          workflows: decoded.success.workflows,
          invariants: decoded.success.invariants,
          manifestDigest: C.computeContractLockDigest({
            schemaVersion: decoded.success.schemaVersion,
            workflows: decoded.success.workflows,
            invariants: decoded.success.invariants,
          }),
        });
        const legacyDecoded = C.decodeContractLockManifestJson(legacyJson);
        assert(Result.isSuccess(legacyDecoded));
        assert.isUndefined(legacyDecoded.success.governanceFiles);
        assert.strictEqual(
          C.computeContractLockDigest({
            schemaVersion: legacyDecoded.success.schemaVersion,
            workflows: legacyDecoded.success.workflows,
            invariants: legacyDecoded.success.invariants,
          }),
          legacyDecoded.success.manifestDigest
        );
        const legacy = yield* Effect.fromResult(
          C.makeContractLockManifest({
            workflows: legacyDecoded.success.workflows,
            invariants: legacyDecoded.success.invariants,
          })
        );
        assert.strictEqual(
          legacy.manifestDigest,
          legacyDecoded.success.manifestDigest
        );
        const legacyEval = C.evaluateContractLock({
          manifest: legacy,
          workflows: Rec.fromEntries(
            Arr.map(legacy.workflows, (w) => [
              w.path,
              new TextDecoder("utf-8", { fatal: true }).decode(
                fs.readFileSync(path.join(repoRoot, w.path))
              ),
            ])
          ),
        });
        assert.isUndefined(legacyEval.checkedGovernanceFiles);

        const sha = C.computeGovernanceSha256("policy v1\n");
        assert.match(sha, /^[0-9a-f]{64}$/u);

        for (const badPath of INVALID_GOVERNANCE_PATHS) {
          const res = C.makeContractLockManifest({
            governanceFiles: [{ path: badPath, sha256: sha }],
          });
          assert.isTrue(Result.isFailure(res), `Expected bad path ${badPath}`);
        }
        for (const badDigest of INVALID_GOVERNANCE_DIGESTS) {
          const res = C.makeContractLockManifest({
            governanceFiles: [{ path: "AGENTS.md", sha256: badDigest }],
          });
          assert.isTrue(
            Result.isFailure(res),
            `Expected bad digest ${badDigest}`
          );
        }

        const tooMany = Arr.makeBy(C.MAX_GOVERNANCE_FILES + 1, (i) => ({
          path: `skills/s${Str.padStart(4, "0")(String(i))}/SKILL.md`,
          sha256: sha,
        }));
        assert.isTrue(
          Result.isFailure(
            C.makeContractLockManifest({ governanceFiles: tooMany })
          )
        );
      })
  );

  it.effect(
    "contract-lock evaluates governanceFiles fail-closed with permutation-invariant diagnostics and digests",
    () =>
      Effect.gen(function* () {
        const agentsText = "# AGENTS\n";
        const secText = "# SECURITY\n";
        const agentsSha = C.computeGovernanceSha256(agentsText);
        const secSha = C.computeGovernanceSha256(secText);
        const driftedSha = C.computeGovernanceSha256("# TAMPERED\n");
        const wfPath = ".github/workflows/ci.yml";
        const wfYaml = makeValidWorkflowYaml("gate");
        const wfRule: C.WorkflowContractRule = {
          id: "ci",
          path: wfPath,
          maxPermissions: { contents: "read" },
          requireExplicitWorkflowPermissions: true,
          requireExplicitJobPermissions: true,
          requiredConcurrencyGroupPatterns: ["github.workflow"],
          requireCancelInProgress: true,
          requirePinnedActionShas: true,
          requiredJobs: ["gate"],
        };
        const baseManifest = yield* Effect.fromResult(
          C.makeContractLockManifest({
            workflows: [wfRule],
            governanceFiles: [
              { path: "SECURITY.md", sha256: secSha },
              { path: "AGENTS.md", sha256: agentsSha },
            ],
          })
        );
        assert.deepStrictEqual(
          Arr.map(baseManifest.governanceFiles ?? [], (g) => g.path),
          ["AGENTS.md", "SECURITY.md"]
        );

        const m1 = yield* Effect.fromResult(
          C.makeContractLockManifest({
            workflows: [wfRule],
            governanceFiles: [
              { path: "AGENTS.md", sha256: agentsSha },
              { path: "SECURITY.md", sha256: secSha },
            ],
          })
        );
        const ctx: GovernanceEvalContext = {
          agentsText,
          secText,
          agentsSha,
          secSha,
          driftedSha,
          wfPath,
          wfYaml,
          wfRule,
          baseManifest,
          m1,
        };
        yield* assertGovernanceEvalTape(ctx);
        yield* assertGovernanceHardeningA(ctx);
        yield* assertGovernanceHardeningB(ctx);
      }),
    30_000
  );

  it.effect(
    "diffContractLockManifests enforces monotonic preservation of governanceFiles",
    () =>
      Effect.gen(function* () {
        const shaA = C.computeGovernanceSha256("agents v1\n");
        const shaB = C.computeGovernanceSha256("security v1\n");
        const shaC = C.computeGovernanceSha256("agents v2\n");
        const wfRule: C.WorkflowContractRule = {
          id: "ci",
          path: ".github/workflows/ci.yml",
          maxPermissions: { contents: "read" },
          requireExplicitWorkflowPermissions: true,
          requireExplicitJobPermissions: true,
          requiredConcurrencyGroupPatterns: ["github.workflow"],
          requireCancelInProgress: true,
          requirePinnedActionShas: true,
          requiredJobs: ["gate"],
        };
        const baseWithGov = yield* Effect.fromResult(
          C.makeContractLockManifest({
            workflows: [wfRule],
            governanceFiles: [
              { path: "AGENTS.md", sha256: shaA },
              { path: "SECURITY.md", sha256: shaB },
            ],
          })
        );
        const baseNoGov = yield* Effect.fromResult(
          C.makeContractLockManifest({ workflows: [wfRule] })
        );
        const seen = new Set<GovernanceDiffFault>();
        const verdict = yield* checkTape({
          seed: 0x342_d1ff,
          runs: 120,
          gen: (t) => ({
            fault: t.pick(GOVERNANCE_DIFF_FAULTS) ?? "identical",
          }),
          prop: ({ fault }) =>
            Effect.gen(function* () {
              seen.add(fault);
              if (fault === "identical") {
                const res = C.diffContractLockManifests({
                  base: baseWithGov,
                  head: baseWithGov,
                });
                assert.isTrue(res.accepted);
                return;
              }
              if (fault === "additiveFromOmitted") {
                const res = C.diffContractLockManifests({
                  base: baseNoGov,
                  head: baseWithGov,
                });
                assert.isTrue(res.accepted);
                return;
              }
              if (fault === "additiveExtraEntry") {
                const head = yield* Effect.fromResult(
                  C.makeContractLockManifest({
                    workflows: [wfRule],
                    governanceFiles: [
                      { path: "AGENTS.md", sha256: shaA },
                      { path: "SECURITY.md", sha256: shaB },
                      { path: "skills/proofseam/SKILL.md", sha256: shaC },
                    ],
                  })
                );
                const res = C.diffContractLockManifests({
                  base: baseWithGov,
                  head,
                });
                assert.isTrue(res.accepted);
                return;
              }
              if (fault === "removedEntry") {
                const head = yield* Effect.fromResult(
                  C.makeContractLockManifest({
                    workflows: [wfRule],
                    governanceFiles: [{ path: "AGENTS.md", sha256: shaA }],
                  })
                );
                const res = C.diffContractLockManifests({
                  base: baseWithGov,
                  head,
                });
                assert.isFalse(res.accepted);
                assert.isTrue(
                  Arr.some(
                    res.violations,
                    (v) =>
                      v.code === "governance-lock-deleted" &&
                      v.target === "SECURITY.md"
                  )
                );
                return;
              }
              if (fault === "removedAllEntries") {
                const res = C.diffContractLockManifests({
                  base: baseWithGov,
                  head: baseNoGov,
                });
                assert.isFalse(res.accepted);
                assert.strictEqual(res.violations.length, 2);
                assert.isTrue(
                  Arr.every(
                    res.violations,
                    (v) => v.code === "governance-lock-deleted"
                  )
                );
                return;
              }
              if (fault === "changedDigest") {
                const head = yield* Effect.fromResult(
                  C.makeContractLockManifest({
                    workflows: [wfRule],
                    governanceFiles: [
                      { path: "AGENTS.md", sha256: shaC },
                      { path: "SECURITY.md", sha256: shaB },
                    ],
                  })
                );
                const res = C.diffContractLockManifests({
                  base: baseWithGov,
                  head,
                });
                assert.isFalse(res.accepted);
                assert.isTrue(
                  Arr.some(
                    res.violations,
                    (v) =>
                      v.code === "governance-lock-weakened" &&
                      v.target === "AGENTS.md"
                  )
                );
                return;
              }
              if (fault === "duplicateInBase" || fault === "duplicateInHead") {
                const dup = {
                  ...baseWithGov,
                  governanceFiles: [
                    { path: "AGENTS.md", sha256: shaA },
                    { path: "AGENTS.md", sha256: shaC },
                  ],
                };
                const res = C.diffContractLockManifests({
                  base: fault === "duplicateInBase" ? dup : baseWithGov,
                  head: fault === "duplicateInHead" ? dup : baseWithGov,
                });
                assert.isFalse(res.accepted);
                assert.strictEqual(
                  res.violations[0]?.code,
                  "duplicate-governance-path"
                );
                return;
              }
              const bad = {
                ...baseWithGov,
                constructor: { polluted: true },
              } as C.ContractLockManifest;
              const res = C.diffContractLockManifests({
                base: fault === "forbiddenInBase" ? bad : baseWithGov,
                head: fault === "forbiddenInHead" ? bad : baseWithGov,
              });
              assert.isFalse(res.accepted);
              assert.strictEqual(res.violations[0]?.code, "invalid-manifest");
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.sameMembers([...seen], [...GOVERNANCE_DIFF_FAULTS]);
      }),
    30_000
  );
};
