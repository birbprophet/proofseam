import { assert } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  GOVERNANCE_EVAL_FAULTS,
  type GovernanceEvalContext,
  type GovernanceEvalFault,
} from "./fixtures.fake.ts";

export const assertGovernanceEvalTape = (ctx: GovernanceEvalContext) =>
  Effect.gen(function* () {
    const {
      agentsText,
      secText,
      agentsSha,
      secSha,
      driftedSha,
      wfPath,
      wfYaml,
      wfRule,
      baseManifest,
    } = ctx;
    const seen = new Set<GovernanceEvalFault>();
    const verdict = yield* checkTape({
      seed: 0x342_e0a1,
      runs: 260,
      gen: (t) => ({
        fault: t.pick(GOVERNANCE_EVAL_FAULTS) ?? "compliant",
      }),
      prop: ({ fault }) =>
        Effect.sync(() => {
          seen.add(fault);
          const run = (m: C.ContractLockManifest, extra = {}) =>
            C.evaluateContractLock({
              manifest: m,
              workflows: { [wfPath]: wfYaml },
              governanceFileContents: {
                "AGENTS.md": agentsText,
                "SECURITY.md": secText,
              },
              ...extra,
            });
          let res: C.ContractLockVerdict;
          switch (fault) {
            case "compliant":
              res = run(baseManifest);
              assert.isTrue(res.accepted, JSON.stringify(res.violations));
              assert.deepStrictEqual(res.checkedGovernanceFiles, [
                "AGENTS.md",
                "SECURITY.md",
              ]);
              return;
            case "governanceOnly": {
              const only = C.makeContractLockManifest({
                governanceFiles: [{ path: "AGENTS.md", sha256: agentsSha }],
              });
              assert(Result.isSuccess(only));
              res = C.evaluateContractLock({
                manifest: only.success,
                governanceFileContents: { "AGENTS.md": agentsText },
              });
              assert.isTrue(res.accepted, JSON.stringify(res.violations));
              return;
            }
            case "statusPresentMatch":
              res = run(baseManifest, {
                governanceFileStatuses: {
                  "AGENTS.md": { status: "present", sha256: agentsSha },
                  "SECURITY.md": { status: "present", sha256: secSha },
                },
              });
              assert.isTrue(res.accepted, JSON.stringify(res.violations));
              return;
            case "statusPresentDrift":
              res = run(baseManifest, {
                governanceFileStatuses: {
                  "AGENTS.md": { status: "present", sha256: driftedSha },
                  "SECURITY.md": { status: "present", sha256: secSha },
                },
              });
              assert.isFalse(res.accepted);
              assert.isTrue(
                Arr.some(
                  res.violations,
                  (v) =>
                    v.code === "governance-digest-drift" &&
                    v.target === "AGENTS.md"
                )
              );
              return;
            case "digestDrift":
              res = run(baseManifest, {
                governanceFileContents: {
                  "AGENTS.md": "# TAMPERED\n",
                  "SECURITY.md": secText,
                },
              });
              assert.isFalse(res.accepted);
              assert.isTrue(
                Arr.some(
                  res.violations,
                  (v) => v.code === "governance-digest-drift"
                )
              );
              return;
            case "missingFile":
              res = run(baseManifest, {
                governanceFileContents: { "SECURITY.md": secText },
              });
              assert.isFalse(res.accepted);
              assert.isTrue(
                Arr.some(
                  res.violations,
                  (v) =>
                    v.code === "governance-file-missing" &&
                    v.target === "AGENTS.md"
                )
              );
              return;
            case "missingMap":
              res = C.evaluateContractLock({
                manifest: baseManifest,
                workflows: { [wfPath]: wfYaml },
              });
              assert.isFalse(res.accepted);
              assert.strictEqual(res.violations.length, 2);
              assert.isTrue(
                Arr.every(
                  res.violations,
                  (v) => v.code === "governance-file-missing"
                )
              );
              return;
            case "symlinkEscape":
              res = run(baseManifest, {
                governanceFileStatuses: {
                  "AGENTS.md": { status: "symlink-escape" },
                  "SECURITY.md": { status: "present", sha256: secSha },
                },
              });
              assert.isFalse(res.accepted);
              assert.isTrue(
                Arr.some(
                  res.violations,
                  (v) => v.code === "governance-symlink-escape"
                )
              );
              return;
            case "unreadable":
              res = run(baseManifest, {
                governanceFileStatuses: {
                  "AGENTS.md": { status: "unreadable" },
                  "SECURITY.md": { status: "present", sha256: secSha },
                },
              });
              assert.isFalse(res.accepted);
              assert.isTrue(
                Arr.some(
                  res.violations,
                  (v) => v.code === "governance-file-unreadable"
                )
              );
              return;
            case "oversizedStatus":
              res = run(baseManifest, {
                governanceFileStatuses: {
                  "AGENTS.md": { status: "oversized" },
                  "SECURITY.md": { status: "present", sha256: secSha },
                },
              });
              assert.isFalse(res.accepted);
              assert.isTrue(
                Arr.some(
                  res.violations,
                  (v) => v.code === "governance-file-oversized"
                )
              );
              return;
            case "oversizedContent":
              res = run(baseManifest, {
                governanceFileContents: {
                  "AGENTS.md": Str.repeat(C.MAX_GOVERNANCE_FILE_BYTES + 1)("x"),
                  "SECURITY.md": secText,
                },
              });
              assert.isFalse(res.accepted);
              assert.isTrue(
                Arr.some(
                  res.violations,
                  (v) => v.code === "governance-file-oversized"
                )
              );
              return;
            case "oversizedManifest": {
              const big = `${Str.repeat(C.MAX_CONTRACT_LOCK_MANIFEST_BYTES + 1)(" ")}${JSON.stringify(baseManifest)}`;
              const dec = C.decodeContractLockManifestJson(big);
              assert.isTrue(Result.isFailure(dec));
              if (Result.isFailure(dec))
                assert.include(dec.failure, "maximum size");
              return;
            }
            case "duplicatePath": {
              const dup = {
                ...baseManifest,
                governanceFiles: [
                  { path: "AGENTS.md", sha256: agentsSha },
                  { path: "AGENTS.md", sha256: driftedSha },
                  { path: "SECURITY.md", sha256: secSha },
                ],
              };
              res = C.evaluateContractLock({ manifest: dup });
              assert.isFalse(res.accepted);
              assert.strictEqual(
                res.violations[0]?.code,
                "duplicate-governance-path"
              );
              assert.strictEqual(res.violations[0]?.target, "AGENTS.md");
              assert.isTrue(
                Result.isFailure(
                  C.makeContractLockManifest({
                    governanceFiles: dup.governanceFiles,
                  })
                )
              );
              return;
            }
            case "duplicatePathJson": {
              const dup = {
                ...baseManifest,
                governanceFiles: [
                  { path: "SECURITY.md", sha256: secSha },
                  { path: "AGENTS.md", sha256: driftedSha },
                  { path: "AGENTS.md", sha256: agentsSha },
                ],
              };
              res = C.evaluateContractLockJson(
                JSON.stringify({ manifest: dup })
              );
              assert.isFalse(res.accepted);
              assert.strictEqual(
                res.violations[0]?.code,
                "duplicate-governance-path"
              );
              return;
            }
            case "protoKey": {
              const raw = `{"__proto__":{"polluted":true},"schemaVersion":"contract-lock/1","workflows":[],"invariants":[],"manifestDigest":"${baseManifest.manifestDigest}"}`;
              const dec = C.decodeContractLockManifestJson(raw);
              assert.isTrue(Result.isFailure(dec));
              if (Result.isFailure(dec))
                assert.include(dec.failure, "forbidden key");
              res = C.evaluateContractLockJson(`{"manifest":${raw}}`);
              assert.isFalse(res.accepted);
              assert.strictEqual(res.violations[0]?.code, "invalid-manifest");
              assert.include(res.violations[0]?.message ?? "", "forbidden");
              return;
            }
            case "constructorKey": {
              const parsed = C.parseStrictJson(
                JSON.stringify({ ...baseManifest, constructor: { bad: 1 } })
              );
              assert(Result.isSuccess(parsed));
              assert.isTrue(
                Result.isFailure(C.decodeContractLockManifest(parsed.success))
              );
              const evaluated = C.evaluateContractLockJson(
                JSON.stringify({ manifest: parsed.success })
              );
              assert.isFalse(evaluated.accepted);
              assert.include(
                evaluated.violations[0]?.message ?? "",
                "forbidden"
              );
              return;
            }
            case "prototypeKey": {
              const bad = {
                ...baseManifest,
                prototype: { polluted: true },
              } as C.ContractLockManifest;
              assert.isTrue(
                Result.isFailure(C.decodeContractLockManifest(bad))
              );
              res = C.evaluateContractLock({ manifest: bad });
              assert.isFalse(res.accepted);
              assert.strictEqual(res.violations[0]?.code, "invalid-manifest");
              assert.include(res.violations[0]?.message ?? "", "forbidden");
              return;
            }
            case "excessManifestKey": {
              const bad = {
                ...baseManifest,
                unexpected: true,
              } as C.ContractLockManifest;
              assert.isTrue(
                Result.isFailure(C.decodeContractLockManifest(bad))
              );
              return;
            }
            case "excessEntryKey": {
              assert.isTrue(
                Result.isFailure(
                  C.decodeContractLockManifest({
                    ...baseManifest,
                    governanceFiles: [
                      { path: "AGENTS.md", sha256: agentsSha, extra: 1 },
                    ],
                  })
                )
              );
              return;
            }
          }
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    assert.sameMembers([...seen], [...GOVERNANCE_EVAL_FAULTS]);
  });
