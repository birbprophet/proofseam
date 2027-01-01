import * as fs from "node:fs";
import * as path from "node:path";

import { NodeServices } from "@effect/platform-node";
import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { makeContractLockManifest, runCli } from "../index.ts";
import {
  GOV_AGENTS,
  inRepo,
  LOCK,
  lockCommandOps,
  lockOf,
  lockText,
  usageError,
} from "./fixtures.fake.ts";

const { gate, lock, put } = lockCommandOps;
const GOV_SKILL = "skills/proofseam/SKILL.md";

export const registerGovernancePinningTests = (): void => {
  it.effect(
    "lock pins governance files by SHA-256, rejects drift and symlinks on disk, and requires explicit --replace governance:PATH",
    () =>
      inRepo((root) =>
        Effect.gen(function* () {
          put(root, GOV_AGENTS, "# Agents v1\n");
          put(root, GOV_SKILL, "# Skill v1\n");
          const created = yield* lock(
            root,
            "--governance",
            GOV_SKILL,
            "--governance",
            GOV_AGENTS
          );
          assert.isTrue(created.ok, JSON.stringify(created.refusals));
          assert.deepStrictEqual(created.governanceFiles, [
            GOV_AGENTS,
            GOV_SKILL,
          ]);
          const manifest = lockOf(root);
          assert.deepStrictEqual(
            Arr.map(manifest.governanceFiles ?? [], (g) => g.path),
            [GOV_AGENTS, GOV_SKILL]
          );
          for (const g of manifest.governanceFiles ?? []) {
            assert.match(g.sha256, /^[0-9a-f]{64}$/u);
          }
          assert.isTrue((yield* lock(root, "--check")).ok);
          assert.strictEqual(yield* gate(root), 0);

          const baseFile = path.join(root, "base-gov.json");
          fs.writeFileSync(baseFile, lockText(root));
          assert.isTrue(
            (yield* lock(root, "--check", "--base-manifest", baseFile)).ok
          );

          assert.strictEqual(
            yield* usageError([
              "--check",
              "--governance",
              GOV_AGENTS,
              "--cwd",
              root,
            ]),
            "usage"
          );
          assert.strictEqual(
            yield* usageError([
              "--update",
              "--replace",
              "governance:absent.md",
              "--cwd",
              root,
            ]),
            "usage"
          );

          const before = lockText(root);
          put(root, GOV_AGENTS, "# Agents tampered\n");

          const driftedCheck = yield* lock(root, "--check");
          assert.isFalse(driftedCheck.ok);
          assert.include(
            Arr.join(driftedCheck.refusals, "\n"),
            "[governance-digest-drift]"
          );

          const spoofedEnvelope = path.join(root, "spoof-gov.json");
          fs.writeFileSync(
            spoofedEnvelope,
            JSON.stringify({
              manifest,
              governanceFileContents: {
                [GOV_AGENTS]: "# Agents v1\n",
                [GOV_SKILL]: "# Skill v1\n",
              },
              governanceFileStatuses: {
                [GOV_AGENTS]: {
                  status: "present",
                  sha256: manifest.governanceFiles?.[0]?.sha256,
                },
                [GOV_SKILL]: {
                  status: "present",
                  sha256: manifest.governanceFiles?.[1]?.sha256,
                },
              },
            })
          );
          const spoofedGate = yield* runCli([
            "gate",
            "contract-lock",
            spoofedEnvelope,
            "--cwd",
            root,
            "--json",
          ]);
          assert.strictEqual(spoofedGate.exitCode, 2);
          assert.include(spoofedGate.output, "governance-digest-drift");

          const updateWithoutReplace = yield* lock(
            root,
            "--update",
            "--governance",
            GOV_AGENTS
          );
          assert.isFalse(updateWithoutReplace.ok);
          assert.strictEqual(lockText(root), before);

          const relocked = yield* lock(
            root,
            "--update",
            "--replace",
            `governance:${GOV_AGENTS}`
          );
          assert.isTrue(relocked.ok, JSON.stringify(relocked.refusals));
          assert.notStrictEqual(
            lockOf(root).governanceFiles?.[0]?.sha256,
            manifest.governanceFiles?.[0]?.sha256
          );
          assert.strictEqual(
            lockOf(root).governanceFiles?.[1]?.sha256,
            manifest.governanceFiles?.[1]?.sha256
          );
          assert.isTrue((yield* lock(root, "--check")).ok);

          const weakenedCheck = yield* lock(
            root,
            "--check",
            "--base-manifest",
            baseFile
          );
          assert.isFalse(weakenedCheck.ok);
          assert.include(
            Arr.join(weakenedCheck.refusals, "\n"),
            "[governance-lock-weakened]"
          );

          fs.rmSync(path.join(root, GOV_AGENTS));
          const missingCheck = yield* lock(root, "--check");
          assert.isFalse(missingCheck.ok);
          assert.include(
            Arr.join(missingCheck.refusals, "\n"),
            "[governance-file-missing]"
          );

          fs.symlinkSync(
            path.join(root, GOV_SKILL),
            path.join(root, GOV_AGENTS)
          );
          const symlinkCheck = yield* lock(root, "--check");
          assert.isFalse(symlinkCheck.ok);
          assert.include(
            Arr.join(symlinkCheck.refusals, "\n"),
            "[governance-symlink-escape]"
          );

          const dupEnvelope = path.join(root, "dup-gov.json");
          fs.writeFileSync(
            dupEnvelope,
            JSON.stringify({
              manifest: {
                ...manifest,
                governanceFiles: [
                  ...(manifest.governanceFiles ?? []),
                  ...(manifest.governanceFiles ?? []).slice(0, 1),
                ],
              },
            })
          );
          const dupGate = yield* runCli([
            "gate",
            "contract-lock",
            dupEnvelope,
            "--cwd",
            root,
            "--json",
          ]);
          assert.strictEqual(dupGate.exitCode, 2);
          assert.include(dupGate.output, "duplicate-governance-path");

          const badPaths = [
            "../outside.md",
            "./AGENTS.md",
            "skills/../AGENTS.md",
            "/etc/passwd",
          ];
          for (const bad of badPaths) {
            const refused = yield* lock(root, "--update", "--governance", bad);
            assert.isFalse(refused.ok, bad);
          }

          const dirLink = path.join(root, "linked-dir");
          fs.symlinkSync(path.join(root, "skills"), dirLink);
          const linkedDirLock = yield* lock(
            root,
            "--update",
            "--governance",
            "linked-dir/proofseam/SKILL.md"
          );
          assert.isFalse(linkedDirLock.ok);
          assert.include(Arr.join(linkedDirLock.refusals, "\n"), "symlink");

          const beforeSelf = lockText(root);
          const selfDefault = yield* lock(
            root,
            "--update",
            "--governance",
            LOCK
          );
          assert.isFalse(selfDefault.ok);
          assert.include(
            Arr.join(selfDefault.refusals, "\n"),
            "destination manifest"
          );
          assert.strictEqual(lockText(root), beforeSelf);

          const customLockPath = path.join(root, "custom.lock.json");
          const selfCustom = yield* lock(
            root,
            "--manifest",
            customLockPath,
            "--governance",
            "custom.lock.json"
          );
          assert.isFalse(selfCustom.ok);
          assert.include(
            Arr.join(selfCustom.refusals, "\n"),
            "destination manifest"
          );
          assert.isFalse(fs.existsSync(customLockPath));

          const carriedSelf = yield* Effect.fromResult(
            makeContractLockManifest({
              workflows: lockOf(root).workflows,
              invariants: lockOf(root).invariants,
              governanceFiles: [
                ...(lockOf(root).governanceFiles ?? []),
                {
                  path: LOCK,
                  sha256: Str.repeat(64)("0"),
                },
              ],
            })
          );
          fs.writeFileSync(path.join(root, LOCK), JSON.stringify(carriedSelf));
          const carriedSelfUpdate = yield* lock(root, "--update");
          assert.isFalse(carriedSelfUpdate.ok);
          assert.include(
            Arr.join(carriedSelfUpdate.refusals, "\n"),
            "destination manifest"
          );
          assert.strictEqual(lockText(root), JSON.stringify(carriedSelf));
          fs.writeFileSync(path.join(root, LOCK), beforeSelf);

          assert.strictEqual(
            yield* usageError([
              "--governance",
              GOV_AGENTS,
              "--governance",
              GOV_AGENTS,
              "--cwd",
              root,
            ]),
            "usage"
          );
          assert.strictEqual(
            yield* usageError([
              "--governance",
              `./${GOV_AGENTS}`,
              "--governance",
              GOV_AGENTS,
              "--cwd",
              root,
            ]),
            "usage"
          );
          assert.strictEqual(
            yield* usageError([
              "--update",
              "--replace",
              `governance:${GOV_SKILL}`,
              "--replace",
              `governance:${GOV_SKILL}`,
              "--cwd",
              root,
            ]),
            "usage"
          );
        })
      ).pipe(Effect.provide(NodeServices.layer)),
    { timeout: 60_000 }
  );
};
