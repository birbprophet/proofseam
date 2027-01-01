import * as fs from "node:fs";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { runBugReplayCli } from "../bug-replay.ts";
import {
  bugReplayOps,
  makeHoldoutEntry,
  makeSampleManifest,
  observedCheck,
  sha256Hex,
} from "./support.fake.ts";

const { makeHoldoutManifest, withTempDir } = bugReplayOps;

const readUtf8 = (filePath: string): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(fs.readFileSync(filePath));

export const testHoldoutPin = () =>
  withTempDir("proofseam-holdout-pin-", (root) =>
    Effect.gen(function* () {
      const repoDir = path.join(root, "repo");
      const srcDir = path.join(root, "source");
      const privDir = path.join(root, "private");
      fs.mkdirSync(repoDir, { recursive: true });
      fs.mkdirSync(path.join(srcDir, "secret_dir"), { recursive: true });
      fs.mkdirSync(privDir, { recursive: true });

      const pubManifestPath = path.join(repoDir, "public.json");
      fs.writeFileSync(
        pubManifestPath,
        JSON.stringify(makeSampleManifest(), null, 2),
        "utf8"
      );

      const entry = makeHoldoutEntry();
      const targetPath = path.join(srcDir, entry.file);
      const originalContent = `HEADER\n${entry.find}\nFOOTER\n`;
      fs.writeFileSync(targetPath, originalContent, "utf8");

      const holdoutBytes = Buffer.from(
        JSON.stringify(makeHoldoutManifest(entry), null, 2),
        "utf8"
      );
      const holdoutPath = path.join(privDir, "holdout.json");
      fs.writeFileSync(holdoutPath, holdoutBytes);
      const validDigest = sha256Hex(holdoutBytes);

      const holdoutWhitespacePath = path.join(privDir, "holdout-ws.json");
      fs.writeFileSync(
        holdoutWhitespacePath,
        Buffer.concat([holdoutBytes, Buffer.from("\n", "utf8")])
      );

      const verdict = yield* exhaustive({
        axes: {
          mode: ["verify", "replay"] as const,
          pin: [
            "none",
            "valid",
            "wrong",
            "malformed",
            "upper",
            "prefixed",
          ] as const,
          json: [false, true] as const,
        },
        prop: (c) =>
          Effect.gen(function* () {
            const argv: Array<string> = [
              c.mode,
              "--manifest",
              pubManifestPath,
              "--source-root",
              srcDir,
              "--holdout-manifest",
              holdoutPath,
            ];
            if (c.pin === "valid") argv.push("--holdout-sha256", validDigest);
            if (c.pin === "wrong")
              argv.push("--holdout-sha256", Str.repeat(64)("0"));
            if (c.pin === "malformed")
              argv.push("--holdout-sha256", "not-a-digest");
            if (c.pin === "upper")
              argv.push("--holdout-sha256", Str.toUpperCase(validDigest));
            if (c.pin === "prefixed")
              argv.push("--holdout-sha256", `sha256:${validDigest}`);
            if (c.mode === "replay") argv.push("--check-cmd", "check");
            if (c.json) argv.push("--json");

            const res = yield* runBugReplayCli({
              argv,
              repoRoot: repoDir,
              deps: {
                runCheck: ({ mutationId }) =>
                  observedCheck(mutationId === "" ? undefined : entry),
              },
            });
            const expectOk = c.pin === "none" || c.pin === "valid";
            let expectedExit = 2;
            if (expectOk) expectedExit = 0;
            else if (c.pin === "wrong") expectedExit = 1;
            assert.strictEqual(res.exitCode, expectedExit);
            if (expectOk) {
              assert.strictEqual(Str.includes(validDigest)(res.stdout), true);
            } else {
              assert.strictEqual(res.stdout, "");
              assert.strictEqual(Str.includes(entry.id)(res.stderr), false);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed");

      const wsMismatch = yield* runBugReplayCli({
        argv: [
          "verify",
          "--manifest",
          pubManifestPath,
          "--source-root",
          srcDir,
          "--holdout-manifest",
          holdoutWhitespacePath,
          "--holdout-sha256",
          validDigest,
        ],
        repoRoot: repoDir,
      });
      assert.strictEqual(wsMismatch.exitCode, 1);

      assert.strictEqual(readUtf8(targetPath), originalContent);
    })
  );

export const testHoldoutOverlap = () =>
  withTempDir("proofseam-holdout-overlap-", (root) =>
    Effect.gen(function* () {
      const repoDir = path.join(root, "repo");
      const srcDir = path.join(root, "source");
      const privDir = path.join(root, "private");
      fs.mkdirSync(repoDir, { recursive: true });
      fs.mkdirSync(path.join(srcDir, "src"), { recursive: true });
      fs.mkdirSync(path.join(srcDir, "secret_dir"), { recursive: true });
      fs.mkdirSync(privDir, { recursive: true });

      const pubManifest = makeSampleManifest();
      const pubManifestPath = path.join(repoDir, "public.json");
      fs.writeFileSync(
        pubManifestPath,
        JSON.stringify(pubManifest, null, 2),
        "utf8"
      );
      const pubFirst = pubManifest.mutations[0];
      const baseHoldout = makeHoldoutEntry();
      fs.writeFileSync(
        path.join(srcDir, pubFirst.file),
        `HEADER\n${pubFirst.find}\nFOOTER\n`,
        "utf8"
      );
      fs.writeFileSync(
        path.join(srcDir, baseHoldout.file),
        `HEADER\n${baseHoldout.find}\nFOOTER\n`,
        "utf8"
      );

      const verdict = yield* exhaustive({
        axes: {
          mode: ["verify", "replay"] as const,
          overlap: [
            "none",
            "same_id",
            "same_mutation",
            "different_replace",
          ] as const,
        },
        prop: (c) =>
          Effect.gen(function* () {
            let entry = baseHoldout;
            if (c.overlap === "same_id") {
              entry = makeHoldoutEntry({ id: pubFirst.id });
            } else if (c.overlap === "same_mutation") {
              entry = makeHoldoutEntry({
                id: "priv-dup-mut-9a1b",
                file: pubFirst.file,
                find: pubFirst.find,
                replace: pubFirst.replace,
              });
            } else if (c.overlap === "different_replace") {
              entry = makeHoldoutEntry({
                id: "priv-diff-rep-2c3d",
                file: pubFirst.file,
                find: pubFirst.find,
                replace: "OTHER_VAL=9",
              });
            }
            const hPath = path.join(privDir, `${c.mode}-${c.overlap}.json`);
            fs.writeFileSync(
              hPath,
              JSON.stringify(makeHoldoutManifest(entry), null, 2),
              "utf8"
            );
            const argv: Array<string> = [
              c.mode,
              "--manifest",
              pubManifestPath,
              "--source-root",
              srcDir,
              "--holdout-manifest",
              hPath,
            ];
            if (c.mode === "replay") argv.push("--check-cmd", "check");
            const res = yield* runBugReplayCli({
              argv,
              repoRoot: repoDir,
              deps: {
                runCheck: ({ mutationId }) =>
                  observedCheck(mutationId === "" ? undefined : entry),
              },
            });
            const expectOk =
              c.overlap === "none" || c.overlap === "different_replace";
            assert.strictEqual(res.exitCode, expectOk ? 0 : 1);
            if (!expectOk) {
              assert.strictEqual(Str.includes(entry.id)(res.stderr), false);
              assert.strictEqual(Str.includes(entry.file)(res.stderr), false);
              assert.strictEqual(Str.includes(entry.find)(res.stderr), false);
              assert.strictEqual(
                Str.includes(entry.replace)(res.stderr),
                false
              );
              assert.strictEqual(Str.includes(entry.oracle)(res.stderr), false);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed");
    })
  );
