import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import {
  DEFAULT_BUG_REPLAY_MANIFEST_PATH,
  runBugReplayCli,
} from "../bug-replay.ts";
import {
  bugReplayOps,
  makeHoldoutEntry,
  makeSampleManifest,
  observedCheck,
  REPO_ROOT,
  sha256Hex,
} from "./support.fake.ts";

const { makeHoldoutManifest, withTempDir } = bugReplayOps;

const readUtf8 = (filePath: string): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(fs.readFileSync(filePath));

export const testHoldoutRedaction = () =>
  withTempDir("proofseam-holdout-redact-", (root) =>
    Effect.gen(function* () {
      const repoDir = path.join(root, "repo");
      const srcFull = path.join(root, "src-full");
      const srcEmpty = path.join(root, "src-empty");
      const privDir = path.join(root, "private");
      fs.mkdirSync(repoDir, { recursive: true });
      fs.mkdirSync(path.join(srcFull, "secret_dir"), { recursive: true });
      fs.mkdirSync(srcEmpty, { recursive: true });
      fs.mkdirSync(privDir, { recursive: true });

      const pubManifestPath = path.join(repoDir, "public.json");
      fs.writeFileSync(
        pubManifestPath,
        JSON.stringify(makeSampleManifest(), null, 2),
        "utf8"
      );

      const entry = makeHoldoutEntry();
      const targetPath = path.join(srcFull, entry.file);
      const originalBytes = Buffer.from(
        `HEADER\n${entry.find}\nFOOTER\n`,
        "utf8"
      );
      fs.writeFileSync(targetPath, originalBytes);

      const holdoutBytes = Buffer.from(
        JSON.stringify(makeHoldoutManifest(entry), null, 2),
        "utf8"
      );
      const holdoutPath = path.join(privDir, "holdout.json");
      fs.writeFileSync(holdoutPath, holdoutBytes);
      const digest = sha256Hex(holdoutBytes);

      const sentinels: ReadonlyArray<string> = [
        entry.id,
        entry.sourceRef,
        entry.file,
        entry.find,
        entry.replace,
        entry.oracle,
      ];

      const verdict = yield* exhaustive({
        axes: {
          mode: ["verify", "replay"] as const,
          outcome: [
            "pass",
            "missing_target",
            "check_crash",
            "survived",
          ] as const,
          json: [false, true] as const,
          details: [false, true] as const,
        },
        prop: (c) =>
          Effect.gen(function* () {
            if (
              c.mode === "verify" &&
              (c.outcome === "check_crash" || c.outcome === "survived")
            ) {
              return;
            }
            const srcDir =
              c.outcome === "missing_target" ? srcEmpty : srcFull;
            const argv: Array<string> = [
              c.mode,
              "--manifest",
              pubManifestPath,
              "--source-root",
              srcDir,
              "--holdout-manifest",
              holdoutPath,
              "--holdout-sha256",
              digest,
            ];
            if (c.mode === "replay") argv.push("--check-cmd", "check");
            if (c.json) argv.push("--json");
            if (c.details) argv.push("--holdout-details");

            const res = yield* runBugReplayCli({
              argv,
              repoRoot: repoDir,
              deps: {
                runCheck: ({ mutationId }) => {
                  if (mutationId === "") return observedCheck();
                  if (c.outcome === "check_crash") {
                    return Result.fail(
                      `boom ${entry.id} ${entry.file} ${entry.find}`
                    );
                  }
                  return observedCheck(
                    c.outcome === "survived" ? undefined : entry
                  );
                },
              },
            });

            const expectExit = c.outcome === "pass" ? 0 : 1;
            assert.strictEqual(res.exitCode, expectExit);

            const combined = `${res.stdout}${res.stderr}`;
            if (!c.details) {
              for (const sentinel of sentinels) {
                assert.strictEqual(
                  Str.includes(sentinel)(combined),
                  false,
                  `leaked ${sentinel} in ${c.mode}/${c.outcome}/json=${String(c.json)}`
                );
              }
              if (
                c.outcome === "pass" ||
                c.outcome === "survived" ||
                (c.mode === "verify" && c.outcome === "missing_target")
              ) {
                assert.strictEqual(Str.includes(digest)(res.stdout), true);
              }
            } else {
              assert.strictEqual(
                Str.includes(entry.id)(combined) ||
                  Str.includes(entry.file)(combined),
                true
              );
            }

            const liveBytes = fs.readFileSync(targetPath);
            assert.strictEqual(Buffer.compare(liveBytes, originalBytes), 0);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed");
    })
  );

export const testProcessLifecycles = () =>
  withTempDir("proofseam-lifecycle-", (root) =>
    Effect.gen(function* () {
      const src = path.join(root, "source");
      const tmp = path.join(root, "tmp");
      fs.mkdirSync(tmp);
      const entry = makeHoldoutEntry();
      const target = path.join(src, entry.file);
      fs.mkdirSync(path.dirname(target), { recursive: true });
      fs.writeFileSync(target, entry.find);
      const manifest = path.join(root, "private.json");
      fs.writeFileSync(manifest, JSON.stringify(makeHoldoutManifest(entry)));
      const victim = path.join(root, "victim");
      fs.writeFileSync(victim, "safe");
      const marker = path.join(root, "survived");
      const observed = JSON.stringify([entry.ladder, entry.oracle]);
      const mutateOnly = `grep -q '${entry.find}' '${entry.file}' && exit 0; `;
      const background = `(sleep 0.5; touch "$1") & `;
      const report = `printf '%s\\n' '${observed}' >&3; exit 1`;
      const cases = [
        ["false", 1],
        ["kill -TERM $$", 1],
        [mutateOnly + "exit 1", 1],
        [mutateOnly + "exit 127", 1],
        [mutateOnly + "kill -TERM $$", 1],
        [mutateOnly + Str.replace("WontHold", "WontCompile")(report), 1],
        [mutateOnly + Str.replace(entry.oracle, "other")(report), 1],
        [mutateOnly + background + "kill -INT $PPID; wait", 1],
        [mutateOnly + background + "kill -TERM $PPID; wait", 1],
        [mutateOnly + background + "wait", 1],
        [
          mutateOnly +
            `rm '${entry.file}'; ln -s "$2" '${entry.file}'; exit 1`,
          1,
        ],
        [mutateOnly + 'rm -rf secret_dir; ln -s "$3" secret_dir; exit 1', 1],
        [mutateOnly + "head -c 2097152 /dev/zero; " + report, 0],
      ] as const;
      for (const [script, expected] of cases) {
        const child = spawnSync(
          "bun",
          [
            "run",
            path.join(REPO_ROOT, "packages/ops/src/bug-replay.ts"),
            "replay",
            "--source-root",
            src,
            "--holdout-manifest",
            manifest,
            "--timeout-ms",
            "250",
            "--check-cmd",
            "/bin/sh",
            "--check-arg",
            "-c",
            "--check-arg",
            script,
            "--check-arg",
            "sh",
            "--check-arg",
            marker,
            "--check-arg",
            victim,
            "--check-arg",
            path.dirname(target),
          ],
          {
            cwd: REPO_ROOT,
            env: { ...process.env, TMPDIR: tmp },
            encoding: "utf8",
            timeout: 6000,
          }
        );
        assert.strictEqual(child.status, expected, script + child.stderr);
        assert.deepStrictEqual(fs.readdirSync(tmp), []);
        assert.strictEqual(readUtf8(target), entry.find);
        assert.strictEqual(readUtf8(victim), "safe");
        assert.isFalse(Str.includes(entry.oracle)(child.stderr + child.stdout));
      }
      const changed = yield* runBugReplayCli({
        argv: [
          "replay",
          "--manifest",
          path.join(REPO_ROOT, DEFAULT_BUG_REPLAY_MANIFEST_PATH),
          "--source-root",
          src,
          "--holdout-manifest",
          manifest,
          "--check-cmd",
          "check",
          "--holdout-details",
        ],
        deps: {
          runCheck: ({ mutationId }) => {
            if (mutationId === "") return observedCheck();
            fs.writeFileSync(target, "concurrent edit");
            return observedCheck(entry);
          },
        },
      });
      assert.strictEqual(changed.exitCode, 1);
      assert.include(changed.stderr, "source bytes changed");
      assert.strictEqual(readUtf8(target), "concurrent edit");
      yield* Effect.sleep(600);
      assert.isFalse(fs.existsSync(marker));
    })
  );
