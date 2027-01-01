import * as fs from "node:fs";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { MAX_HOLDOUT_MANIFEST_BYTES, runBugReplayCli } from "../bug-replay.ts";
import {
  bugReplayOps,
  makeHoldoutEntry,
  makeSampleManifest,
} from "./support.fake.ts";

const { makeHoldoutManifest, withTempDir } = bugReplayOps;

export const testHoldoutRefusals = () =>
  withTempDir("proofseam-holdout-refusals-", (root) =>
    Effect.acquireUseRelease(
      Effect.sync(() => {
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
        fs.writeFileSync(
          path.join(srcDir, entry.file),
          `HEADER\n${entry.find}\nFOOTER\n`,
          "utf8"
        );
        const validJson = JSON.stringify(makeHoldoutManifest(entry), null, 2);
        const validFile = path.join(privDir, "valid.json");
        fs.writeFileSync(validFile, validJson, "utf8");

        const unreadableFile = path.join(privDir, "unreadable.json");
        fs.writeFileSync(unreadableFile, validJson, "utf8");
        fs.chmodSync(unreadableFile, 0o000);

        const hardlinkFile = path.join(privDir, "hardlink.json");
        fs.linkSync(validFile, hardlinkFile);
        const symlinkFile = path.join(privDir, "link.json");
        fs.symlinkSync(validFile, symlinkFile);

        const dirLinkToRepo = path.join(privDir, "repo-link");
        fs.symlinkSync(repoDir, dirLinkToRepo);
        const insideRepoFile = path.join(repoDir, "inside.json");
        fs.writeFileSync(insideRepoFile, validJson, "utf8");

        const insideSourceFile = path.join(srcDir, "inside-source.json");
        fs.writeFileSync(insideSourceFile, validJson, "utf8");

        const subDir = path.join(privDir, "subdir");
        fs.mkdirSync(subDir, { recursive: true });

        const oversizedFile = path.join(privDir, "oversized.json");
        fs.writeFileSync(
          oversizedFile,
          Buffer.alloc(MAX_HOLDOUT_MANIFEST_BYTES + 1, 0x20)
        );

        const emptyFile = path.join(privDir, "empty.json");
        fs.writeFileSync(emptyFile, "", "utf8");

        const emptyMutationsFile = path.join(privDir, "empty-muts.json");
        fs.writeFileSync(
          emptyMutationsFile,
          JSON.stringify({ version: 1, mutations: [] }),
          "utf8"
        );

        const badUtf8File = path.join(privDir, "bad-utf8.json");
        fs.writeFileSync(badUtf8File, Buffer.from([0xff, 0xfe, 0xfd]));

        const malformedJsonFile = path.join(privDir, "malformed.json");
        fs.writeFileSync(malformedJsonFile, "{bad json", "utf8");

        const dupKeyFile = path.join(privDir, "dup-key.json");
        fs.writeFileSync(
          dupKeyFile,
          `{"version":1,"version":1,"mutations":[${JSON.stringify(entry)}]}`,
          "utf8"
        );

        const unknownTopKeyFile = path.join(privDir, "unknown-top.json");
        fs.writeFileSync(
          unknownTopKeyFile,
          JSON.stringify({
            version: 1,
            extra: true,
            mutations: [entry],
          }),
          "utf8"
        );

        const unknownEntryKeyFile = path.join(privDir, "unknown-entry.json");
        fs.writeFileSync(
          unknownEntryKeyFile,
          JSON.stringify({
            version: 1,
            mutations: [{ ...entry, extra: true }],
          }),
          "utf8"
        );

        const dupIdFile = path.join(privDir, "dup-id.json");
        fs.writeFileSync(
          dupIdFile,
          JSON.stringify(makeHoldoutManifest(entry, entry)),
          "utf8"
        );

        const noopFile = path.join(privDir, "noop.json");
        fs.writeFileSync(
          noopFile,
          JSON.stringify(
            makeHoldoutManifest(makeHoldoutEntry({ replace: entry.find }))
          ),
          "utf8"
        );

        const traversalTargetFile = path.join(privDir, "traversal.json");
        fs.writeFileSync(
          traversalTargetFile,
          JSON.stringify(
            makeHoldoutManifest(makeHoldoutEntry({ file: "../escape.txt" }))
          ),
          "utf8"
        );

        const blankOracleFile = path.join(privDir, "blank-oracle.json");
        fs.writeFileSync(
          blankOracleFile,
          JSON.stringify(
            makeHoldoutManifest(makeHoldoutEntry({ oracle: "   " }))
          ),
          "utf8"
        );

        const labelled = path.join(privDir, "labelled.json");
        const labelledEntry = {
          ...entry,
          label: "equivalent-mutant",
          reason: "private-reason",
          review: "private-review",
        };
        fs.writeFileSync(
          labelled,
          JSON.stringify(makeHoldoutManifest(labelledEntry))
        );
        const survivedSoundnessFile = path.join(privDir, "survived.json");
        fs.writeFileSync(
          survivedSoundnessFile,
          JSON.stringify(
            makeHoldoutManifest(
              makeHoldoutEntry({ expectedOutcome: "survived" })
            )
          ),
          "utf8"
        );

        const paths = {
          missing: path.join(privDir, "does-not-exist.json"),
          unreadable: unreadableFile,
          hardlink: hardlinkFile,
          symlink: symlinkFile,
          symlink_dir_to_repo: path.join(dirLinkToRepo, "inside.json"),
          directory: subDir,
          oversized: oversizedFile,
          empty_file: emptyFile,
          empty_mutations: emptyMutationsFile,
          bad_utf8: badUtf8File,
          malformed_json: malformedJsonFile,
          duplicate_key: dupKeyFile,
          unknown_key: unknownTopKeyFile,
          unknown_entry_key: unknownEntryKeyFile,
          inside_repo: insideRepoFile,
          inside_source_root: insideSourceFile,
          duplicate_id: dupIdFile,
          noop_mutation: noopFile,
          traversal_target: traversalTargetFile,
          blank_oracle: blankOracleFile,
          labelled,
          survived_soundness: survivedSoundnessFile,
        };

        return {
          repoDir,
          srcDir,
          pubManifestPath,
          unreadableFile,
          entry,
          paths,
        };
      }),
      ({ repoDir, srcDir, pubManifestPath, entry, paths }) =>
        Effect.gen(function* () {
          const verdict = yield* exhaustive({
            axes: {
              caseKind: [
                "missing",
                "unreadable",
                "hardlink",
                "symlink",
                "symlink_dir_to_repo",
                "directory",
                "oversized",
                "empty_file",
                "empty_mutations",
                "bad_utf8",
                "malformed_json",
                "duplicate_key",
                "unknown_key",
                "unknown_entry_key",
                "inside_repo",
                "inside_source_root",
                "duplicate_id",
                "noop_mutation",
                "traversal_target",
                "blank_oracle",
                "labelled",
                "survived_soundness",
              ] as const,
            },
            prop: (c) =>
              Effect.gen(function* () {
                const target = paths[c.caseKind];
                const res = yield* runBugReplayCli({
                  argv: [
                    "verify",
                    "--manifest",
                    pubManifestPath,
                    "--source-root",
                    srcDir,
                    "--holdout-manifest",
                    target,
                  ],
                  repoRoot: repoDir,
                });
                assert.strictEqual(res.exitCode, 1, c.caseKind);
                assert.notInclude(res.stderr, "private-reason");
                assert.strictEqual(res.stdout, "", c.caseKind);
                assert.strictEqual(
                  Str.includes(entry.id)(res.stderr),
                  false,
                  c.caseKind
                );
                assert.strictEqual(
                  Str.includes(entry.file)(res.stderr),
                  false,
                  c.caseKind
                );
                assert.strictEqual(
                  Str.includes(entry.find)(res.stderr),
                  false,
                  c.caseKind
                );
                assert.strictEqual(
                  Str.includes(entry.replace)(res.stderr),
                  false,
                  c.caseKind
                );
                assert.strictEqual(
                  Str.includes(entry.oracle)(res.stderr),
                  false,
                  c.caseKind
                );
              }),
          });
          assert.strictEqual(verdict._tag, "Passed");

          const pinOnly = yield* runBugReplayCli({
            argv: [
              "verify",
              "--manifest",
              pubManifestPath,
              "--source-root",
              srcDir,
              "--holdout-sha256",
              Str.repeat(64)("a"),
            ],
            repoRoot: repoDir,
          });
          assert.strictEqual(pinOnly.exitCode, 2);
        }),
      ({ unreadableFile }) =>
        Effect.sync(() => {
          fs.chmodSync(unreadableFile, 0o644);
        })
    )
  );
