import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  auditTcbManifest,
  checkTcbManifest,
  evaluateTcbEntry,
  MANIFEST_FILE,
  TRUST_ROOT_RULES,
} from "../tcb-manifest-guard/check.ts";
import {
  MAX_TCB_FILE_BYTES,
  MAX_TCB_MANIFEST_BYTES,
  parseTcbManifest,
  type TcbManifest,
} from "../tcb-manifest-guard/schema.ts";
import {
  decodeText,
  expectFailure,
  expectSuccess,
  makeManifestText,
  TIMEOUT,
} from "./shared.fake.ts";

const withTempDir = <A>(fn: (dir: string) => A): A => {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-tcb-"));
  try {
    return fn(dir);
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
};

const seedTrustRootDirs = (root: string): void => {
  for (const rule of TRUST_ROOT_RULES) {
    fs.mkdirSync(path.join(root, rule.dir), { recursive: true });
  }
};

const writeFiles = (
  root: string,
  files: Readonly<Record<string, string | Buffer>>
): void => {
  for (const [rel, content] of Rec.toEntries(files)) {
    const full = path.join(root, rel);
    fs.mkdirSync(path.dirname(full), { recursive: true });
    fs.writeFileSync(full, content);
  }
};

const weakenedIgnoreMarkerDrift = (): ReadonlyArray<string> => [];

const weakenedSkipMissingFiles = (
  manifest: TcbManifest,
  sources: ReadonlyMap<string, string>
): ReadonlyArray<string> => {
  const problems: Array<string> = [];
  for (const entry of manifest.files) {
    const content = sources.get(entry.path);
    if (content === undefined) {
      continue;
    }
    problems.push(...evaluateTcbEntry({ entry, content }));
  }
  return problems;
};

const weakenedAllowSymlinks = (root: string): boolean => {
  const manifestPath = path.join(root, MANIFEST_FILE);
  if (!fs.existsSync(manifestPath)) {
    return false;
  }
  const parsed = parseTcbManifest(decodeText(fs.readFileSync(manifestPath)));
  if (Result.isFailure(parsed)) {
    return false;
  }
  for (const entry of parsed.success.files) {
    const full = path.join(root, entry.path);
    if (!fs.existsSync(full)) {
      return false;
    }
    const content = decodeText(fs.readFileSync(full));
    if (evaluateTcbEntry({ entry, content }).length > 0) {
      return false;
    }
  }
  return true;
};

it.effect(
  "refuses missing, unreadable, oversized, unpinned trust-root, directory, invalid-UTF8, and symlinked TCB files and refutes weakened guard variants",
  () =>
    Effect.sync(() => {
      withTempDir((tmp) => {
        const cleanManifest = makeManifestText({
          version: 1,
          files: [{ path: "lean/a.lean", language: "lean", markers: {} }],
        });
        assert.strictEqual(checkTcbManifest(tmp).exitCode, 1);

        seedTrustRootDirs(tmp);
        writeFiles(tmp, {
          [MANIFEST_FILE]: cleanManifest,
          "lean/a.lean": "def a : Nat := 1\ndef b : Nat := 2\n",
        });
        assert.strictEqual(checkTcbManifest(tmp).exitCode, 0);

        writeFiles(tmp, {
          "lean/.lake/packages/assay/Assay.lean": "def assayOk : Nat := 0\n",
        });
        assert.strictEqual(checkTcbManifest(tmp).exitCode, 0);

        writeFiles(tmp, {
          "lean/Proofseam/Extra.lean": "def extra : Nat := 0\n",
        });
        const extraUnpinned = checkTcbManifest(tmp);
        assert.strictEqual(extraUnpinned.exitCode, 1);
        assert.match(
          extraUnpinned.text,
          /lean\/Proofseam\/Extra\.lean: unpinned trust-root file/u
        );
        fs.rmSync(path.join(tmp, "lean/Proofseam"), {
          recursive: true,
          force: true,
        });
        fs.rmSync(path.join(tmp, "lean/.lake"), {
          recursive: true,
          force: true,
        });

        writeFiles(tmp, {
          "lean/unpinned.lean": "def x : Nat := 0\n",
        });
        const unpinned = checkTcbManifest(tmp);
        assert.strictEqual(unpinned.exitCode, 1);
        assert.match(unpinned.text, /unpinned trust-root file/u);
        fs.unlinkSync(path.join(tmp, "lean/unpinned.lean"));

        const hotPathManifest = makeManifestText({
          version: 1,
          files: [
            {
              path: "rust/proofseam-kcheck-core/src/nbe/value.rs",
              language: "rust",
              markers: {},
            },
          ],
        });
        writeFiles(tmp, {
          [MANIFEST_FILE]: hotPathManifest,
          "rust/proofseam-kcheck-core/src/nbe/value.rs": "pub struct V;\n",
        });
        const hotLocked = checkTcbManifest(tmp);
        assert.strictEqual(hotLocked.exitCode, 1);
        assert.match(
          hotLocked.text,
          /excluded hot-path file must not be pinned/u
        );
        fs.unlinkSync(
          path.join(tmp, "rust/proofseam-kcheck-core/src/nbe/value.rs")
        );

        const hotSubdirManifest = makeManifestText({
          version: 1,
          files: [
            {
              path: "rust/proofseam-kcheck-core/src/nbe/check/apply.rs",
              language: "rust",
              markers: {},
            },
          ],
        });
        writeFiles(tmp, {
          [MANIFEST_FILE]: hotSubdirManifest,
          "rust/proofseam-kcheck-core/src/nbe/check/apply.rs":
            "pub fn apply() {}\n",
        });
        const hotSubdirLocked = checkTcbManifest(tmp);
        assert.strictEqual(hotSubdirLocked.exitCode, 1);
        assert.match(
          hotSubdirLocked.text,
          /excluded directory file must not be pinned/u
        );
        fs.rmSync(path.join(tmp, "rust/proofseam-kcheck-core/src/nbe/check"), {
          recursive: true,
          force: true,
        });
        writeFiles(tmp, { [MANIFEST_FILE]: cleanManifest });

        writeFiles(tmp, {
          [MANIFEST_FILE]:
            Str.repeat(" ", 2 * MAX_TCB_MANIFEST_BYTES) + cleanManifest,
        });
        const oversizedManifest = checkTcbManifest(tmp);
        assert.strictEqual(oversizedManifest.exitCode, 1);
        assert.match(oversizedManifest.text, /maximum size/u);
        writeFiles(tmp, { [MANIFEST_FILE]: cleanManifest });

        writeFiles(tmp, {
          "lean/a.lean": Str.repeat("a", 2 * MAX_TCB_FILE_BYTES),
        });
        const oversizedFile = checkTcbManifest(tmp);
        assert.strictEqual(oversizedFile.exitCode, 1);
        assert.match(oversizedFile.text, /maximum size/u);

        const parsed = expectSuccess(parseTcbManifest(cleanManifest));

        const markerSource = "unsafe def a : Nat := 1\n";
        writeFiles(tmp, { "lean/a.lean": markerSource });
        const markerDrift = checkTcbManifest(tmp);
        assert.strictEqual(markerDrift.exitCode, 1);
        assert.match(markerDrift.text, /marker 'unsafe'/u);
        assert.deepStrictEqual(
          weakenedIgnoreMarkerDrift(),
          [],
          "weakenedIgnoreMarkerDrift must accept the counterexample that real guard rejects"
        );

        fs.unlinkSync(path.join(tmp, "lean/a.lean"));
        const missing = checkTcbManifest(tmp);
        assert.strictEqual(missing.exitCode, 1);
        assert.match(missing.text, /unreadable file/u);
        assert.deepStrictEqual(
          weakenedSkipMissingFiles(parsed, new Map()),
          [],
          "weakenedSkipMissingFiles must accept the counterexample that real guard rejects"
        );

        fs.mkdirSync(path.join(tmp, "lean/a.lean"));
        const asDir = checkTcbManifest(tmp);
        assert.strictEqual(asDir.exitCode, 1);
        assert.match(asDir.text, /not a regular file/u);
        fs.rmdirSync(path.join(tmp, "lean/a.lean"));

        fs.writeFileSync(
          path.join(tmp, "lean/a.lean"),
          Buffer.from([0xff, 0xfe])
        );
        const badUtf8 = checkTcbManifest(tmp);
        assert.strictEqual(badUtf8.exitCode, 1);
        assert.match(badUtf8.text, /invalid UTF-8/u);
        fs.unlinkSync(path.join(tmp, "lean/a.lean"));

        withTempDir((outside) => {
          const target = path.join(outside, "target.lean");
          fs.writeFileSync(target, "def a : Nat := 1\n");
          fs.symlinkSync(target, path.join(tmp, "lean/a.lean"));
          const symFile = checkTcbManifest(tmp);
          assert.strictEqual(symFile.exitCode, 1);
          assert.match(symFile.text, /symbolic link is not allowed/u);
          assert.isTrue(
            weakenedAllowSymlinks(tmp),
            "weakenedAllowSymlinks must accept the counterexample that real guard rejects"
          );
          fs.unlinkSync(path.join(tmp, "lean/a.lean"));

          fs.mkdirSync(path.join(outside, "dir"));
          fs.writeFileSync(
            path.join(outside, "dir/a.ts"),
            "export const a = 1;\n"
          );
          fs.symlinkSync(path.join(outside, "dir"), path.join(tmp, "src"));
          const dirLinkManifest = makeManifestText({
            version: 1,
            files: [{ path: "src/a.ts", language: "ts", markers: {} }],
          });
          writeFiles(tmp, { [MANIFEST_FILE]: dirLinkManifest });
          const symDir = checkTcbManifest(tmp);
          assert.strictEqual(symDir.exitCode, 1);
          assert.match(symDir.text, /symbolic link is not allowed/u);
          fs.unlinkSync(path.join(tmp, "src"));
          writeFiles(tmp, { [MANIFEST_FILE]: cleanManifest });

          fs.symlinkSync(
            path.join(outside, "dir"),
            path.join(tmp, "lean/linked")
          );
          const symTrustDir = checkTcbManifest(tmp);
          assert.strictEqual(symTrustDir.exitCode, 1);
          assert.match(
            symTrustDir.text,
            /symbolic link is not allowed in trust-root directory/u
          );
          fs.unlinkSync(path.join(tmp, "lean/linked"));

          fs.symlinkSync(
            path.join(outside, "dir"),
            path.join(tmp, "lean/.lake")
          );
          const symLakeDir = checkTcbManifest(tmp);
          assert.strictEqual(symLakeDir.exitCode, 1);
          assert.match(
            symLakeDir.text,
            /lean\/\.lake: symbolic link is not allowed in trust-root directory/u
          );
          fs.unlinkSync(path.join(tmp, "lean/.lake"));

          fs.writeFileSync(path.join(outside, "m.json"), cleanManifest);
          fs.unlinkSync(path.join(tmp, MANIFEST_FILE));
          fs.symlinkSync(
            path.join(outside, "m.json"),
            path.join(tmp, MANIFEST_FILE)
          );
          const symManifest = checkTcbManifest(tmp);
          assert.strictEqual(symManifest.exitCode, 1);
          assert.match(symManifest.text, /symbolic link is not allowed/u);
        });
      });

      const realSorted = expectFailure(
        auditTcbManifest({
          manifestText: makeManifestText({
            version: 1,
            files: [
              { path: "lean/b.lean", language: "lean", markers: {} },
              { path: "lean/a.lean", language: "lean", markers: {} },
            ],
          }),
          sources: new Map([
            ["lean/b.lean", "unsafe def b : Nat := 1\n"],
            ["lean/a.lean", "def a : Nat := sorry\n"],
          ]),
        })
      );
      assert.deepStrictEqual(
        [...realSorted],
        Arr.sort([...realSorted], Order.String)
      );
    }),
  TIMEOUT
);
