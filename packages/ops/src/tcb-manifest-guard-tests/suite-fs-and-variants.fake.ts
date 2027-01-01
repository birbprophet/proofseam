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
import { countLines, scanMarkers } from "../tcb-manifest-guard/scan.ts";
import {
  MARKERS,
  MAX_TCB_FILE_BYTES,
  MAX_TCB_MANIFEST_BYTES,
  parseTcbManifest,
  type TcbManifest,
  type TcbManifestEntry,
} from "../tcb-manifest-guard/schema.ts";
import {
  decodeText,
  expectFailure,
  expectSome,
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

const weakenedIgnoreLineDrift = (
  entry: TcbManifestEntry,
  content: string
): ReadonlyArray<string> => {
  const actual = scanMarkers({
    src: content,
    language: entry.language,
    embeddedLanguage: entry.embeddedLanguage,
  });
  const problems: Array<string> = [];
  for (const marker of MARKERS) {
    const desc = Object.getOwnPropertyDescriptor(entry.markers, marker);
    const allowed = typeof desc?.value === "number" ? desc.value : 0;
    if (actual[marker] > allowed) {
      problems.push(`${entry.path}: marker '${marker}' exceeded`);
    }
  }
  return problems;
};

const weakenedIgnoreMarkerDrift = (
  entry: TcbManifestEntry,
  content: string
): ReadonlyArray<string> =>
  countLines({ src: content, language: entry.language }) > entry.maxLines
    ? [`${entry.path}: line count exceeded`]
    : [];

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
          files: [
            { path: "src/a.ts", language: "ts", maxLines: 2, markers: {} },
          ],
        });
        assert.strictEqual(checkTcbManifest(tmp).exitCode, 1);

        seedTrustRootDirs(tmp);
        writeFiles(tmp, {
          [MANIFEST_FILE]: cleanManifest,
          "src/a.ts": "export const a = 1;\nexport const b = 2;\n",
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
              maxLines: 1,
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
              maxLines: 1,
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
          "src/a.ts": Str.repeat("a", 2 * MAX_TCB_FILE_BYTES),
        });
        const oversizedFile = checkTcbManifest(tmp);
        assert.strictEqual(oversizedFile.exitCode, 1);
        assert.match(oversizedFile.text, /maximum size/u);

        writeFiles(tmp, {
          "src/a.ts":
            "export const a = 1;\nexport const b = 2;\nexport const c = 3;\n",
        });
        const lineDrift = checkTcbManifest(tmp);
        assert.strictEqual(lineDrift.exitCode, 1);
        assert.match(lineDrift.text, /line count 3 exceeds maxLines 2/u);
        assert.match(lineDrift.text, /\+1 lines/u);
        assert.match(lineDrift.text, /never raise maxLines silently/u);
        assert.match(lineDrift.text, /\*_test\.rs/u);
        assert.match(lineDrift.text, /Tier-1 Astra TCB review/u);
        assert.match(
          lineDrift.text,
          /commit the .*tcb\.manifest\.json maxLines update separately/u
        );

        const parsed = expectSuccess(parseTcbManifest(cleanManifest));
        const entry = expectSome(Arr.head(parsed.files));
        assert.deepStrictEqual(
          weakenedIgnoreLineDrift(
            entry,
            "export const a = 1;\nexport const b = 2;\nexport const c = 3;\n"
          ),
          [],
          "weakenedIgnoreLineDrift must accept the counterexample that real guard rejects"
        );

        const markerSource = "export const a = unsafe;\n";
        writeFiles(tmp, { "src/a.ts": markerSource });
        const markerDrift = checkTcbManifest(tmp);
        assert.strictEqual(markerDrift.exitCode, 1);
        assert.match(markerDrift.text, /marker 'unsafe'/u);
        assert.deepStrictEqual(
          weakenedIgnoreMarkerDrift(entry, markerSource),
          [],
          "weakenedIgnoreMarkerDrift must accept the counterexample that real guard rejects"
        );

        fs.unlinkSync(path.join(tmp, "src/a.ts"));
        const missing = checkTcbManifest(tmp);
        assert.strictEqual(missing.exitCode, 1);
        assert.match(missing.text, /unreadable file/u);
        assert.deepStrictEqual(
          weakenedSkipMissingFiles(parsed, new Map()),
          [],
          "weakenedSkipMissingFiles must accept the counterexample that real guard rejects"
        );

        fs.mkdirSync(path.join(tmp, "src/a.ts"));
        const asDir = checkTcbManifest(tmp);
        assert.strictEqual(asDir.exitCode, 1);
        assert.match(asDir.text, /not a regular file/u);
        fs.rmdirSync(path.join(tmp, "src/a.ts"));

        fs.writeFileSync(path.join(tmp, "src/a.ts"), Buffer.from([0xff, 0xfe]));
        const badUtf8 = checkTcbManifest(tmp);
        assert.strictEqual(badUtf8.exitCode, 1);
        assert.match(badUtf8.text, /invalid UTF-8/u);
        fs.unlinkSync(path.join(tmp, "src/a.ts"));

        withTempDir((outside) => {
          const target = path.join(outside, "target.ts");
          fs.writeFileSync(target, "export const a = 1;\n");
          fs.symlinkSync(target, path.join(tmp, "src/a.ts"));
          const symFile = checkTcbManifest(tmp);
          assert.strictEqual(symFile.exitCode, 1);
          assert.match(symFile.text, /symbolic link is not allowed/u);
          assert.isTrue(
            weakenedAllowSymlinks(tmp),
            "weakenedAllowSymlinks must accept the counterexample that real guard rejects"
          );
          fs.unlinkSync(path.join(tmp, "src/a.ts"));

          fs.rmdirSync(path.join(tmp, "src"));
          fs.mkdirSync(path.join(outside, "dir"));
          fs.writeFileSync(
            path.join(outside, "dir/a.ts"),
            "export const a = 1;\n"
          );
          fs.symlinkSync(path.join(outside, "dir"), path.join(tmp, "src"));
          const symDir = checkTcbManifest(tmp);
          assert.strictEqual(symDir.exitCode, 1);
          assert.match(symDir.text, /symbolic link is not allowed/u);
          fs.unlinkSync(path.join(tmp, "src"));
          fs.mkdirSync(path.join(tmp, "src"));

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
              { path: "src/b.ts", language: "ts", maxLines: 1, markers: {} },
              { path: "src/a.ts", language: "ts", maxLines: 1, markers: {} },
            ],
          }),
          sources: new Map([
            ["src/b.ts", "export const b = unsafe;\n"],
            ["src/a.ts", "export const a = sorry;\n"],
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
