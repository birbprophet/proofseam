import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, realpathSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { checkSpecs, loadMergedManifest } from "./specs-anchors.ts";

const root = realpathSync(
  process.argv[2] ?? fileURLToPath(new URL("../../../", import.meta.url))
);
const verdict = checkSpecs({ root });
const lines = Result.isSuccess(verdict) ? [verdict.success] : verdict.failure;
process.stdout.write(
  Arr.join(
    Arr.map(lines, (line) => `specs anchors: ${line}\n`),
    ""
  )
);
process.exitCode = Result.isSuccess(verdict) ? 0 : 1;

const twinRef = S.Struct({
  path: S.NonEmptyString,
  test: S.NonEmptyString,
});
const report = S.Struct({
  testResults: S.Array(
    S.Struct({
      name: S.String,
      assertionResults: S.Array(
        S.Struct({ title: S.String, status: S.String })
      ),
    })
  ),
});
if (Result.isSuccess(verdict)) {
  const loaded = loadMergedManifest(root);
  if (Result.isFailure(loaded)) {
    process.stderr.write(`${loaded.failure}\n`);
    process.exitCode = 1;
  } else {
    const manifest = loaded.success;
    const index = execFileSync("git", ["ls-files", "--stage", "-z"], {
      cwd: root,
      encoding: "utf8",
    });
    const tracked = new Set(
      Arr.map(
        Str.split(index, "\0"),
        (entry) => /^100(?:644|755) [a-f0-9]+ 0\t(.+)$/su.exec(entry)?.[1]
      )
    );
    for (const [suite, entry] of Rec.toEntries(manifest.mbt))
      for (const cover of entry.covers)
        if (!tracked.has(cover)) {
          process.stderr.write(
            `${suite}: cover is not a tracked regular file: ${cover}\n`
          );
          process.exitCode = 1;
        }
    for (const spec of Rec.values(manifest.specs)) {
      const rawTwin = spec["twinTestRef"];
      if (rawTwin === undefined) continue;
      const twin = S.decodeUnknownSync(twinRef)(rawTwin);
      const dir = mkdtempSync(join(tmpdir(), "spock-twin-"));
      try {
        const file = join(dir, "report.json");
        execFileSync(
          "vp",
          ["test", "run", twin.path, "--reporter=json", "--outputFile=" + file],
          { cwd: root, timeout: 60000 }
        );
        const results = S.decodeSync(S.fromJsonString(report))(
          readFileSync(file, "utf8")
        );
        const matches = Arr.flatMap(results.testResults, (suite) =>
          suite.name === resolve(root, twin.path)
            ? Arr.filter(suite.assertionResults, (a) => a.title === twin.test)
            : []
        );
        if (matches.length !== 1 || matches[0]?.status !== "passed") {
          process.stderr.write(
            `Expected one passing twin in ${twin.path} for ${twin.test}\n`
          );
          process.exitCode = 1;
        }
      } finally {
        rmSync(dir, { recursive: true, force: true });
      }
    }
  }
}
