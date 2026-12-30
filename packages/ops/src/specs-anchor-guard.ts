import { execFileSync } from "node:child_process";
import { mkdtempSync, readFileSync, realpathSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import * as Arr from "effect/Array";
import * as Config from "effect/Config";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { checkSpecs, configuredRefs } from "./specs-anchors.ts";

const root = realpathSync(
  process.argv[2] ?? fileURLToPath(new URL("../../../", import.meta.url))
);
const setting = (name: string) =>
  Effect.map(Config.option(Config.String(name)), Option.getOrUndefined);
const verdict = configuredRefs(
  await Effect.runPromise(
    Effect.all(
      {
        base: setting("BASE"),
        eventName: setting("GITHUB_EVENT_NAME"),
        eventPath: setting("GITHUB_EVENT_PATH"),
      },
      { concurrency: 1 }
    )
  )
).pipe(
  Result.mapError((problem): ReadonlyArray<string> => [problem]),
  Result.flatMap((configured) => checkSpecs({ root, configured }))
);
const lines = Result.isSuccess(verdict) ? [verdict.success] : verdict.failure;
process.stdout.write(
  Arr.join(
    Arr.map(lines, (line) => `specs anchors: ${line}\n`),
    ""
  )
);
process.exitCode = Result.isSuccess(verdict) ? 0 : 1;

const twins = S.Struct({
  mbt: S.Record(S.String, S.Struct({ covers: S.Array(S.String) })),
  specs: S.optionalKey(
    S.Record(
      S.String,
      S.Struct({
        twinTestRef: S.optionalKey(
          S.Struct({ path: S.NonEmptyString, test: S.NonEmptyString })
        ),
      })
    )
  ),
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
  const manifest = S.decodeSync(S.fromJsonString(twins))(
    readFileSync(join(root, "specs.json"), "utf8")
  );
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
  for (const { twinTestRef: twin } of Rec.values(manifest.specs ?? {})) {
    if (twin === undefined) continue;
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
