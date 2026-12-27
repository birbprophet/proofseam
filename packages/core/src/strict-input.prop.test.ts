import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { exhaustive } from "./exhaustive.fake.ts";
import { readProcRows } from "./mem.ts";
import { packageToml, withFixture } from "./realize/crate-fixture.fake.ts";
import { resolveLocalPathDepClosure } from "./realize/rust-crate-toml.ts";
import { runAnalyze } from "./witness/dx.ts";

const marker = (malformed: boolean) =>
  malformed ? Buffer.from([0xff]) : Buffer.from("\ufffd");

it.live("workspace reads preserve inherited paths or refuse the closure", () =>
  Effect.gen(function* () {
    const verdict = yield* exhaustive({
      axes: {
        manifest: ["valid", "malformed", "missing", "linked"],
        inherited: [true, false],
      } as const,
      prop: ({ manifest, inherited }) =>
        withFixture({
          files: {
            "app/Cargo.toml": packageToml({
              name: "app",
              rest: inherited ? "[dependencies]\nlib.workspace = true\n" : "",
            }),
            "lib/Cargo.toml": packageToml({ name: "lib", rest: "" }),
          },
          use: (workspaceRoot) =>
            Effect.sync(() => {
              const file = path.join(workspaceRoot, "Cargo.toml");
              if (manifest === "linked") fs.symlinkSync("missing", file);
              else if (manifest !== "missing") {
                fs.writeFileSync(
                  file,
                  '[workspace.dependencies]\nlib = { path = "lib" }\n# '
                );
                fs.appendFileSync(file, marker(manifest === "malformed"));
              }
              const closure = resolveLocalPathDepClosure({
                workspaceRoot,
                crateRoot: "app",
              });
              assert.strictEqual(
                Result.isSuccess(closure),
                manifest === "valid" || (manifest === "missing" && !inherited)
              );
              if (Result.isSuccess(closure))
                assert.deepStrictEqual(
                  closure.success,
                  inherited ? ["app", "lib"] : ["app"]
                );
            }),
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  })
);

it.live("analysis reports input errors as typed failures", () =>
  Effect.gen(function* () {
    const verdict = yield* exhaustive({
      axes: {
        target: ["source", "baseline", "root"],
        invalid: [true, false],
      } as const,
      prop: ({ target, invalid }) =>
        withFixture({
          files: { "app.ts": 'export const x = "value";\n' },
          use: (cwd) =>
            Effect.gen(function* () {
              if (target === "source") {
                fs.writeFileSync(
                  path.join(cwd, "app.ts"),
                  Buffer.concat([
                    Buffer.from('export const x = "'),
                    marker(invalid),
                    Buffer.from('";\n'),
                  ])
                );
              } else if (target === "baseline") {
                yield* runAnalyze({ cwd, operation: "init" });
                if (invalid)
                  fs.appendFileSync(
                    path.join(cwd, "proofseam-baseline.json"),
                    marker(true)
                  );
              } else if (invalid) {
                const link = path.join(cwd, "link");
                fs.symlinkSync(cwd, link);
                cwd = link;
              }
              const result = yield* Effect.result(runAnalyze({ cwd }));
              assert.strictEqual(Result.isFailure(result), invalid);
              if (Result.isFailure(result)) {
                assert.strictEqual(result.failure._tag, "AnalyzeError");
                if (result.failure._tag === "AnalyzeError")
                  assert.strictEqual(result.failure.code, "io");
              } else
                assert.strictEqual(result.success.analysis.scannedFiles, 1);
            }),
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  })
);

it.live(
  "process snapshots skip vanished processes and reject corrupt status rows",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          status: ["valid", "malformed", "invalid-rss", "gone"],
        } as const,
        prop: ({ status }) =>
          withFixture({
            files: { "1/status": "Pid:\t1\nPPid:\t0\nVmRSS:\t24 kB\n" },
            use: (root) =>
              Effect.gen(function* () {
                const file = path.join(root, "2", "status");
                fs.mkdirSync(path.dirname(file));
                if (status !== "gone") {
                  fs.writeFileSync(file, "Name:\t");
                  fs.appendFileSync(file, marker(status === "malformed"));
                  fs.appendFileSync(
                    file,
                    `\nPid:\t2\nPPid:\t1\nVmRSS:\t${status === "invalid-rss" ? "?" : "48"} kB\n`
                  );
                }
                const rows = yield* Effect.result(readProcRows(root));
                assert.strictEqual(
                  Result.isSuccess(rows),
                  status === "valid" || status === "gone"
                );
                if (Result.isSuccess(rows))
                  assert.sameDeepMembers(
                    rows.success,
                    status === "gone"
                      ? [[1, 0, 24]]
                      : [
                          [1, 0, 24],
                          [2, 1, 48],
                        ]
                  );
                else assert.strictEqual(rows.failure._tag, "MemCapError");
              }),
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);
