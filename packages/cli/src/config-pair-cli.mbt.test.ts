import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { NodeServices } from "@effect/platform-node";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import { encodeTraceJson } from "@proofseam/core/contract";
import * as E from "effect/Effect";
import * as R from "effect/Result";

import { encCheck, renderCheck, runCheck } from "./cli-check.ts";
import { readConfig } from "./config.ts";
import { runCoverageReport } from "./coverage.ts";
import { main } from "./index.ts";

const VALID_TOML = `[[trace-diff]]
name = "sample"
reference = ["ref"]
candidate = ["port"]
rows = 1
timeout_ms = 1000
max_bytes = 4096
fields = [{ name = "x", type = "boolean" }]
must_hit = [{ name = "hit", field = "x", value = true }]
`;

const withTempDir = <X, Err>(fn: (dir: string) => E.Effect<X, Err>) =>
  E.acquireUseRelease(
    E.sync(() => fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-clipair-"))),
    fn,
    (dir) => E.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
  );

it.live(
  "CLI readConfig and coverage enforce two-file separation only when proofseam.toml exists",
  () =>
    E.gen(function* () {
      const cases = [
        {
          name: "no-toml-valid-json",
          toml: undefined,
          json: '{"version":1}',
          ok: true,
        },
        {
          name: "valid-pair",
          toml: VALID_TOML,
          json: '{"version":1}',
          ok: true,
        },
        {
          name: "bad-toml-no-json",
          toml: 'mode = "gate"\n' + VALID_TOML,
          json: undefined,
          ok: false,
        },
        {
          name: "bad-toml-with-json",
          toml: "version = 1\n" + VALID_TOML,
          json: '{"version":1}',
          ok: false,
        },
        {
          name: "trace-diff-in-json",
          toml: VALID_TOML,
          json: '{"version":1,"trace-diff":[]}',
          ok: false,
        },
        {
          name: "same-seam-in-both",
          toml: VALID_TOML,
          json: JSON.stringify({
            version: 1,
            traceChecks: {
              diffs: [
                {
                  seam: "sample",
                  referenceTrace: "r.jsonl",
                  portTrace: "p.jsonl",
                },
              ],
            },
          }),
          ok: false,
        },
        { name: "no-toml-no-json", toml: undefined, json: undefined, ok: true },
        {
          name: "valid-toml-no-json",
          toml: VALID_TOML,
          json: undefined,
          ok: true,
        },
      ] as const;

      const result = yield* exhaustive({
        axes: { c: cases },
        prop: ({ c }) =>
          withTempDir((dir) =>
            E.gen(function* () {
              if (c.toml !== undefined)
                fs.writeFileSync(path.join(dir, "proofseam.toml"), c.toml);
              if (c.json !== undefined)
                fs.writeFileSync(path.join(dir, "proofseam.json"), c.json);
              const cfgRes = yield* E.result(
                readConfig(dir, undefined).pipe(E.provide(NodeServices.layer))
              );
              assert.strictEqual(R.isSuccess(cfgRes), c.ok, c.name);
              if (c.json !== undefined && c.name !== "same-seam-in-both") {
                const covRes = yield* E.result(runCoverageReport({ cwd: dir }));
                if (!c.ok) {
                  assert.isTrue(R.isFailure(covRes), `cov:${c.name}`);
                  if (R.isFailure(covRes))
                    assert.include(
                      covRes.failure.message,
                      "belongs in proofseam.",
                      c.name
                    );
                }
              }
            })
          ),
      });
      assert.strictEqual(result._tag, "Passed", encodeTraceJson(result));
    })
);

it.live(
  "CLI main rejects mixing --config and --known-violations on trace-diff",
  () =>
    withTempDir((dir) =>
      E.gen(function* () {
        fs.writeFileSync(path.join(dir, "proofseam.toml"), VALID_TOML);
        fs.writeFileSync(path.join(dir, "kv.json"), "{}");
        let stderr = "";
        const origWrite = process.stderr.write.bind(process.stderr);
        process.stderr.write = (chunk: string | Uint8Array) => {
          stderr +=
            typeof chunk === "string" ? chunk : new TextDecoder().decode(chunk);
          return true;
        };
        const code = yield* E.promise(() =>
          main([
            "trace-diff",
            "--cwd",
            dir,
            "--config",
            "proofseam.toml",
            "--known-violations",
            "kv.json",
          ])
        ).pipe(
          E.ensuring(
            E.sync(() => {
              process.stderr.write = origWrite;
            })
          )
        );
        assert.strictEqual(code, 1);
        assert.include(
          stderr,
          "--config cannot be combined with --known-violations"
        );
      })
    )
);

const captureStdout = (run: () => Promise<number>) =>
  E.gen(function* () {
    let stdout = "";
    const origWrite = process.stdout.write.bind(process.stdout);
    process.stdout.write = (chunk: string | Uint8Array) => {
      stdout +=
        typeof chunk === "string" ? chunk : new TextDecoder().decode(chunk);
      return true;
    };
    const code = yield* E.promise(run).pipe(
      E.ensuring(
        E.sync(() => {
          process.stdout.write = origWrite;
        })
      )
    );
    return { code, stdout };
  });

it.live(
  "strict-zero commands refuse proofseam.toml declarations and name trace-diff --config",
  () =>
    E.gen(function* () {
      const commands = [
        {
          name: "check",
          args: (dir: string) => [
            "check",
            "--cwd",
            dir,
            "--strict-zero",
            "--json",
          ],
        },
        {
          name: "analyze",
          args: (dir: string) => [
            "analyze",
            "--cwd",
            dir,
            "--strict-zero",
            "--json",
          ],
        },
        {
          name: "witness-analyze",
          args: (dir: string) => [
            "witness",
            "analyze",
            "--cwd",
            dir,
            "--strict-zero",
            "--json",
          ],
        },
      ] as const;
      const result = yield* exhaustive({
        axes: { cmd: commands },
        prop: ({ cmd }) =>
          withTempDir((dir) =>
            E.gen(function* () {
              fs.writeFileSync(
                path.join(dir, "proofseam.json"),
                JSON.stringify({ version: 1, mode: "gate" })
              );
              fs.writeFileSync(
                path.join(dir, "src.ts"),
                "export const x = 1;\n"
              );
              fs.writeFileSync(path.join(dir, "proofseam.toml"), VALID_TOML);
              const { code, stdout } = yield* captureStdout(() =>
                main(cmd.args(dir))
              );
              assert.strictEqual(code, 2, cmd.name);
              assert.include(stdout, "proofseam trace-diff --config", cmd.name);
              assert.include(stdout, "proofseam.toml", cmd.name);
            })
          ),
      });
      assert.strictEqual(result._tag, "Passed", encodeTraceJson(result));
    })
);

it.live(
  "check reports proofseam.toml declarations as not run in text and JSON",
  () =>
    withTempDir((dir) =>
      E.gen(function* () {
        fs.writeFileSync(
          path.join(dir, "proofseam.json"),
          JSON.stringify({ version: 1, witness: {} })
        );
        fs.writeFileSync(path.join(dir, "src.ts"), "export const x = 1;\n");
        fs.writeFileSync(path.join(dir, "proofseam.toml"), VALID_TOML);
        const report = yield* runCheck({ cwd: dir }).pipe(
          E.provide(NodeServices.layer)
        );
        assert.isTrue(report.ok);
        assert.deepEqual(report.notRun, [
          {
            source: "proofseam.toml",
            names: ["sample"],
            command: "proofseam trace-diff --config proofseam.toml",
          },
        ]);
        const text = renderCheck(report);
        assert.include(
          text,
          "not run (proofseam.toml): sample (run with proofseam trace-diff --config proofseam.toml)"
        );
        const json = yield* encCheck(report);
        assert.include(json, '"notRun"');
        assert.include(json, "proofseam trace-diff --config proofseam.toml");
      })
    )
);
