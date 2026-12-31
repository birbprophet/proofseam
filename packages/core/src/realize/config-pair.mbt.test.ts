import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import { encodeTraceJson } from "@proofseam/core/contract";
import {
  validateConfigPairAt,
  validateConfigPairTexts,
} from "@proofseam/core/realize";
import { runCli } from "@proofseam/core/realize/cli";
import * as E from "effect/Effect";
import * as R from "effect/Result";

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
    E.sync(() => fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-pair-"))),
    fn,
    (dir) => E.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
  );

it.live(
  "two configuration files are validated across every combination of proofseam.json and proofseam.toml",
  () =>
    E.gen(function* () {
      const tomlCases = {
        none: undefined,
        valid: VALID_TOML,
        empty: "",
        syntax: "[[trace-diff]\n",
        unknown: "[other]\na = 1\n",
        legacyVersion: "version = 1\n" + VALID_TOML,
        legacyMode: 'mode = "gate"\n' + VALID_TOML,
        legacyWitness: "[witness]\n" + VALID_TOML,
        legacyRealize: "[realize]\n" + VALID_TOML,
        legacyVerifier: "[verifier]\n" + VALID_TOML,
        legacyGates: "gates = []\n" + VALID_TOML,
        legacyLocks: "contractLocks = []\n" + VALID_TOML,
        legacyTraceChecks: "[traceChecks]\n" + VALID_TOML,
        legacyCoverage: "[coverage]\n" + VALID_TOML,
      } as const;
      const jsonCases = {
        none: undefined,
        valid: JSON.stringify({ version: 1 }),
        invalidJson: "{invalid",
        withTraceDiff: JSON.stringify({ version: 1, "trace-diff": [] }),
        withSameSeam: JSON.stringify({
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
        withOtherSeam: JSON.stringify({
          version: 1,
          traceChecks: {
            diffs: [
              {
                seam: "legacy_only",
                referenceTrace: "r.jsonl",
                portTrace: "p.jsonl",
              },
            ],
          },
        }),
      } as const;

      const result = yield* exhaustive({
        axes: {
          t: [
            "none",
            "valid",
            "empty",
            "syntax",
            "unknown",
            "legacyVersion",
            "legacyMode",
            "legacyWitness",
            "legacyRealize",
            "legacyVerifier",
            "legacyGates",
            "legacyLocks",
            "legacyTraceChecks",
            "legacyCoverage",
          ] as const,
          j: [
            "none",
            "valid",
            "invalidJson",
            "withTraceDiff",
            "withSameSeam",
            "withOtherSeam",
          ] as const,
        },
        prop: ({ t, j }) =>
          withTempDir((dir) =>
            E.sync(() => {
              const tomlText = tomlCases[t];
              const jsonText = jsonCases[j];
              if (tomlText !== undefined)
                fs.writeFileSync(path.join(dir, "proofseam.toml"), tomlText);
              if (jsonText !== undefined)
                fs.writeFileSync(path.join(dir, "proofseam.json"), jsonText);
              const res = validateConfigPairAt({
                cwd: dir,
                ...(jsonText !== undefined
                  ? { jsonFile: path.join(dir, "proofseam.json") }
                  : {}),
              });
              const expectedOk =
                t === "none" ||
                (t === "valid" &&
                  (j === "none" || j === "valid" || j === "withOtherSeam"));
              assert.strictEqual(R.isSuccess(res), expectedOk, `${t}:${j}`);
              if (tomlText !== undefined && t === "legacyCoverage") {
                const direct = validateConfigPairTexts({ tomlText, jsonText });
                assert.isTrue(R.isFailure(direct));
                if (R.isFailure(direct))
                  assert.include(
                    direct.failure.message,
                    "coverage belongs in proofseam.json"
                  );
              }
            })
          ),
      });
      assert.strictEqual(result._tag, "Passed", encodeTraceJson(result));
    })
);

it.live(
  "realize audit and trace-diff refuse conflicting config pairs and symlinked proofseam.toml",
  () =>
    withTempDir((dir) =>
      E.gen(function* () {
        const real = path.join(dir, "real.toml");
        fs.writeFileSync(real, VALID_TOML);
        fs.symlinkSync(real, path.join(dir, "proofseam.toml"));
        const symRes = validateConfigPairAt({ cwd: dir });
        assert.isTrue(R.isFailure(symRes));
        if (R.isFailure(symRes))
          assert.include(symRes.failure.message, "not a regular file");

        fs.unlinkSync(path.join(dir, "proofseam.toml"));
        fs.writeFileSync(
          path.join(dir, "proofseam.toml"),
          'mode = "gate"\n' + VALID_TOML
        );
        const auditBadToml = yield* E.result(runCli(["audit", "--cwd", dir]));
        assert.isTrue(R.isFailure(auditBadToml));
        if (R.isFailure(auditBadToml))
          assert.include(
            auditBadToml.failure.message,
            "mode belongs in proofseam.json"
          );

        fs.writeFileSync(path.join(dir, "proofseam.toml"), VALID_TOML);
        fs.writeFileSync(
          path.join(dir, "proofseam.json"),
          JSON.stringify({ version: 1, "trace-diff": [] })
        );
        const diffBadJson = yield* E.result(
          runCli(["trace-diff", "--cwd", dir, "--config", "proofseam.toml"])
        );
        assert.isTrue(R.isFailure(diffBadJson));
        if (R.isFailure(diffBadJson))
          assert.include(
            diffBadJson.failure.message,
            "trace-diff belongs in proofseam.toml"
          );

        const auditBadJson = yield* E.result(runCli(["audit", "--cwd", dir]));
        assert.isTrue(R.isFailure(auditBadJson));
        if (R.isFailure(auditBadJson))
          assert.include(
            auditBadJson.failure.message,
            "trace-diff belongs in proofseam.toml"
          );

        const sub = path.join(dir, "sub");
        fs.mkdirSync(sub);
        fs.writeFileSync(path.join(sub, "proofseam.toml"), VALID_TOML);
        const subDiff = yield* E.result(
          runCli(["trace-diff", "--cwd", dir, "--config", "sub/proofseam.toml"])
        );
        assert.isTrue(R.isFailure(subDiff));
        if (R.isFailure(subDiff))
          assert.include(
            subDiff.failure.message,
            "trace-diff belongs in proofseam.toml"
          );
      })
    )
);
