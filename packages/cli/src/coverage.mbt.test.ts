import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import { readConfig } from "./config.ts";
import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import { runCli } from "./index.ts";
import { callMcpTool } from "./mcp.ts";

const decReport = S.decodeUnknownResult(S.fromJsonString(W.CoverageReport));

const seedCoveredRepo = (cwd: string) => {
  const put = putFile(cwd);
  put(
    "proofseam.json",
    JSON.stringify({
      version: 1,
      mode: "gate",
      coverage: {
        boundaries: {
          wasmExports: {
            include: ["packages/sim/rust/src/**/*.rs"],
            exportKinds: ["rust_wasm_bindgen"],
            minSeams: 1,
          },
          rewardFunctions: {
            include: ["packages/sim/src/rewards/**/*.ts"],
            symbolPatterns: ["compute*"],
            minSeams: 1,
            requiredSeamKinds: ["mbt"],
          },
          stateCommitActions: {
            include: ["packages/sim/src/actions/**/*.ts"],
            minSeams: 1,
            requiredSeamKinds: ["seam-manifest"],
            seamMatch: "symbol-only",
          },
        },
        seamManifestPath: "seams.json",
      },
    })
  );
  put(
    "specs.json",
    JSON.stringify({
      mbt: {
        "packages/sim/src/rewards.mbt.test.ts": {
          covers: [
            "packages/sim/src/rewards/payout.ts",
            "packages/sim/rust/src/lib.rs",
          ],
        },
      },
    })
  );
  put(
    "seams.json",
    JSON.stringify({
      seams: [
        {
          id: "commit-action",
          entrypoints: [
            {
              file: "packages/sim/src/actions/commit.ts",
              symbol: "commitTurn",
              exercisedBy: ["packages/sim/src/actions/commit.mbt.test.ts"],
            },
          ],
          parity: [],
        },
      ],
    })
  );
  put(
    "packages/sim/rust/src/lib.rs",
    "#[wasm_bindgen]\npub fn step_wasm(x: u32) -> u32 { x }\n"
  );
  put(
    "packages/sim/src/rewards/payout.ts",
    "export function computeReward(n: number) { return n; }\nexport const internalNote = 'ok';\n"
  );
  put(
    "packages/sim/src/actions/commit.ts",
    "export function commitTurn(id: number) { return id; }\n"
  );
  put(
    "packages/sim/src/rewards/node_modules/pkg/index.ts",
    "export function computeIgnoredDep() { return 0; }\n"
  );
  put(
    "packages/sim/rust/src/target/debug/gen.rs",
    "#[wasm_bindgen]\npub fn ignored_target() {}\n"
  );
};

it.live(
  "passes proofseam coverage and MCP tool when every declared boundary meets minSeams and keeps proofseam.json compatible with readConfig",
  () =>
    withConsumer((cwd) =>
      Effect.gen(function* () {
        seedCoveredRepo(cwd);
        const cfgLoaded = yield* readConfig(cwd, undefined);
        assert.isDefined(cfgLoaded);
        assert.strictEqual(cfgLoaded.config.mode, "gate");

        const cliText = yield* runCli(["coverage", "--cwd", cwd]);
        assert.strictEqual(cliText.exitCode, 0, cliText.output);
        assert.include(cliText.output, "proofseam coverage: PASS");

        const cliJson = yield* runCli(["coverage", "--cwd", cwd, "--json"]);
        assert.strictEqual(cliJson.exitCode, 0, cliJson.output);
        const decoded = decReport(cliJson.output);
        assert.isTrue(Result.isSuccess(decoded), cliJson.output);
        if (Result.isFailure(decoded)) return;
        assert.isTrue(decoded.success.ok);
        assert.strictEqual(decoded.success.totalBoundaries, 3);
        assert.strictEqual(decoded.success.coveredBoundaries, 3);
        assert.strictEqual(decoded.success.uncoveredBoundaries, 0);

        const mcp = yield* callMcpTool("proofseam_coverage", { cwd });
        assert.isTrue(Result.isSuccess(mcp));
        if (Result.isFailure(mcp)) return;
        assert.isFalse(mcp.success.isError);
        assert.strictEqual(
          mcp.success.structuredContent["verdictDigest"],
          decoded.success.verdictDigest
        );
        assert.strictEqual(mcp.success.structuredContent["exitCode"], 0);

        const help = yield* runCli(["coverage", "--help"]);
        assert.strictEqual(help.exitCode, 0);
        assert.include(help.output, "proofseam coverage");

        const badMcp = yield* callMcpTool("proofseam_coverage", {
          cwd,
          unknownFlag: true,
        });
        assert.isTrue(Result.isSuccess(badMcp) && badMcp.success.isError);
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
);

it.live(
  "fails closed with exit 2 on blind spots, empty globs, parse errors, and supports standalone --config",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            mode: [
              "blind-spot",
              "empty-glob",
              "parse-error",
              "standalone-ok",
            ] as const,
          },
          prop: ({ mode }) =>
            Effect.gen(function* () {
              const cwd = fs.mkdtempSync(path.join(dir, `cov-${mode}-`));
              const put = putFile(cwd);
              const cfgPath =
                mode === "standalone-ok" ? "coverage.json" : "proofseam.json";
              if (mode === "standalone-ok") {
                put(
                  cfgPath,
                  JSON.stringify({
                    boundaries: {
                      renderLayerRegistries: {
                        include: ["src/layers/**/*.ts"],
                      },
                    },
                    seams: [
                      {
                        id: "layer-reg",
                        kind: "explicit",
                        file: "src/layers/main.ts",
                        symbol: "registerLayers",
                      },
                    ],
                  })
                );
                put(
                  "src/layers/main.ts",
                  "export function registerLayers() {}\n"
                );
              } else if (mode === "blind-spot") {
                seedCoveredRepo(cwd);
                put(
                  "packages/sim/src/actions/commit.ts",
                  "export function commitTurn(id: number) { return id; }\nexport function unseamedAction() { return 0; }\n"
                );
              } else if (mode === "empty-glob") {
                put(
                  cfgPath,
                  JSON.stringify({
                    boundaries: {
                      missing: { include: ["src/nope/**/*.ts"] },
                    },
                  })
                );
              } else {
                put(
                  cfgPath,
                  JSON.stringify({
                    boundaries: {
                      broken: { include: ["src/**/*.rs"] },
                    },
                  })
                );
                put("src/bad.rs", "/* unclosed comment\npub fn x() {}");
              }
              const args =
                mode === "standalone-ok"
                  ? ["coverage", "--cwd", cwd, "--config", cfgPath, "--json"]
                  : ["coverage", "--cwd", cwd, "--json"];
              const res = yield* runCli(args);
              if (mode === "standalone-ok") {
                assert.strictEqual(res.exitCode, 0, res.output);
                assert.isTrue(res.coverage?.ok);
                return;
              }
              assert.strictEqual(res.exitCode, 2, res.output);
              assert.isFalse(res.coverage?.ok);
              if (mode === "blind-spot") {
                assert.strictEqual(
                  res.coverage.blindSpots[0]?.symbol,
                  "unseamedAction"
                );
                assert.strictEqual(res.coverage.blindSpots[0]?.line, 2);
              } else if (mode === "empty-glob") {
                assert.isTrue(
                  A.some(res.coverage.issues, (i) => i.code === "empty-glob")
                );
              } else {
                assert.isTrue(
                  A.some(res.coverage.issues, (i) => i.code === "parse-error")
                );
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
);

it.live(
  "refuses missing coverage section, symlink escapes, dangling symlinks, invalid UTF-8, duplicate keys, and prototype pollution",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const outside = fs.mkdtempSync(path.join(dir, "outside-"));
        putFile(outside)("secret.ts", "export function escaped() {}\n");

        const verdict = yield* exhaustive({
          axes: {
            caseKind: [
              "no-coverage-section",
              "symlink-escape",
              "dangling-symlink",
              "symlink-inside",
              "bad-utf8",
              "dup-key",
              "proto-key",
              "excess-top-key",
            ] as const,
          },
          prop: ({ caseKind }) =>
            Effect.gen(function* () {
              const cwd = fs.mkdtempSync(path.join(dir, `ref-${caseKind}-`));
              const put = putFile(cwd);
              if (caseKind === "no-coverage-section") {
                put(
                  "proofseam.json",
                  JSON.stringify({ version: 1, mode: "gate" })
                );
                assert.isDefined(yield* readConfig(cwd, undefined));
              } else if (caseKind === "dup-key") {
                put(
                  "proofseam.json",
                  '{"version":1,"coverage":{"boundaries":{"a":{"include":["src/*.ts"]}}},"coverage":{"boundaries":{"b":{"include":["src/*.ts"]}}}}'
                );
              } else if (caseKind === "proto-key") {
                put(
                  "proofseam.json",
                  '{"version":1,"coverage":{"boundaries":{"__proto__":{"include":["src/*.ts"]}}}}'
                );
              } else if (caseKind === "excess-top-key") {
                put(
                  "proofseam.json",
                  JSON.stringify({
                    version: 1,
                    bogus: true,
                    coverage: { boundaries: { a: { include: ["src/*.ts"] } } },
                  })
                );
              } else {
                put(
                  "proofseam.json",
                  JSON.stringify({
                    version: 1,
                    coverage: {
                      boundaries: { a: { include: ["src/**/*.ts"] } },
                    },
                  })
                );
                fs.mkdirSync(path.join(cwd, "src"), { recursive: true });
                if (caseKind === "symlink-escape") {
                  fs.symlinkSync(
                    path.join(outside, "secret.ts"),
                    path.join(cwd, "src/escape.ts")
                  );
                } else if (caseKind === "dangling-symlink") {
                  fs.symlinkSync(
                    path.join(cwd, "src/missing.ts"),
                    path.join(cwd, "src/dangling.ts")
                  );
                } else if (caseKind === "symlink-inside") {
                  put("real.ts", "export function realFn() {}\n");
                  fs.symlinkSync(
                    path.join(cwd, "real.ts"),
                    path.join(cwd, "src/linked.ts")
                  );
                } else {
                  fs.writeFileSync(
                    path.join(cwd, "src/bad.ts"),
                    Buffer.from([0x65, 0x78, 0xff])
                  );
                }
              }
              const res = yield* Effect.result(
                runCli(["coverage", "--cwd", cwd])
              );
              assert.isTrue(Result.isFailure(res), caseKind);
              if (caseKind === "no-coverage-section" && Result.isFailure(res)) {
                assert.include(
                  res.failure.message,
                  "does not declare a coverage section"
                );
              }
              if (caseKind === "proto-key") {
                const cfgRes = yield* Effect.result(readConfig(cwd, undefined));
                assert.isTrue(Result.isFailure(cfgRes));
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
);
