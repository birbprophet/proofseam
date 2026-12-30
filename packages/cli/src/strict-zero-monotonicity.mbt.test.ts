import { execFileSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, describe, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as S from "effect/Schema";
import * as T from "effect/String";

import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import { runCli } from "./index.ts";
import { DEFAULT_BASELINE_FILE } from "./strict-zero.ts";

const TIMEOUT = 60_000;

const CLEAN_PURE_TS = "export const ok = 1;\n";
const CLEAN_MATH_TS =
  "export const fee = (amount: bigint, bps: bigint) => amount * bps;\n";
const MAGIC_MATH_TS = "export const fee = (amount: bigint) => amount * 30n;\n";
const DIRTY_WITNESS_TS = "export const now = () => Date.now();\n";

const MONOTONICITY_CONFIGS = {
  "gate-plain": { version: 1, mode: "gate", witness: {} },
  "gate-math": {
    version: 1,
    mode: "gate",
    witness: { mathPaths: ["src/math/**"] },
  },
  advisory: { version: 1, mode: "advisory", witness: {} },
  "with-exclude": {
    version: 1,
    mode: "gate",
    witness: { exclude: ["src/ignored/**"] },
  },
} as const;

const decodeCheckJson = S.decodeUnknownSync(
  S.fromJsonString(
    S.Struct({
      ok: S.Boolean,
      ran: S.Array(S.String),
      tiers: S.Array(S.Struct({ tier: S.String, ok: S.Boolean })),
      formula: S.optionalKey(
        S.Struct({
          ok: S.Boolean,
          findings: S.Array(S.Struct({ code: S.String, message: S.String })),
        })
      ),
      refusals: S.optionalKey(S.Array(S.String)),
    })
  )
);

const decodeAnalyzeJson = S.decodeUnknownSync(
  S.fromJsonString(
    S.Struct({
      ok: S.Boolean,
      findings: S.Array(S.Struct({ code: S.String, message: S.String })),
    })
  )
);

describe("strict-zero monotonicity", () => {
  it.live(
    "refuses unsupported and failing formula targets under check and analyze --strict-zero even when witness passes",
    () =>
      withConsumer((dir) =>
        Effect.gen(function* () {
          const verdict = yield* exhaustive({
            axes: {
              command: ["analyze", "check"],
              target: [
                "clean-ts",
                "magic-ts",
                "unsupported-sol",
                "uppercase-ts",
              ],
              format: ["text", "json"],
            } as const,
            prop: ({ command, target, format }) =>
              Effect.gen(function* () {
                const cwd = fs.mkdtempSync(path.join(dir, "formula-"));
                putFile(cwd)(
                  "proofseam.json",
                  JSON.stringify({
                    version: 1,
                    mode: "gate",
                    witness: { mathPaths: ["src/math/**"] },
                  })
                );
                putFile(cwd)("src/pure.ts", CLEAN_PURE_TS);
                putFile(cwd)(
                  "src/math/fee.ts",
                  target === "magic-ts" ? MAGIC_MATH_TS : CLEAN_MATH_TS
                );
                if (target === "unsupported-sol")
                  putFile(cwd)("src/math/fee.sol", "contract Fee {}\n");
                if (target === "uppercase-ts")
                  putFile(cwd)("src/math/fee.TS", MAGIC_MATH_TS);

                const args = [
                  command,
                  "--cwd",
                  cwd,
                  "--strict-zero",
                  ...(format === "json" ? ["--json"] : []),
                ];
                const result = yield* runCli(args);
                const expectedPass = target === "clean-ts";
                assert.strictEqual(
                  result.exitCode,
                  expectedPass ? 0 : 2,
                  `${command}/${target}/${format}: ${result.output}`
                );
                if (format === "json") {
                  if (command === "check") {
                    const report = decodeCheckJson(result.output);
                    assert.strictEqual(report.ok, expectedPass);
                    assert.strictEqual(
                      A.every(report.tiers, (t) => t.ok),
                      true,
                      `witness tier should pass for ${target}`
                    );
                    assert.strictEqual(report.formula?.ok, expectedPass);
                    if (target === "unsupported-sol")
                      assert.strictEqual(
                        A.some(report.formula?.findings ?? [], (f) =>
                          T.includes("unsupported-target")(f.message)
                        ),
                        true,
                        result.output
                      );
                    if (target === "magic-ts" || target === "uppercase-ts")
                      assert.strictEqual(
                        A.some(
                          report.formula?.findings ?? [],
                          (f) => f.code === "PROOFSEAM_MAGIC_CONSTANT"
                        ),
                        true,
                        result.output
                      );
                  } else {
                    const report = decodeAnalyzeJson(result.output);
                    assert.strictEqual(report.ok, expectedPass);
                    if (target === "unsupported-sol")
                      assert.strictEqual(
                        A.some(report.findings, (f) =>
                          T.includes("unsupported-target")(f.message)
                        ),
                        true,
                        result.output
                      );
                    if (target === "magic-ts" || target === "uppercase-ts")
                      assert.strictEqual(
                        A.some(
                          report.findings,
                          (f) => f.code === "PROOFSEAM_MAGIC_CONSTANT"
                        ),
                        true,
                        result.output
                      );
                  }
                }
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        })
      ).pipe(Effect.provide(NodeServices.layer)),
    TIMEOUT
  );

  it.live(
    "refuses Spock files without root specs.json and manual-only specs manifests under check --strict-zero",
    () =>
      withConsumer((dir) =>
        Effect.gen(function* () {
          const verdict = yield* exhaustive({
            axes: {
              layout: [
                "clean-no-spock",
                "spock-only",
                "spec-json-only",
                "nested-uppercase-spock",
                "manual-specs",
                "manual-mbt",
                "manual-kani",
                "manual-included",
                "manual-sibling",
                "bom-manual-specs",
                "unparsable-included",
                "unparsable-sibling",
                "symlink-included",
                "symlink-sibling",
              ],
              format: ["text", "json"],
            } as const,
            prop: ({ layout, format }) =>
              Effect.gen(function* () {
                const cwd = fs.mkdtempSync(path.join(dir, "spock-"));
                putFile(cwd)(
                  "proofseam.json",
                  JSON.stringify({ version: 1, mode: "gate", witness: {} })
                );
                putFile(cwd)("src/pure.ts", CLEAN_PURE_TS);
                if (layout === "spock-only")
                  putFile(cwd)("formal/a.spock", "model a {}\n");
                else if (layout === "spec-json-only")
                  putFile(cwd)("formal/a.spec.json", "{}\n");
                else if (layout === "nested-uppercase-spock")
                  putFile(cwd)("nested/A.SPOCK", "model a {}\n");
                else if (layout === "manual-specs")
                  putFile(cwd)(
                    "specs.json",
                    JSON.stringify({
                      specs: { "formal/a.spock": { mode: "manual" } },
                    })
                  );
                else if (layout === "manual-mbt")
                  putFile(cwd)(
                    "specs.json",
                    JSON.stringify({
                      mbt: { "src/a.mbt.test.ts": { mode: "manual" } },
                    })
                  );
                else if (layout === "manual-kani")
                  putFile(cwd)(
                    "specs.json",
                    JSON.stringify({
                      kani: { "rust/a": { mode: "manual" } },
                    })
                  );
                else if (layout === "manual-included") {
                  putFile(cwd)(
                    "specs.json",
                    JSON.stringify({ includes: ["formal/extra.json"] })
                  );
                  putFile(cwd)(
                    "formal/extra.json",
                    JSON.stringify({
                      specs: { "formal/a.spock": { mode: "manual" } },
                    })
                  );
                } else if (layout === "manual-sibling") {
                  putFile(cwd)("specs.json", JSON.stringify({}));
                  putFile(cwd)(
                    "formal/a.spec.json",
                    JSON.stringify({ mode: "manual" })
                  );
                } else if (layout === "bom-manual-specs") {
                  putFile(cwd)(
                    "specs.json",
                    `\uFEFF${JSON.stringify({
                      specs: { "formal/a.spock": { mode: "manual" } },
                    })}`
                  );
                } else if (layout === "unparsable-included") {
                  putFile(cwd)(
                    "specs.json",
                    JSON.stringify({ includes: ["formal/bad.json"] })
                  );
                  putFile(cwd)("formal/bad.json", "{bad json\n");
                } else if (layout === "unparsable-sibling") {
                  putFile(cwd)("specs.json", JSON.stringify({}));
                  putFile(cwd)("formal/a.spec.json", "{bad json\n");
                } else if (layout === "symlink-included") {
                  putFile(cwd)(
                    "specs.json",
                    JSON.stringify({ includes: ["formal/link.json"] })
                  );
                  putFile(cwd)("formal/real.json", JSON.stringify({}));
                  fs.symlinkSync(
                    path.join(cwd, "formal/real.json"),
                    path.join(cwd, "formal/link.json")
                  );
                } else if (layout === "symlink-sibling") {
                  putFile(cwd)("specs.json", JSON.stringify({}));
                  putFile(cwd)("formal/real.json", JSON.stringify({}));
                  fs.symlinkSync(
                    path.join(cwd, "formal/real.json"),
                    path.join(cwd, "formal/a.spec.json")
                  );
                }

                const args = [
                  "check",
                  "--cwd",
                  cwd,
                  "--strict-zero",
                  ...(format === "json" ? ["--json"] : []),
                ];
                const result = yield* runCli(args);
                const expectedPass = layout === "clean-no-spock";
                assert.strictEqual(
                  result.exitCode,
                  expectedPass ? 0 : 2,
                  `${layout}/${format}: ${result.output}`
                );
                if (!expectedPass) {
                  assert.strictEqual(
                    T.includes("specs.json")(result.output),
                    true,
                    result.output
                  );
                  if (layout === "bom-manual-specs")
                    assert.strictEqual(
                      T.includes("manual-only")(result.output),
                      true,
                      result.output
                    );
                  if (format === "json") {
                    const report = decodeCheckJson(result.output);
                    assert.strictEqual(report.ok, false);
                    assert.strictEqual(report.ran.length, 0);
                    assert.strictEqual(
                      (report.refusals?.length ?? 0) > 0,
                      true
                    );
                  }
                }
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        })
      ).pipe(Effect.provide(NodeServices.layer)),
    TIMEOUT
  );

  it.live(
    "uses git-tracked files for Spock discovery under check --strict-zero",
    () =>
      withConsumer((dir) =>
        Effect.gen(function* () {
          const verdict = yield* exhaustive({
            axes: {
              repoState: [
                "untracked-tsconfig-spec",
                "tracked-in-dist",
                "tracked-deleted-spock",
                "tracked-manual-sibling",
                "corrupt-git",
              ],
              format: ["text", "json"],
            } as const,
            prop: ({ repoState, format }) =>
              Effect.gen(function* () {
                const cwd = fs.mkdtempSync(path.join(dir, "git-spock-"));
                putFile(cwd)(
                  "proofseam.json",
                  JSON.stringify({ version: 1, mode: "gate", witness: {} })
                );
                putFile(cwd)("src/pure.ts", CLEAN_PURE_TS);
                if (repoState === "corrupt-git") {
                  putFile(cwd)(".git", "gitdir: /nonexistent/gitdir\n");
                } else {
                  execFileSync("git", ["init", "-q"], { cwd });
                  execFileSync(
                    "git",
                    ["add", "proofseam.json", "src/pure.ts"],
                    {
                      cwd,
                    }
                  );
                  if (repoState === "untracked-tsconfig-spec") {
                    putFile(cwd)("tsconfig.spec.json", "{}\n");
                  } else if (repoState === "tracked-in-dist") {
                    putFile(cwd)("dist/a.spock", "model a {}\n");
                    execFileSync("git", ["add", "-f", "dist/a.spock"], { cwd });
                  } else if (repoState === "tracked-deleted-spock") {
                    putFile(cwd)("formal/a.spock", "model a {}\n");
                    execFileSync("git", ["add", "formal/a.spock"], { cwd });
                    fs.unlinkSync(path.join(cwd, "formal/a.spock"));
                  } else {
                    putFile(cwd)("specs.json", JSON.stringify({}));
                    putFile(cwd)(
                      "dist/a.spec.json",
                      JSON.stringify({ mode: "manual" })
                    );
                    execFileSync(
                      "git",
                      ["add", "-f", "specs.json", "dist/a.spec.json"],
                      { cwd }
                    );
                  }
                }

                const args = [
                  "check",
                  "--cwd",
                  cwd,
                  "--strict-zero",
                  ...(format === "json" ? ["--json"] : []),
                ];
                const result = yield* runCli(args);
                const expectedPass =
                  repoState === "untracked-tsconfig-spec" ||
                  repoState === "tracked-deleted-spock";
                assert.strictEqual(
                  result.exitCode,
                  expectedPass ? 0 : 2,
                  `${repoState}/${format}: ${result.output}`
                );
                if (!expectedPass) {
                  assert.strictEqual(
                    T.includes("specs.json")(result.output),
                    true,
                    result.output
                  );
                  if (format === "json") {
                    const report = decodeCheckJson(result.output);
                    assert.strictEqual(report.ok, false);
                    assert.strictEqual(report.ran.length, 0);
                  }
                }
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        })
      ).pipe(Effect.provide(NodeServices.layer)),
    TIMEOUT
  );

  it.live(
    "never exits 0 under --strict-zero when normal mode refuses or when a skipped tier has input files",
    () =>
      withConsumer((dir) =>
        Effect.gen(function* () {
          const verdict = yield* exhaustive({
            axes: {
              command: ["analyze", "check"],
              configKind: [
                "gate-plain",
                "gate-math",
                "advisory",
                "with-exclude",
              ],
              fileSet: [
                "clean-ts",
                "dirty-ts",
                "mixed-unsupported-sol",
                "mixed-uppercase-ts",
                "spock-without-root-specs",
                "formal-subdir-specs",
              ],
              baseline: [false, true],
            } as const,
            prop: ({ command, configKind, fileSet, baseline }) =>
              Effect.gen(function* () {
                const cwd = fs.mkdtempSync(path.join(dir, "mono-"));
                const cfg = MONOTONICITY_CONFIGS[configKind];
                putFile(cwd)("proofseam.json", JSON.stringify(cfg));
                putFile(cwd)("src/pure.ts", CLEAN_PURE_TS);
                if (configKind === "gate-math")
                  putFile(cwd)("src/math/fee.ts", CLEAN_MATH_TS);
                if (fileSet === "dirty-ts")
                  putFile(cwd)("src/bad.ts", DIRTY_WITNESS_TS);
                else if (fileSet === "mixed-unsupported-sol")
                  putFile(cwd)("src/math/fee.sol", "contract Fee {}\n");
                else if (fileSet === "mixed-uppercase-ts")
                  putFile(cwd)("src/math/fee.TS", MAGIC_MATH_TS);
                else if (fileSet === "spock-without-root-specs")
                  putFile(cwd)("formal/a.spock", "model a {}\n");
                else if (fileSet === "formal-subdir-specs")
                  putFile(cwd)("formal/specs.json", "{}\n");
                if (baseline)
                  putFile(cwd)(
                    DEFAULT_BASELINE_FILE,
                    JSON.stringify({ version: 1, entries: [] })
                  );

                const normalExit = yield* Effect.exit(
                  runCli([command, "--cwd", cwd, "--json"])
                );
                const strictExit = yield* Effect.exit(
                  runCli([command, "--cwd", cwd, "--strict-zero", "--json"])
                );
                const normalOk =
                  Exit.isSuccess(normalExit) && normalExit.value.exitCode === 0;
                const strictOk =
                  Exit.isSuccess(strictExit) && strictExit.value.exitCode === 0;

                if (!normalOk)
                  assert.strictEqual(
                    strictOk,
                    false,
                    `monotonicity violated for ${command}/${configKind}/${fileSet}/baseline=${String(baseline)}`
                  );
                if (
                  command === "check" &&
                  fileSet === "spock-without-root-specs"
                )
                  assert.strictEqual(
                    strictOk,
                    false,
                    "skipped formal tier with Spock inputs must refuse under --strict-zero"
                  );
                if (
                  configKind === "gate-math" &&
                  (fileSet === "mixed-unsupported-sol" ||
                    fileSet === "mixed-uppercase-ts")
                ) {
                  assert.strictEqual(normalOk, false);
                  assert.strictEqual(strictOk, false);
                }
                if (baseline) assert.strictEqual(strictOk, false);
                if (
                  command === "check" &&
                  configKind === "gate-plain" &&
                  fileSet === "clean-ts" &&
                  !baseline
                ) {
                  const combined = yield* runCli([
                    "check",
                    "--cwd",
                    cwd,
                    "--strict",
                    "--strict-zero",
                    "--json",
                  ]);
                  assert.strictEqual(combined.exitCode, 0, combined.output);
                }
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        })
      ).pipe(Effect.provide(NodeServices.layer)),
    TIMEOUT
  );
});
