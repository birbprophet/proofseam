import fs from "node:fs";
import { syncBuiltinESMExports } from "node:module";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, describe, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import { runCli } from "./index.ts";
import {
  BROKEN_TS,
  CLEAN_RS,
  CLEAN_TS,
  decodeAnalyze,
  DIRTY_RS,
  DIRTY_TS,
  NON_MATH_TS,
  runAnalyzeAndMcpTest,
  runGateZeroMagicTest,
} from "./zero-magic-constant-cli/gate-and-mcp.fake.ts";

const withoutRustGrammar = <A, E, R>(effect: Effect.Effect<A, E, R>) =>
  Effect.acquireUseRelease(
    Effect.sync(() => {
      const real = fs.existsSync;
      fs.existsSync = (file) =>
        !Str.endsWith("tree-sitter-rust.wasm")(String(file)) && real(file);
      syncBuiltinESMExports();
      return real;
    }),
    () => effect,
    (real) =>
      Effect.sync(() => {
        fs.existsSync = real;
        syncBuiltinESMExports();
      })
  );

describe("@proofseam/cli zero-magic-constant gate & analyze MBT", () => {
  it.effect(
    "never lets a baseline accept a math file the analyzer could not inspect",
    () =>
      withConsumer((dir) =>
        Effect.gen(function* () {
          const sealed = C.makeBaselineManifest([
            {
              file: "src/math/fee.rs",
              codes: ["PROOFSEAM_MAGIC_CONSTANT"],
            },
            {
              file: "src/math/fee.sol",
              codes: ["PROOFSEAM_MAGIC_CONSTANT"],
            },
            {
              file: "src/math/fee.ts",
              codes: [
                "PROOFSEAM_MAGIC_CONSTANT",
                "PROOFSEAM_UNRESOLVED_OBLIGATION",
              ],
            },
          ]);
          assert.isTrue(Result.isSuccess(sealed));
          const baseline = JSON.stringify(
            Result.isSuccess(sealed) ? sealed.success : null
          );
          const faults = {
            "analyzer-unavailable": ["src/math/fee.rs", DIRTY_RS],
            "unparseable-source": ["src/math/fee.ts", BROKEN_TS],
            "unsupported-target": ["src/math/fee.sol", "contract X {}"],
          } as const;
          const verdict = yield* exhaustive({
            axes: {
              fault: [
                "analyzer-unavailable",
                "unparseable-source",
                "unsupported-target",
              ] as const,
              flags: [
                [],
                ["--preview"],
                ["--baseline", "update"],
                ["--baseline", "init"],
              ] as const,
            },
            prop: ({ fault, flags }) =>
              Effect.gen(function* () {
                const [file, source] = faults[fault];
                const sub = path.join(dir, `${fault}-${Arr.join(flags, "")}`);
                const base = path.join(sub, "proofseam-baseline.json");
                const init = flags[1] === "init";
                putFile(sub)(file, source);
                if (!init) putFile(sub)("proofseam-baseline.json", baseline);
                const ran = yield* withoutRustGrammar(
                  runCli([
                    "analyze",
                    "--cwd",
                    sub,
                    "--json",
                    "--math-path",
                    "src/math/**",
                    ...flags,
                  ])
                );
                const report = yield* decodeAnalyze(ran.output);
                assert.strictEqual(ran.exitCode, 2, ran.output);
                assert.isFalse(report.ok);
                assert.isTrue(
                  Arr.some(
                    report.regressions,
                    (f) =>
                      f.code === "PROOFSEAM_ANALYZER_REFUSAL" &&
                      f.file === file &&
                      Str.includes(`[${fault}]`)(f.message)
                  ),
                  ran.output
                );
                assert.notInclude(report.baseline.resolved, file);
                assert.strictEqual(
                  fs.existsSync(base) ? fs.readFileSync(base, "utf8") : null,
                  init ? null : baseline
                );
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

          const linked = path.join(dir, "linked");
          putFile(linked)("src/shared.ts", "\n");
          fs.mkdirSync(path.join(linked, "src/math"));
          fs.symlinkSync("../shared.ts", path.join(linked, "src/math/fee.rs"));
          const prepared = yield* runCli([
            "analyze",
            "--cwd",
            linked,
            "--math-path",
            "src/math/**",
          ]);
          assert.strictEqual(prepared.exitCode, 0, prepared.output);

          const known = path.join(dir, "known");
          putFile(known)("src/math/fee.rs", DIRTY_RS);
          const args = ["--cwd", known, "--math-path", "src/math/**"];
          const init = yield* runCli([
            "analyze",
            ...args,
            "--baseline",
            "init",
          ]);
          assert.strictEqual(init.exitCode, 0);
          const accepted = yield* runCli(["analyze", ...args]);
          assert.strictEqual(accepted.exitCode, 0);
        })
      ).pipe(Effect.provide(NodeServices.layer)),
    { timeout: 60_000 }
  );

  it.effect(
    "keeps math scope when a math path is a symlink to a file outside it",
    () =>
      withConsumer((dir) =>
        Effect.gen(function* () {
          const sources = {
            rustClean: ["src/shared.rs", CLEAN_RS, 0],
            clean: ["src/shared.ts", CLEAN_TS, 0],
            dirty: ["src/shared.ts", DIRTY_TS, 2],
            broken: ["src/shared.ts", BROKEN_TS, 2],
            rust: ["src/shared.rs", DIRTY_RS, 2],
          } as const;
          const verdict = yield* exhaustive({
            axes: {
              state: ["rustClean", "clean", "dirty", "broken", "rust"] as const,
              link: ["file", "directory", "chain"] as const,
              sibling: [false, true] as const,
            },
            prop: ({ state, link, sibling }) =>
              Effect.gen(function* () {
                const [target, source, exitCode] = sources[state];
                const sub = path.join(
                  dir,
                  `link-${state}-${link}-${String(sibling)}`
                );
                const ext = path.extname(target);
                putFile(sub)(target, source);
                putFile(sub)("src/zz/keep.ts", NON_MATH_TS);
                const real = path.join(sub, target);
                if (sibling) putFile(sub)("src/math/clean.ts", CLEAN_TS);
                if (link === "directory") {
                  putFile(sub)(`src/common/fee${ext}`, source);
                  fs.mkdirSync(path.join(sub, "src/math"), { recursive: true });
                  fs.symlinkSync("../common", path.join(sub, "src/math/dir"));
                } else {
                  fs.mkdirSync(path.join(sub, "src/math"), { recursive: true });
                  const via =
                    link === "file" ? real : path.join(sub, `src/hop${ext}`);
                  if (link === "chain") fs.symlinkSync(real, via);
                  fs.symlinkSync(via, path.join(sub, `src/math/fee${ext}`));
                }
                const ran = yield* runCli([
                  "analyze",
                  "--cwd",
                  sub,
                  "--json",
                  "--math-path",
                  "src/math/**",
                ]);
                const report = yield* decodeAnalyze(ran.output);
                assert.strictEqual(ran.exitCode, exitCode, ran.output);
                assert.strictEqual(
                  Arr.some(report.findings, (f) =>
                    Str.startsWith("src/math/")(f.file)
                  ),
                  exitCode === 2,
                  ran.output
                );
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

          const cycles = yield* exhaustive({
            axes: {
              glob: [
                ["src/math/**", "Symlink cycle"],
                ["src/math/**/*.rs", "Symlink cycle"],
                ["src/math/**/*.js", "Symlink cycle"],
                ["src/math/*/fee.rs", "matches no file"],
                ["src/*/loop/math/*/*.rs", "Symlink cycle"],
                ["src/math/loop/math/clean.rs", undefined],
                ["src/math/*.rs", undefined],
                ["src/*/clean.rs", undefined],
                ["src/math/clean.rs", undefined],
              ] as const,
            },
            prop: ({ glob: [glob, refusal] }) =>
              Effect.gen(function* () {
                const sub = path.join(
                  dir,
                  `cycle-${Str.replaceAll("/", "_")(glob)}`
                );
                putFile(sub)("src/math/clean.rs", CLEAN_RS);
                putFile(sub)("src/math/clean.js", "export const one = 1;\n");
                fs.symlinkSync("..", path.join(sub, "src/math/loop"));
                const ran = yield* Effect.result(
                  runCli(["analyze", "--cwd", sub, "--math-path", glob])
                );
                assert.strictEqual(
                  Result.isFailure(ran),
                  refusal !== undefined,
                  glob
                );
                if (Result.isFailure(ran))
                  assert.include(ran.failure.message, refusal ?? "", glob);
                else assert.strictEqual(ran.success.exitCode, 0, glob);
              }),
          });
          assert.strictEqual(cycles._tag, "Passed", JSON.stringify(cycles));
        })
      ).pipe(Effect.provide(NodeServices.layer)),
    { timeout: 60_000 }
  );

  it.effect(
    "gates TS and Rust inputs fail-closed via proofseam gate zero-magic-constant",
    () => runGateZeroMagicTest(),
    { timeout: 60_000 }
  );

  it.effect(
    "wires --math-path and proofseam.json witness.mathPaths into proofseam analyze and MCP",
    () => runAnalyzeAndMcpTest(),
    { timeout: 60_000 }
  );
});
