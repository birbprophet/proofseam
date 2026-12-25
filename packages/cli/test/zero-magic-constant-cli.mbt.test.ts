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
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { AnalyzeReport, runCli } from "../src/index.ts";
import { callMcpTool } from "../src/mcp.ts";
import { putFile, withConsumer } from "./consumer-harness.ts";

const TIMEOUT = 60_000;
const decodeAnalyze = S.decodeUnknownEffect(S.fromJsonString(AnalyzeReport));
const decodeVerdict = S.decodeUnknownResult(C.ZeroMagicConstantVerdict);

const CLEAN_TS =
  'import { getMint } from "@solana/spl-token";\nconst mint = await getMint(connection, key);\nexport const fee = (amount: bigint, config: { feeBps: bigint; bpsScale: bigint }) => (amount * config.feeBps) / config.bpsScale;\nexport const scale = (amount: bigint) => amount * (10n ** BigInt(mint.decimals));\n';
const CLEAN_RS =
  "use solana_program::rent::Rent;\npub fn fee(amount: u64, config: &Cfg) -> u64 { (amount * config.fee_bps) / config.bps_scale }\npub fn rent(space: usize) -> Result<u64, Err> { let r = Rent::get()?; Ok(r.minimum_balance(space)) }\n";
const DIRTY_TS =
  "const FEE = 30n;\nexport const fee = (amount: bigint) => (amount * FEE) / (5_000n + 5_000n);\n";
const DIRTY_RS =
  "const FEE: u64 = 30;\npub fn fee(amount: u64) -> u64 { (amount * FEE) / 0x2710_u64 }\n";
const BROKEN_TS = "export const fee = (a: bigint => a * ;\n";
const NON_MATH_TS = "export const UI_WIDTH = 1280;\n";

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
    TIMEOUT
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
    TIMEOUT
  );

  it.effect(
    "gates TS and Rust inputs fail-closed via proofseam gate zero-magic-constant",
    () =>
      withConsumer((dir) =>
        Effect.gen(function* () {
          const cases = {
            clean: {
              payload: JSON.stringify({
                schemaVersion: C.ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
                policy: { mathPaths: ["src/math/**", "programs/**/math/*.rs"] },
                files: [
                  { path: "src/math/fee.ts", source: CLEAN_TS },
                  { path: "programs/vault/math/fee.rs", source: CLEAN_RS },
                  { path: "src/ui/layout.ts", source: NON_MATH_TS },
                ],
              }),
              exitCode: 0,
              codes: [] as ReadonlyArray<C.ZeroMagicConstantViolationCode>,
            },
            dirtyTs: {
              payload: JSON.stringify({
                schemaVersion: C.ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
                policy: { mathPaths: ["src/math/**"] },
                files: [{ path: "src/math/fee.ts", source: DIRTY_TS }],
              }),
              exitCode: 2,
              codes: [
                "aliased-magic-constant",
                "hardcoded-magic-constant",
                "obfuscated-constant-expression",
              ] as ReadonlyArray<C.ZeroMagicConstantViolationCode>,
            },
            dirtyRs: {
              payload: JSON.stringify({
                schemaVersion: C.ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
                policy: { mathPaths: ["programs/**/math/*.rs"] },
                files: [
                  { path: "programs/vault/math/fee.rs", source: DIRTY_RS },
                ],
              }),
              exitCode: 2,
              codes: [
                "aliased-magic-constant",
                "hardcoded-magic-constant",
                "obfuscated-constant-expression",
              ] as ReadonlyArray<C.ZeroMagicConstantViolationCode>,
            },
            broken: {
              payload: JSON.stringify({
                schemaVersion: C.ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
                policy: { mathPaths: ["src/math/**"] },
                files: [{ path: "src/math/bad.ts", source: BROKEN_TS }],
              }),
              exitCode: 2,
              codes: [
                "unparseable-source",
              ] as ReadonlyArray<C.ZeroMagicConstantViolationCode>,
            },
            unsupported: {
              payload: JSON.stringify({
                schemaVersion: C.ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
                policy: { mathPaths: ["src/math/**"] },
                files: [{ path: "src/math/fee.sol", source: "contract X {}" }],
              }),
              exitCode: 2,
              codes: [
                "unsupported-target",
              ] as ReadonlyArray<C.ZeroMagicConstantViolationCode>,
            },
            idleGlob: {
              payload: JSON.stringify({
                schemaVersion: C.ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
                policy: { mathPaths: ["src/math/**", "src/risk/**"] },
                files: [{ path: "src/math/fee.ts", source: CLEAN_TS }],
              }),
              exitCode: 2,
              codes: [
                "empty-math-scope",
              ] as ReadonlyArray<C.ZeroMagicConstantViolationCode>,
            },
            emptyScope: {
              payload: JSON.stringify({
                schemaVersion: C.ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
                policy: { mathPaths: ["src/math/**"] },
                files: [{ path: "src/ui/layout.ts", source: NON_MATH_TS }],
              }),
              exitCode: 2,
              codes: [
                "empty-math-scope",
              ] as ReadonlyArray<C.ZeroMagicConstantViolationCode>,
            },
            badJson: {
              payload: "{broken",
              exitCode: 2,
              codes: [
                "invalid-input",
              ] as ReadonlyArray<C.ZeroMagicConstantViolationCode>,
            },
          } as const;

          const caseKeys = [
            "clean",
            "dirtyTs",
            "dirtyRs",
            "broken",
            "unsupported",
            "idleGlob",
            "emptyScope",
            "badJson",
          ] as const;

          const verdict = yield* exhaustive({
            axes: {
              kind: caseKeys,
              viaFlag: [false, true] as const,
            },
            prop: ({ kind, viaFlag }) =>
              Effect.gen(function* () {
                const entry = cases[kind];
                const file = path.join(dir, `${kind}-${String(viaFlag)}.json`);
                putFile(dir)(`${kind}-${String(viaFlag)}.json`, entry.payload);
                const args = viaFlag
                  ? ["gate", "zero-magic-constant", "--input", file, "--json"]
                  : ["gate", "zero-magic-constant", file, "--json"];
                const res = yield* runCli(args);
                assert.strictEqual(res.exitCode, entry.exitCode, kind);
                assert.strictEqual(res.gate?.gate, "zero-magic-constant", kind);
                assert.strictEqual(res.gate?.ok, entry.exitCode === 0, kind);
                const dec = decodeVerdict(res.gate?.verdict);
                assert.isTrue(Result.isSuccess(dec), kind);
                if (Result.isSuccess(dec)) {
                  assert.strictEqual(
                    dec.success.accepted,
                    entry.exitCode === 0,
                    kind
                  );
                  for (const expectedCode of entry.codes) {
                    assert.isTrue(
                      Arr.some(
                        dec.success.violations,
                        (v) => v.code === expectedCode
                      ),
                      `${kind}: missing ${expectedCode}`
                    );
                  }
                }
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

          const badFlag = yield* Effect.result(
            runCli([
              "gate",
              "zero-magic-constant",
              "--manifest",
              path.join(dir, "clean-false.json"),
            ])
          );
          assert.isTrue(Result.isFailure(badFlag));
          if (Result.isFailure(badFlag))
            assert.strictEqual(badFlag.failure.code, "usage");

          const missingFile = yield* runCli([
            "gate",
            "zero-magic-constant",
            path.join(dir, "missing.json"),
          ]);
          assert.strictEqual(missingFile.exitCode, 1);
          assert.strictEqual(missingFile.gate?.error?.code, "io");
        })
      ).pipe(Effect.provide(NodeServices.layer)),
    TIMEOUT
  );

  it.effect(
    "wires --math-path and proofseam.json witness.mathPaths into proofseam analyze and MCP",
    () =>
      withConsumer((dir) =>
        Effect.gen(function* () {
          const verdict = yield* exhaustive({
            axes: {
              state: ["clean", "dirtyTs", "dirtyRs", "unsupported"] as const,
              sourceMode: ["flag", "config"] as const,
              preview: [false, true] as const,
            },
            prop: ({ state, sourceMode, preview }) =>
              Effect.gen(function* () {
                const sub = path.join(
                  dir,
                  `az-${state}-${sourceMode}-${String(preview)}`
                );
                putFile(sub)("src/ui/layout.ts", NON_MATH_TS);
                putFile(sub)(
                  "src/math/fee.ts",
                  state === "dirtyTs" ? DIRTY_TS : CLEAN_TS
                );
                putFile(sub)(
                  "programs/vault/math/fee.rs",
                  state === "dirtyRs" ? DIRTY_RS : CLEAN_RS
                );
                if (state === "unsupported")
                  putFile(sub)("src/math/fee.py", "fee = amount * 30\n");
                if (sourceMode === "config") {
                  putFile(sub)(
                    "proofseam.json",
                    JSON.stringify({
                      version: 1,
                      mode: "gate",
                      witness: {
                        mathPaths: ["src/math/**", "programs/**/math/*.rs"],
                      },
                    })
                  );
                }
                const args = [
                  "analyze",
                  "--cwd",
                  sub,
                  "--json",
                  ...(preview ? ["--preview"] : []),
                  ...(sourceMode === "flag"
                    ? [
                        "--math-path",
                        "src/math/**",
                        "--math-path",
                        "programs/**/math/*.rs",
                      ]
                    : []),
                ];
                const ran = yield* runCli(args);
                const report = yield* decodeAnalyze(ran.output);
                const expectedDirty = state !== "clean";
                assert.strictEqual(
                  ran.exitCode,
                  state === "unsupported" || (expectedDirty && !preview)
                    ? 2
                    : 0,
                  `${state}/${sourceMode}/${String(preview)}`
                );
                assert.strictEqual(
                  report.findings.length > 0,
                  expectedDirty,
                  `${state}/${sourceMode}/${String(preview)}`
                );
                if (expectedDirty) {
                  assert.isTrue(
                    Arr.every(
                      report.findings,
                      (f) =>
                        f.code ===
                        (state === "unsupported"
                          ? "PROOFSEAM_ANALYZER_REFUSAL"
                          : "PROOFSEAM_MAGIC_CONSTANT")
                    )
                  );
                  if (state === "unsupported") {
                    assert.isTrue(
                      Arr.some(report.findings, (f) =>
                        Str.includes("[unsupported-target]")(f.message)
                      )
                    );
                  }
                }
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

          const governed = yield* exhaustive({
            axes: {
              modules: [undefined, ["src/config"]] as const,
              calls: [undefined, ["loadMarket"]] as const,
            },
            prop: ({ modules, calls }) =>
              Effect.gen(function* () {
                const sub = path.join(
                  dir,
                  `gov-${String(modules)}-${String(calls)}`
                );
                putFile(sub)(
                  "src/math/fee.ts",
                  'import { loadMarket } from "../config/market.ts";\nconst market = loadMarket();\nexport const fee = (a: bigint) => a * (10n ** BigInt(market.decimals));\n'
                );
                putFile(sub)(
                  "proofseam.json",
                  JSON.stringify({
                    version: 1,
                    mode: "gate",
                    witness: {
                      mathPaths: ["src/math/**"],
                      governedConfigModules: modules,
                      liveStateCalls: calls,
                    },
                  })
                );
                const ran = yield* runCli(["analyze", "--cwd", sub, "--json"]);
                const proven = modules !== undefined && calls !== undefined;
                assert.strictEqual(ran.exitCode, proven ? 0 : 2, ran.output);
              }),
          });
          assert.strictEqual(governed._tag, "Passed", JSON.stringify(governed));

          const idleDir = path.join(dir, "idle-math");
          putFile(idleDir)("src/ui/layout.ts", NON_MATH_TS);
          const idleRes = yield* Effect.result(
            runCli(["analyze", "--cwd", idleDir, "--math-path", "src/math/**"])
          );
          assert.isTrue(Result.isFailure(idleRes));
          if (Result.isFailure(idleRes))
            assert.strictEqual(idleRes.failure.code, "usage");

          const explainRes = yield* callMcpTool("proofseam_explain", {
            code: "PROOFSEAM_MAGIC_CONSTANT",
          });
          assert.isTrue(Result.isSuccess(explainRes));
          if (Result.isSuccess(explainRes)) {
            assert.isFalse(explainRes.success.isError);
            assert.strictEqual(
              explainRes.success.structuredContent["code"],
              "PROOFSEAM_MAGIC_CONSTANT"
            );
          }

          const mcpDir = path.join(dir, "mcp-math");
          putFile(mcpDir)("src/math/fee.ts", DIRTY_TS);
          const mcpAnalyze = yield* callMcpTool("proofseam_analyze", {
            cwd: mcpDir,
            mathPaths: ["src/math/**"],
          });
          assert.isTrue(Result.isSuccess(mcpAnalyze));
          if (Result.isSuccess(mcpAnalyze)) {
            assert.isFalse(mcpAnalyze.success.isError);
            assert.strictEqual(
              mcpAnalyze.success.structuredContent["exitCode"],
              2
            );
          }
        })
      ).pipe(Effect.provide(NodeServices.layer)),
    TIMEOUT
  );
});
