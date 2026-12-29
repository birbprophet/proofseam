import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import { AnalyzeReport, runCli } from "./index.ts";
import { callMcpTool } from "./mcp.ts";

const TIMEOUT = 60_000;

const RUST_DIRTY = Arr.join(
  [
    "use std::collections::HashMap;",
    "use std::time::SystemTime;",
    "static mut GLOBAL_SEQ: u64 = 0;",
    "pub fn tick(x: f64) -> bool {",
    "  let mut m = HashMap::new();",
    "  let _t = SystemTime::now();",
    "  m.insert(1, x);",
    "  x == 0.0",
    "}",
    "",
  ],
  "\n"
);

const RUST_CLEAN = Arr.join(
  [
    "use std::collections::BTreeMap;",
    "use std::time::Duration;",
    "pub static MAX_STEPS: usize = 128;",
    "pub fn step(a: f64, b: f64) -> bool {",
    "  let mut m = BTreeMap::new();",
    "  m.insert(1_u64, Duration::from_millis(10));",
    "  a.total_cmp(&b) == std::cmp::Ordering::Equal",
    "}",
    "",
  ],
  "\n"
);

const TS_DIRTY = "export const stamp = () => Date.now();\n";

const MIXED_TREE = {
  "src/app.ts": TS_DIRTY,
  "crates/sim/src/lib.rs": RUST_DIRTY,
  "crates/sim/src/clean.rs": RUST_CLEAN,
  "crates/sim/target/debug/build/generated.rs": RUST_DIRTY,
} as const;

const plant = (
  dir: string,
  tree: Readonly<Record<string, string>> = MIXED_TREE
) => {
  const cwd = fs.mkdtempSync(path.join(dir, "rust-case-"));
  for (const [file, content] of Rec.toEntries(tree))
    putFile(cwd)(file, content);
  return cwd;
};

const decodeAnalyze = Schema.decodeUnknownEffect(
  Schema.fromJsonString(AnalyzeReport)
);
const decodeWitness = Schema.decodeUnknownEffect(
  Schema.fromJsonString(W.AnalysisReport)
);
const decodeBaseline = Schema.decodeUnknownEffect(
  Schema.fromJsonString(C.BaselineManifest)
);

const expectedForLang = (lang: "omitted" | "ts" | "rust" | "auto") => {
  if (lang === "rust") return { scanned: 2, files: ["crates/sim/src/lib.rs"] };
  if (lang === "auto")
    return {
      scanned: 3,
      files: ["crates/sim/src/lib.rs", "src/app.ts"],
    };
  return { scanned: 1, files: ["src/app.ts"] };
};

const modeFlagsFor = (mode: "check" | "preview" | "baseline-init") => {
  if (mode === "preview") return ["--preview"] as const;
  if (mode === "baseline-init") return ["--baseline", "init"] as const;
  return [] as const;
};

it.live(
  "routes --lang ts, rust, auto, and default consistently across CLI, witness, and MCP while skipping target/",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            lang: ["omitted", "ts", "rust", "auto"] as const,
            via: ["cli", "witness", "mcp"] as const,
          },
          prop: ({ lang, via }) =>
            Effect.gen(function* () {
              const cwd = plant(dir);
              fs.symlinkSync(
                path.join(cwd, "nonexistent.rs"),
                path.join(cwd, "crates/sim/target/dangling.rs")
              );
              if (lang === "rust") {
                const outside = fs.mkdtempSync(path.join(dir, "target-out-"));
                fs.symlinkSync(
                  outside,
                  path.join(cwd, "crates/sim/target/ext")
                );
              }
              const expected = expectedForLang(lang);
              const expectedLang = lang === "omitted" ? undefined : lang;
              const flagArgs = lang === "omitted" ? [] : ["--lang", lang];

              if (via === "mcp") {
                const called = yield* Effect.fromResult(
                  yield* callMcpTool("proofseam_analyze", {
                    cwd,
                    ...(expectedLang === undefined
                      ? {}
                      : { lang: expectedLang }),
                  })
                );
                assert.isFalse(called.isError);
                assert.strictEqual(
                  called.structuredContent["scannedFiles"],
                  expected.scanned
                );
                assert.strictEqual(
                  called.structuredContent["lang"],
                  expectedLang
                );
                assert.strictEqual(called.structuredContent["exitCode"], 2);
                const rawFindings = called.structuredContent["findings"];
                assert.isTrue(Arr.isArray(rawFindings));
                if (Arr.isArray(rawFindings)) {
                  const files = Arr.sort(
                    Arr.dedupe(
                      Arr.map(rawFindings, (f) =>
                        typeof f === "object" && f !== null && "file" in f
                          ? String((f as { readonly file: unknown }).file)
                          : ""
                      )
                    ),
                    Order.String
                  );
                  assert.deepStrictEqual(files, expected.files);
                }
                return;
              }

              if (via === "witness") {
                const res = yield* W.runCli([
                  "analyze",
                  "--cwd",
                  cwd,
                  "--json",
                  ...flagArgs,
                ]);
                assert.strictEqual(res.exitCode, 2);
                const report = yield* decodeWitness(res.output);
                assert.strictEqual(report.scannedFiles, expected.scanned);
                assert.strictEqual(report.lang, expectedLang);
                const files = Arr.sort(
                  Arr.dedupe(Arr.map(report.findings, (f) => f.file)),
                  Order.String
                );
                assert.deepStrictEqual(files, expected.files);
                assert.isFalse(
                  Arr.some(report.findings, (f) =>
                    Str.includes("target/")(f.file)
                  )
                );
                return;
              }

              const ran = yield* runCli([
                "analyze",
                "--cwd",
                cwd,
                "--json",
                ...flagArgs,
              ]);
              assert.strictEqual(ran.exitCode, 2);
              const report = yield* decodeAnalyze(ran.output);
              assert.strictEqual(report.scannedFiles, expected.scanned);
              assert.strictEqual(report.lang, expectedLang);
              const files = Arr.sort(
                Arr.dedupe(Arr.map(report.findings, (f) => f.file)),
                Order.String
              );
              assert.deepStrictEqual(files, expected.files);
              assert.isFalse(
                Arr.some(report.findings, (f) =>
                  Str.includes("target/")(f.file)
                )
              );
              if (lang === "rust") {
                const rustLines = Arr.map(report.findings, (f) => [
                  f.line,
                  f.code,
                ]);
                assert.deepStrictEqual(rustLines, [
                  [3, "PROOFSEAM_UNSAFE_CODE"],
                  [5, "PROOFSEAM_NONDETERMINISM"],
                  [6, "PROOFSEAM_NONDETERMINISM"],
                  [8, "PROOFSEAM_UNSAFE_CODE"],
                ]);
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const invalidVerdict = yield* exhaustive({
          axes: {
            bad: ["python", "rs", ""] as const,
            via: ["cli", "witness", "mcp"] as const,
          },
          prop: ({ bad, via }) =>
            Effect.gen(function* () {
              const cwd = plant(dir);
              if (via === "mcp") {
                const res = yield* Effect.fromResult(
                  yield* callMcpTool("proofseam_analyze", { cwd, lang: bad })
                );
                assert.isTrue(res.isError);
                return;
              }
              if (via === "witness") {
                const res = yield* Effect.result(
                  W.runCli(["analyze", "--cwd", cwd, "--lang", bad])
                );
                assert.isTrue(Result.isFailure(res));
                return;
              }
              const res = yield* Effect.result(
                runCli(["analyze", "--cwd", cwd, "--lang", bad])
              );
              assert.isTrue(Result.isFailure(res));
              if (Result.isFailure(res))
                assert.strictEqual(res.failure.code, "usage");
            }),
        });
        assert.strictEqual(
          invalidVerdict._tag,
          "Passed",
          JSON.stringify(invalidVerdict)
        );

        const nonAnalyzeWitness = yield* Effect.result(
          W.runCli(["--lang", "rust"])
        );
        assert.isTrue(Result.isFailure(nonAnalyzeWitness));
        if (Result.isFailure(nonAnalyzeWitness))
          assert.include(
            nonAnalyzeWitness.failure.message,
            "--lang needs analyze"
          );

        const help = yield* runCli(["analyze", "--help"]);
        assert.strictEqual(help.exitCode, 0);
        assert.include(help.output, "--lang ts|rust|auto");
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

it.live(
  "enforces symlink confinement, baseline ratcheting, and fail-closed refusal on unclosed Rust tokens",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const symVerdict = yield* exhaustive({
          axes: {
            lang: ["rust", "auto"] as const,
            via: ["cli", "witness"] as const,
            kind: ["escape-file", "escape-dir", "broken-file"] as const,
          },
          prop: ({ lang, via, kind }) =>
            Effect.gen(function* () {
              const outside = fs.mkdtempSync(path.join(dir, "outside-"));
              putFile(outside)("evil.rs", RUST_DIRTY);
              const cwd = plant(dir, { "src/clean.rs": RUST_CLEAN });
              if (kind === "escape-file") {
                fs.symlinkSync(
                  path.join(outside, "evil.rs"),
                  path.join(cwd, "src/link.rs")
                );
              } else if (kind === "escape-dir") {
                fs.symlinkSync(outside, path.join(cwd, "src/ext"));
              } else {
                fs.symlinkSync(
                  path.join(cwd, "src/missing.rs"),
                  path.join(cwd, "src/broken.rs")
                );
              }
              if (via === "cli") {
                const res = yield* Effect.result(
                  runCli(["analyze", "--cwd", cwd, "--lang", lang])
                );
                assert.isTrue(Result.isFailure(res), `${lang}/${via}/${kind}`);
                return;
              }
              const res = yield* Effect.result(
                W.runCli(["analyze", "--cwd", cwd, "--lang", lang])
              );
              assert.isTrue(Result.isFailure(res), `${lang}/${via}/${kind}`);
            }),
        });
        assert.strictEqual(
          symVerdict._tag,
          "Passed",
          JSON.stringify(symVerdict)
        );

        const unclosedVerdict = yield* exhaustive({
          axes: {
            mode: ["check", "preview", "baseline-init"] as const,
            via: ["cli", "witness"] as const,
          },
          prop: ({ mode, via }) =>
            Effect.gen(function* () {
              const cwd = plant(dir, {
                "src/broken.rs": "/* unclosed block comment\n",
              });
              const modeArgs = modeFlagsFor(mode);
              if (via === "cli") {
                const ran = yield* runCli([
                  "analyze",
                  "--cwd",
                  cwd,
                  "--lang",
                  "rust",
                  "--json",
                  ...modeArgs,
                ]);
                assert.strictEqual(ran.exitCode, 2, `${mode}/${via}`);
                const report = yield* decodeAnalyze(ran.output);
                assert.isFalse(report.ok);
                assert.strictEqual(
                  report.findings[0]?.code,
                  "PROOFSEAM_ANALYZER_REFUSAL"
                );
                assert.isFalse(
                  fs.existsSync(path.join(cwd, "proofseam-baseline.json"))
                );
              } else {
                const ran = yield* W.runCli([
                  "analyze",
                  "--cwd",
                  cwd,
                  "--lang",
                  "rust",
                  "--json",
                  ...modeArgs,
                ]);
                assert.strictEqual(ran.exitCode, 2, `${mode}/${via}`);
                const report = yield* decodeWitness(ran.output);
                assert.isFalse(report.ok);
                assert.strictEqual(
                  report.findings[0]?.code,
                  "PROOFSEAM_ANALYZER_REFUSAL"
                );
                assert.isFalse(
                  fs.existsSync(path.join(cwd, "proofseam-baseline.json"))
                );
              }
            }),
        });
        assert.strictEqual(
          unclosedVerdict._tag,
          "Passed",
          JSON.stringify(unclosedVerdict)
        );

        const cwd = plant(dir, {
          "src/a.rs": RUST_DIRTY,
          "src/b.rs": RUST_CLEAN,
        });
        const init = yield* runCli([
          "analyze",
          "--cwd",
          cwd,
          "--lang",
          "rust",
          "--baseline",
          "init",
          "--json",
        ]);
        assert.strictEqual(init.exitCode, 0);
        const initRep = yield* decodeAnalyze(init.output);
        assert.isTrue(initRep.baseline.wrote);
        assert.strictEqual(initRep.baseline.entryCount, 1);

        const cleanCheck = yield* runCli([
          "analyze",
          "--cwd",
          cwd,
          "--lang",
          "rust",
          "--json",
        ]);
        assert.strictEqual(cleanCheck.exitCode, 0);

        putFile(cwd)("src/b.rs", "fn bad() { let _ = rand::thread_rng(); }\n");
        const regressed = yield* runCli([
          "analyze",
          "--cwd",
          cwd,
          "--lang",
          "rust",
          "--json",
        ]);
        assert.strictEqual(regressed.exitCode, 2);
        const regRep = yield* decodeAnalyze(regressed.output);
        assert.strictEqual(regRep.regressions.length, 1);
        assert.strictEqual(regRep.regressions[0]?.file, "src/b.rs");

        putFile(cwd)("src/a.rs", RUST_CLEAN);
        putFile(cwd)("src/b.rs", RUST_CLEAN);
        const ratcheted = yield* runCli([
          "analyze",
          "--cwd",
          cwd,
          "--lang",
          "rust",
          "--baseline",
          "update",
          "--json",
        ]);
        assert.strictEqual(ratcheted.exitCode, 0);
        const ratRep = yield* decodeAnalyze(ratcheted.output);
        assert.strictEqual(ratRep.baseline.entryCount, 0);
        assert.deepStrictEqual(ratRep.baseline.resolved, ["src/a.rs"]);

        const langScopeVerdict = yield* exhaustive({
          axes: {
            via: ["cli", "witness"] as const,
            updateLang: ["rust", "ts"] as const,
          },
          prop: ({ via, updateLang }) =>
            Effect.gen(function* () {
              const mixed = plant(dir, {
                "a.ts": TS_DIRTY,
                "b.rs": RUST_DIRTY,
              });
              const fixedFile = updateLang === "rust" ? "b.rs" : "a.ts";
              const keptFile = updateLang === "rust" ? "a.ts" : "b.rs";
              const fixedSrc =
                updateLang === "rust" ? RUST_CLEAN : "export const ok = 1;\n";

              if (via === "cli") {
                const initAuto = yield* runCli([
                  "analyze",
                  "--cwd",
                  mixed,
                  "--lang",
                  "auto",
                  "--baseline",
                  "init",
                  "--json",
                ]);
                assert.strictEqual(initAuto.exitCode, 0);
                const initAutoRep = yield* decodeAnalyze(initAuto.output);
                assert.strictEqual(initAutoRep.baseline.entryCount, 2);

                putFile(mixed)(fixedFile, fixedSrc);
                const upd = yield* runCli([
                  "analyze",
                  "--cwd",
                  mixed,
                  "--lang",
                  updateLang,
                  "--baseline",
                  "update",
                  "--json",
                ]);
                assert.strictEqual(upd.exitCode, 0);
                const updRep = yield* decodeAnalyze(upd.output);
                assert.strictEqual(updRep.baseline.entryCount, 1);
                assert.deepStrictEqual(updRep.baseline.resolved, [fixedFile]);

                const verifyAuto = yield* runCli([
                  "analyze",
                  "--cwd",
                  mixed,
                  "--lang",
                  "auto",
                  "--json",
                ]);
                assert.strictEqual(verifyAuto.exitCode, 0);
                const verifyAutoRep = yield* decodeAnalyze(verifyAuto.output);
                assert.strictEqual(verifyAutoRep.baseline.entryCount, 1);
                const rawBase = yield* decodeBaseline(
                  fs.readFileSync(
                    path.join(mixed, "proofseam-baseline.json"),
                    "utf8"
                  )
                );
                assert.deepStrictEqual(
                  Arr.map(rawBase.entries, (e) => e.file),
                  [keptFile]
                );
                return;
              }

              const initW = yield* W.runCli([
                "analyze",
                "--cwd",
                mixed,
                "--lang",
                "auto",
                "--baseline",
                "init",
                "--json",
              ]);
              assert.strictEqual(initW.exitCode, 0);

              putFile(mixed)(fixedFile, fixedSrc);
              const updW = yield* W.runCli([
                "analyze",
                "--cwd",
                mixed,
                "--lang",
                updateLang,
                "--baseline",
                "update",
                "--json",
              ]);
              assert.strictEqual(updW.exitCode, 0);
              const rawBase = yield* decodeBaseline(
                fs.readFileSync(
                  path.join(mixed, "proofseam-baseline.json"),
                  "utf8"
                )
              );
              assert.deepStrictEqual(
                Arr.map(rawBase.entries, (e) => e.file),
                [keptFile]
              );

              const verifyW = yield* W.runCli([
                "analyze",
                "--cwd",
                mixed,
                "--lang",
                "auto",
                "--json",
              ]);
              assert.strictEqual(verifyW.exitCode, 0);
            }),
        });
        assert.strictEqual(
          langScopeVerdict._tag,
          "Passed",
          JSON.stringify(langScopeVerdict)
        );

        const targetTsVerdict = yield* exhaustive({
          axes: {
            via: ["cli", "witness"] as const,
          },
          prop: ({ via }) =>
            Effect.gen(function* () {
              const mixed = plant(dir, {
                "target/a.ts": TS_DIRTY,
                "c.ts": TS_DIRTY,
                "b.rs": RUST_CLEAN,
                "crates/sim/target/gen.rs": RUST_DIRTY,
              });
              const run = (args: ReadonlyArray<string>) =>
                via === "cli" ? runCli(args) : W.runCli(args);

              const initTs = yield* run([
                "analyze",
                "--cwd",
                mixed,
                "--lang",
                "ts",
                "--baseline",
                "init",
                "--json",
              ]);
              assert.strictEqual(initTs.exitCode, 0, via);
              const initBase = yield* decodeBaseline(
                fs.readFileSync(
                  path.join(mixed, "proofseam-baseline.json"),
                  "utf8"
                )
              );
              assert.deepStrictEqual(
                Arr.map(initBase.entries, (e) => e.file),
                ["c.ts", "target/a.ts"],
                via
              );

              putFile(mixed)("c.ts", "export const ok = 1;\n");
              const updAuto = yield* run([
                "analyze",
                "--cwd",
                mixed,
                "--lang",
                "auto",
                "--baseline",
                "update",
                "--json",
              ]);
              assert.strictEqual(updAuto.exitCode, 0, via);
              const updBase = yield* decodeBaseline(
                fs.readFileSync(
                  path.join(mixed, "proofseam-baseline.json"),
                  "utf8"
                )
              );
              assert.deepStrictEqual(
                Arr.map(updBase.entries, (e) => e.file),
                ["target/a.ts"],
                via
              );

              const checkTs = yield* run([
                "analyze",
                "--cwd",
                mixed,
                "--lang",
                "ts",
                "--json",
              ]);
              assert.strictEqual(checkTs.exitCode, 0, via);
            }),
        });
        assert.strictEqual(
          targetTsVerdict._tag,
          "Passed",
          JSON.stringify(targetTsVerdict)
        );
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);
