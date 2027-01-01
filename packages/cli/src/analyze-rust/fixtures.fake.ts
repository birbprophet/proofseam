import * as fs from "node:fs";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Schema from "effect/Schema";

import { putFile } from "../consumer-harness.fake.ts";
import { AnalyzeReport, runCli } from "../index.ts";

export const RUST_DIRTY = Arr.join(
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

export const RUST_CLEAN = Arr.join(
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

const readUtf8 = (filePath: string) =>
  new TextDecoder("utf-8", { fatal: true }).decode(fs.readFileSync(filePath));

const plant = (
  dir: string,
  tree: Readonly<Record<string, string>> = MIXED_TREE
) => {
  const cwd = fs.mkdtempSync(path.join(dir, "rust-case-"));
  for (const [file, content] of Rec.toEntries(tree))
    putFile(cwd)(file, content);
  return cwd;
};

export const decodeAnalyze = Schema.decodeUnknownEffect(
  Schema.fromJsonString(AnalyzeReport)
);

export const decodeWitness = Schema.decodeUnknownEffect(
  Schema.fromJsonString(W.AnalysisReport)
);

const decodeBaseline = Schema.decodeUnknownEffect(
  Schema.fromJsonString(C.BaselineManifest)
);

export const expectedForLang = (lang: "omitted" | "ts" | "rust" | "auto") => {
  if (lang === "rust") return { scanned: 2, files: ["crates/sim/src/lib.rs"] };
  if (lang === "auto")
    return { scanned: 3, files: ["crates/sim/src/lib.rs", "src/app.ts"] };
  return { scanned: 1, files: ["src/app.ts"] };
};

export const modeFlagsFor = (mode: "check" | "preview" | "baseline-init") => {
  if (mode === "preview") return ["--preview"] as const;
  if (mode === "baseline-init") return ["--baseline", "init"] as const;
  return [] as const;
};

const checkLangScopeCase = (
  dir: string,
  via: "cli" | "witness",
  updateLang: "rust" | "ts"
) =>
  Effect.gen(function* () {
    const mixed = plant(dir, { "a.ts": TS_DIRTY, "b.rs": RUST_DIRTY });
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
        readUtf8(path.join(mixed, "proofseam-baseline.json"))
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
      readUtf8(path.join(mixed, "proofseam-baseline.json"))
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
  });

const checkTargetTsCase = (dir: string, via: "cli" | "witness") =>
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
      readUtf8(path.join(mixed, "proofseam-baseline.json"))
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
      readUtf8(path.join(mixed, "proofseam-baseline.json"))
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
  });

export const analyzeRustOps = {
  plant,
  checkLangScopeCase,
  checkTargetTsCase,
};
