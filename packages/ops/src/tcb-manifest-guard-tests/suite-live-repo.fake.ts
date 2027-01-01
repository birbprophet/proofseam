import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Schema from "effect/Schema";

import {
  checkTcbManifest,
  checkTrustRootCoverage,
  MANIFEST_FILE,
} from "../tcb-manifest-guard/check.ts";
import { parseTcbManifest } from "../tcb-manifest-guard/schema.ts";
import {
  decodeText,
  expectSome,
  expectSuccess,
  ROOT,
  TIMEOUT,
} from "./shared.fake.ts";

const SCRIPT = "packages/ops/src/tcb-manifest-guard.ts";

const HOT_NBE_FILES = new Set([
  "rust/proofseam-kcheck-core/src/nbe/value.rs",
  "rust/proofseam-kcheck-core/src/nbe/eval.rs",
  "rust/proofseam-kcheck-core/src/nbe/check.rs",
  "rust/proofseam-kcheck-core/src/nbe/check/apply.rs",
  "rust/proofseam-kcheck-core/src/nbe/check/inner_memo.rs",
  "rust/proofseam-kcheck-core/src/nbe/constant.rs",
  "rust/proofseam-kcheck-core/src/nbe/constant/fit.rs",
  "rust/proofseam-kcheck-core/src/nbe/constant/proj_cache.rs",
]);

const ToolchainSchema = Schema.fromJsonString(
  Schema.Struct({
    guard: Schema.Struct({
      steps: Schema.Array(
        Schema.Struct({
          name: Schema.String,
          cmd: Schema.String,
          args: Schema.Array(Schema.String),
        })
      ),
    }),
  })
);

it.effect(
  "checked-in tcb.manifest.json passes live repo, CLI, coverage invariant, and toolchain wiring without locking hot NbE files",
  () =>
    Effect.gen(function* () {
      const manifestRaw = decodeText(
        fs.readFileSync(path.join(ROOT, MANIFEST_FILE))
      );
      const manifest = expectSuccess(parseTcbManifest(manifestRaw));
      const languages = new Set(Arr.map(manifest.files, (f) => f.language));
      assert.isTrue(languages.has("lean"));
      assert.isTrue(languages.has("rust"));
      assert.isTrue(languages.has("ts"));

      const pinned = new Set(Arr.map(manifest.files, (f) => f.path));
      for (const required of [
        "packages/core/src/verifier/lean-audit.ts",
        "packages/core/src/verifier/verdict-axioms.ts",
        "rust/proofseam-kcheck-core/src/level.rs",
        "rust/proofseam-kcheck-core/src/check.rs",
      ]) {
        assert.isTrue(
          pinned.has(required),
          `missing required trust-root file: ${required}`
        );
      }

      for (const entry of manifest.files) {
        assert.isFalse(
          HOT_NBE_FILES.has(entry.path),
          `hot NbE file must not be line-locked: ${entry.path}`
        );
      }
      assert.deepStrictEqual(
        checkTrustRootCoverage({
          rootReal: fs.realpathSync.native(ROOT),
          manifest,
        }),
        []
      );

      const leanDriver = expectSome(
        Arr.findFirst(
          manifest.files,
          (f) => f.path === "packages/core/src/verifier/lean-driver.ts"
        )
      );
      assert.strictEqual(leanDriver.embeddedLanguage, "lean");

      const live = checkTcbManifest(ROOT);
      assert.strictEqual(live.exitCode, 0, live.text);
      assert.match(live.text, /^tcb manifest guard: ok \(\d+ files\)\n$/u);

      const cliOk = spawnSync("bun", ["run", SCRIPT], {
        cwd: ROOT,
        encoding: "utf8",
      });
      assert.strictEqual(cliOk.status, 0, `${cliOk.stdout}\n${cliOk.stderr}`);
      assert.strictEqual(cliOk.stdout, live.text);

      const missingRoot = path.join(ROOT, ".nonexistent-tcb-root-check");
      const cliBad = spawnSync("bun", ["run", SCRIPT, missingRoot], {
        cwd: ROOT,
        encoding: "utf8",
      });
      assert.strictEqual(cliBad.status, 1);
      assert.match(cliBad.stdout, /^tcb manifest guard:/u);

      const toolchain = yield* Schema.decodeEffect(ToolchainSchema)(
        decodeText(fs.readFileSync(path.join(ROOT, "toolchain.manifest.json")))
      );
      const step = expectSome(
        Arr.findFirst(toolchain.guard.steps, (s) => s.name === "tcb-manifest")
      );
      assert.strictEqual(step.cmd, "bun");
      assert.deepStrictEqual([...step.args], ["run", SCRIPT]);
    }),
  TIMEOUT
);
