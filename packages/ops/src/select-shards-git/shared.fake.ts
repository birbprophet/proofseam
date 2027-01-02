import { execFile, execFileSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";
import { promisify } from "node:util";

import * as Arr from "effect/Array";
import * as R from "effect/Record";
import * as S from "effect/Schema";

export const execFileAsync = promisify(execFile);
const REPO_ROOT = path.resolve(import.meta.dirname, "../../../..");
export const readPath = execFileSync("bash", ["-c", 'printf %s "$PATH"'], {
  encoding: "utf8",
});
export const BREAKS = Arr.makeBy(40, () => ({
  file: "docs/a.md",
  find: "a",
  replace: "b",
}));
export const WITNESS = "packages/ops/src/fixtures/witness";
export const SCRIPT = "packages/ops/src/select-shards.ts";
export const SCRIPT_FILES = [
  SCRIPT,
  "packages/ops/src/select-shards-lib/weights.ts",
  "packages/ops/src/select-shards-lib/weights-run.ts",
  "packages/ops/src/select-shards-lib/weights-verifier.ts",
  "packages/ops/src/select-shards-lib/routing.ts",
  "packages/ops/src/select-shards-lib/matrix.ts",
  "packages/ops/src/select-shards-lib/cli.ts",
  "packages/ops/src/select-shards-lib/specs.ts",
  "packages/ops/src/select-shards-lib/imports.ts",
  "packages/ops/src/select-shards-lib/imports-parse.ts",
  "packages/ops/src/select-shards-lib/packing.ts",
  "packages/ops/src/select-shards-lib/runtime-and-packing.ts",
] as const;
export const UNLOADABLE_SOURCES = [
  "export const value = ;",
  'import { a b } from "./second.ts";',
] as const;
export const FIXTURE_TSCONFIG = JSON.stringify({
  compilerOptions: {
    paths: {
      "@proofseam/core/*": ["./packages/core/absent/*.ts"],
      "@proofseam/core/witness": [`./${WITNESS}/nested/index.ts`],
      "@proofseam/core/witness/*": [`./${WITNESS}/*.ts`],
      "@proofseam/core/helpers/*": [`./${WITNESS}/*`],
      "@proofseam/core/source/*": [`./packages/core/src/witness/*.ts`],
    },
  },
});

export const readSelectShardsSources = (): Readonly<Record<string, string>> =>
  R.fromEntries(
    Arr.map(SCRIPT_FILES, (file) => [
      file,
      new TextDecoder("utf-8", { fatal: true }).decode(
        fs.readFileSync(path.join(REPO_ROOT, file))
      ),
    ])
  );

export const decodeMatrix = S.decodeUnknownSync(
  S.fromJsonString(
    S.Array(
      S.Struct({
        formal: S.Boolean,
        formal_scoped: S.optionalKey(S.Boolean),
        formal_slots: S.optionalKey(S.String),
        formal_total: S.optionalKey(S.Number),
        lean: S.Boolean,
        core_mbt: S.Boolean,
        dogfood: S.Boolean,
      })
    )
  )
);
