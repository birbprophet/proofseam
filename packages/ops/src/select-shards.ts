import { readFileSync, realpathSync } from "node:fs";
import { resolve } from "node:path";
import { fileURLToPath } from "node:url";

import { runCli } from "./select-shards-lib/cli.ts";
import { importsOps, PARSE_MODULES } from "./select-shards-lib/imports.ts";

export { runCli };
export {
  type ScopeContext,
  type SelectPlan,
  selectPlan,
  selectShards,
} from "./select-shards-lib/routing.ts";
export {
  type SelectMatrixEntry,
  type SelectOutput,
  buildSelectOutput,
} from "./select-shards-lib/matrix.ts";
export {
  buildReverseImports,
  closeFormalSuites,
  closeTriggers,
  coreMbtFiles,
  helperFiles,
  readModules,
  readProductionModules,
  type SourceTree,
} from "./select-shards-lib/imports.ts";
export {
  allLeanModules,
  type CoreShard,
  deriveRuntimeDependents,
  type DogfoodShard,
  type FormalShard,
  formalSuiteSeconds,
  leanImportClosure,
  leanReverseClosure,
  packCoreShards,
  packDogfoodShards,
  packFormalShards,
  type RuntimeDependents,
  type RuntimeRule,
  runtimeSuitesForFile,
  rustTargetClosure,
  splitOriginal,
} from "./select-shards-lib/runtime-and-packing.ts";
export {
  diffSpecsJson,
  type FormalSuite,
  isUnsafePath,
  loadFormalSuites,
  loadSpecsTriggers,
  parseFormalSuites,
  parseSpecsTriggers,
  twinInputsOf,
} from "./select-shards-lib/specs.ts";
export {
  ALL_SHARDS,
  CORE_SHARD_COUNT,
  CORE_SHARD_TARGET_SECONDS,
  DOGFOOD_SHARD_COUNT,
  FORMAL_SHARD_TARGET_SECONDS,
  MAX_CONCURRENT_JOBS,
  MAX_FORMAL_SHARDS,
  SCOPED_FORMAL_SHARD_TARGET_SECONDS,
} from "./select-shards-lib/weights.ts";

const isMain = (): boolean => {
  const argv1 = process.argv[1];
  if (argv1 === undefined || argv1 === "") return false;
  try {
    return (
      realpathSync(resolve(argv1)) ===
      realpathSync(fileURLToPath(import.meta.url))
    );
  } catch {
    return false;
  }
};

if (isMain()) {
  if (process.argv[2] === PARSE_MODULES)
    process.stdout.write(
      importsOps.parseModules(
        readFileSync(0, "utf8"),
        process.argv[3] === "--production"
      )
    );
  else runCli();
}
