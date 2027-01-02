import { execFileSync } from "node:child_process";
import { appendFileSync, readFileSync, realpathSync } from "node:fs";
import { resolve } from "node:path";
import { fileURLToPath } from "node:url";

import {
  buildReverseImports,
  closeFormalSuites,
  closeTriggers,
  coreMbtFiles,
  importsOps,
  PARSE_MODULES,
  readProductionModules,
  type SourceTree,
} from "./select-shards-lib/imports.ts";
import {
  allLeanModules,
  BUG_REPLAY_MANIFEST_PATH,
  CONTRACT_LOCK_PATH,
  deriveRuntimeDependents,
  leanReverseClosure,
  packCoreShards,
  packDogfoodShards,
  packSlots,
  type RuntimeDependents,
  runtimeSuitesForFile,
  TCB_MANIFEST_PATH,
} from "./select-shards-lib/runtime-and-packing.ts";
import {
  diffSpecsJson,
  type FormalSuite,
  isUnsafePath,
  loadFormalSuites,
  loadSpecsTriggers,
  readSpecs,
  resolveSpecsManifest,
  twinInputsOf,
} from "./select-shards-lib/specs.ts";
import {
  ALL_SHARDS,
  BAD_GLOB,
  CLI_TOOLING,
  CODE_FILE,
  CORE_SHARD_COUNT,
  CORE_SHARD_TARGET_SECONDS,
  DOGFOOD_MINT_ARTIFACTS,
  DOGFOOD_SHARD_COUNT,
  FORMAL_SHARD_TARGET_SECONDS,
  KCHECK_REPLAY,
  MAX_BUFFER,
  MAX_CONCURRENT_JOBS,
  MAX_FORMAL_SHARDS,
  PKG_CODE,
  PROOF_SOURCE,
  SCOPED_FORMAL_SHARD_TARGET_SECONDS,
} from "./select-shards-lib/weights.ts";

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

const FAIL = new Set<string>([
  "packages/core/src/specs-anchors-runner.fake.ts",
  "bun.lock",
  "toolchain.manifest.json",
  ".node-version",
  ".github/workflows/ready.yml",
  "packages/ops/src/select-shards.ts",
  "packages/ops/src/select-shards-lib/weights.ts",
  "packages/ops/src/select-shards-lib/specs.ts",
  "packages/ops/src/select-shards-lib/imports.ts",
  "packages/ops/src/select-shards-lib/runtime-and-packing.ts",
  "lean/lakefile.toml",
  "lean/lake-manifest.json",
  "lean/lean-toolchain",
  "rust/Cargo.lock",
  "rust-toolchain.toml",
  "packages/core/src/index.ts",
  "packages/core/src/mem.ts",
  "packages/core/src/contract/index.ts",
]);

const FAIL_BASENAME =
  /(^|\/)(package\.json|tsconfig[^/]*\.json|vite\.config\.ts|Cargo\.toml)$/u;

const FIXED_NON_SHARD_JOBS = 7;

const under = (f: string, prefix: string): boolean =>
  f === prefix || f.startsWith(`${prefix}/`);
const below = (f: string, prefix: string): boolean =>
  f.startsWith(`${prefix}/`);
const isSpecsManifestFile = (f: string): boolean =>
  f === "specs.json" || (f.startsWith("formal/specs/") && f.endsWith(".json"));

export interface ScopeContext {
  readonly dependents?: ReadonlyMap<string, ReadonlySet<string>>;
  readonly coreCandidates?: ReadonlyArray<string>;
  readonly leanModules?: ReadonlyArray<string>;
  readonly twinInputs?: ReadonlySet<string>;
  readonly specsAffected?: ReadonlyArray<string>;
  readonly tree?: SourceTree;
  readonly suites?: ReadonlyArray<FormalSuite>;
  readonly runtimeDependents?: RuntimeDependents;
}

const isDogfoodFullTrigger = (f: string): boolean =>
  under(f, "packages/cli") ||
  f === "lean/proofseam.lean" ||
  under(f, "packages/ops/src/fixtures") ||
  under(f, "rust/proofseam-core") ||
  (f.startsWith("packages/ops/src/dogfood-") && !PROOF_SOURCE.test(f)) ||
  ((below(f, "packages/core/src/verifier") ||
    below(f, "packages/core/src/witness")) &&
    !PROOF_SOURCE.test(f));

const leanAuditInputs = new Set([
  "packages/core/src/realize/strict-lean-audit.mbt.test.ts",
  "packages/core/src/realize/rust-crate-lean.ts",
  "packages/core/src/realize/rust-crate-exec.ts",
  "packages/core/src/verifier/verdict-axioms.ts",
  "packages/core/src/verifier/statement-inspect.ts",
  "packages/core/src/verifier/statement-inspect/driver.ts",
  "packages/core/src/verifier/statement-inspect/output.ts",
  "packages/core/src/verifier/statement-inspect/scan.ts",
  "lean/lean-toolchain",
  "packages/core/src/realize/arith-parity.mbt.test.ts",
  "packages/core/src/realize/aeneas-differential.mbt.test.ts",
  "packages/core/src/realize/lean-root-audit.ts",
  "packages/core/src/realize/lean-rust-diff.ts",
]);

const routeFiles = (
  files: ReadonlyArray<unknown>,
  triggers: ReadonlySet<string>,
  context?: ScopeContext
): SelectPlan => {
  const selected = new Set<string>();
  let fullFormal = false;
  let reason = "";
  let fullCore = false;
  let fullDogfood = false;
  let usedSpecsDiff = false;
  const formalTargets = new Set<string>();
  const coreRoots = new Set<string>();
  const changedLean: Array<string> = [];
  const dogfoodRoots = new Set<string>();
  const add = (...ids: ReadonlyArray<string>): void => {
    for (const id of ids) selected.add(id);
  };
  const fallback = (cause: string): SelectPlan => ({
    reason: cause,
    ids: [...ALL_SHARDS],
    fullFormal: true,
  });
  const dependents = context?.dependents;
  const canScopeCore =
    dependents !== undefined && context?.coreCandidates !== undefined;

  const flags = {
    fullFormal,
    fullCore,
    fullDogfood,
    usedSpecsDiff,
    usedDerivedTargets: false,
  };
  const runtime =
    context?.runtimeDependents ??
    (context !== undefined &&
    context.tree !== undefined &&
    context.suites !== undefined
      ? deriveRuntimeDependents({ tree: context.tree, suites: context.suites })
      : undefined);
  const runtimeTargets = new Set<string>();
  let reverseOnly = false;
  const addRuntimeTargets = (f: string): void => {
    if (runtime === undefined) return;
    const hit = runtimeSuitesForFile({ file: f, runtime });
    if (hit.size === 0) return;
    flags.usedDerivedTargets = true;
    for (const suite of hit) runtimeTargets.add(suite);
  };
  const routeSingle = (f: string, fromClosure: boolean): boolean => {
    const lower = f.toLowerCase();
    if (!fromClosure) {
      if (
        triggers.has(f) ||
        lower.endsWith(".spock") ||
        lower.endsWith(".spec.json")
      ) {
        add("formal");
        if (lower.endsWith(".spock") || lower.endsWith(".spec.json")) {
          flags.fullFormal = true;
          reason = `formal input ${f}`;
        } else formalTargets.add(f);
      }
    }
    if (
      f === "packages/ops/src/lean-check.ts" ||
      f === "packages/ops/src/lean-check-static.ts" ||
      f === "packages/core/src/realize/sdf-equiv.mbt.test.ts"
    ) {
      add("lean");
      return true;
    }
    if (
      f === "packages/ops/src/arena-kcheck.ts" ||
      (below(f, "packages/ops/src/arena-kcheck") && CODE_FILE.test(f)) ||
      f === "packages/ops/src/kcheck-bench.ts" ||
      (below(f, "packages/ops/src/kcheck-bench") && CODE_FILE.test(f)) ||
      f === "packages/ops/src/bug-replay.ts" ||
      (below(f, "packages/ops/src/bug-replay") && CODE_FILE.test(f)) ||
      f === "packages/ops/src/bug-replay.manifest.json"
    ) {
      add("packages");
      return true;
    }
    if (under(f, "examples/quickstart")) {
      add("packages", "core-mbt");
      flags.fullDogfood = true;
      flags.fullCore = true;
      return true;
    }
    if (
      under(f, "docs") ||
      under(f, "apps/web") ||
      under(f, "examples") ||
      (!f.includes("/") && f.endsWith(".md"))
    )
      return true;
    if (f === "rust/proofseam-core/examples/arith_eval.rs") add("lean");
    if (below(f, "rust/proofseam-kcheck/vectors/conformance")) add("lean");
    if (f === "rust/proofseam-kcheck/vectors/whnf-boundary.ndjson") add("lean");
    for (const [artifact, mod] of DOGFOOD_MINT_ARTIFACTS)
      if (under(f, artifact)) dogfoodRoots.add(mod);
    if (
      under(f, "packages/cli") ||
      CLI_TOOLING.test(f) ||
      (below(f, "packages/ops/src") && PROOF_SOURCE.test(f))
    ) {
      add("packages", "core-mbt");
      if (
        canScopeCore &&
        CODE_FILE.test(f) &&
        !under(f, "packages/ops/src/fixtures")
      )
        coreRoots.add(f);
      else flags.fullCore = true;
      if (isDogfoodFullTrigger(f)) flags.fullDogfood = true;
      return true;
    }
    if (
      f === "packages/ops/src/tcb-manifest-guard.ts" ||
      f === "packages/ops/src/tcb-manifest-guard/tcb.manifest.json" ||
      (below(f, "packages/ops/src/tcb-manifest-guard") && CODE_FILE.test(f)) ||
      f === "packages/ops/src/eager-import-guard.ts" ||
      (below(f, "packages/ops/src/eager-import-guard") && CODE_FILE.test(f)) ||
      f === "packages/ops/src/kcheck-alloc-guard.ts" ||
      (below(f, "packages/ops/src/kcheck-alloc-guard") && CODE_FILE.test(f))
    ) {
      add("packages");
      if (canScopeCore && CODE_FILE.test(f)) {
        const candidateSet = new Set(context.coreCandidates);
        const reached = importsOps.reverseClosureOf([f], dependents);
        if ([...reached].some((dep) => candidateSet.has(dep))) {
          add("core-mbt");
          coreRoots.add(f);
        }
      }
      return true;
    }
    if (
      f === "packages/ops/src/driver-catch-guard.ts" ||
      (below(f, "packages/ops/src/driver-catch-guard") && CODE_FILE.test(f))
    ) {
      add("core-mbt");
      if (
        canScopeCore &&
        context.coreCandidates.includes(
          "packages/ops/src/driver-catch-guard.mbt.test.ts"
        )
      ) {
        coreRoots.add(f);
        if (f === "packages/ops/src/driver-catch-guard.ts")
          coreRoots.add("packages/ops/src/driver-catch-guard.mbt.test.ts");
      } else flags.fullCore = true;
      return true;
    }
    if (
      f === "packages/ops/src/kcheck-self-check.ts" ||
      (below(f, "packages/ops/src/kcheck-optimize-gate") && CODE_FILE.test(f))
    ) {
      if (!fromClosure) add("lean");
      add("packages", "core-mbt");
      if (
        canScopeCore &&
        context.coreCandidates.includes(
          "packages/ops/src/kcheck-realize.mbt.test.ts"
        )
      ) {
        coreRoots.add(f);
        coreRoots.add("packages/ops/src/kcheck-realize.mbt.test.ts");
      } else flags.fullCore = true;
      return true;
    }
    if (below(f, "packages/core/src/realize")) {
      add("packages");
      return true;
    }
    if (
      below(f, "packages/core/src/witness") ||
      below(f, "packages/core/src/verifier")
    ) {
      add("core-mbt");
      if (!PROOF_SOURCE.test(f)) add("packages");
      if (canScopeCore && CODE_FILE.test(f)) coreRoots.add(f);
      else flags.fullCore = true;
      if (isDogfoodFullTrigger(f)) flags.fullDogfood = true;
      else if (
        f === "packages/core/src/verifier/lean-ts-conformance.mbt.test.ts"
      )
        dogfoodRoots.add("proofseam.tsconformance");
      return true;
    }
    if (under(f, "formal")) {
      add("formal");
      flags.fullFormal = true;
      reason = `formal input ${f}`;
    } else if (under(f, "lean")) add("lean", "packages", "core-mbt");
    else if (under(f, "rust") || f === "deny.toml") {
      add("rust");
      const isCargoConfig = under(f, "rust/.cargo");
      if (under(f, "rust/proofseam-kcheck-core") || isCargoConfig) {
        add("formal", "core-mbt");
        if (isCargoConfig) flags.fullFormal = true;
        else formalTargets.add(KCHECK_REPLAY);
        if (canScopeCore && context.coreCandidates.includes(KCHECK_REPLAY))
          coreRoots.add(KCHECK_REPLAY);
        else flags.fullCore = true;
      }
      if (below(f, "rust/proofseam-kcheck/vectors")) add("core-mbt");
      else if (!under(f, "rust/proofseam-kcheck/tests")) {
        if (
          under(f, "rust/proofseam-kcheck") ||
          under(f, "rust/proofseam-kcheck-core")
        )
          add("core-mbt", "lean");
        else if (under(f, "rust/proofseam-core/src")) add("core-mbt");
      }
      if (under(f, "rust/proofseam-core")) add("packages", "lean");
    } else return false;
    if (under(f, "lean")) {
      flags.fullCore = true;
      if (f.startsWith("lean/proofseam/") && f.endsWith(".lean"))
        changedLean.push(f);
      else flags.fullDogfood = true;
    } else if (under(f, "rust") || f === "deny.toml") {
      if (below(f, "rust/proofseam-kcheck/vectors")) flags.fullCore = true;
      else if (!under(f, "rust/proofseam-kcheck/tests")) {
        if (under(f, "rust/proofseam-kcheck")) {
          flags.fullCore = true;
          const kcheckMods = (context?.leanModules ?? []).filter((m) =>
            m.startsWith("proofseam.kcheck.")
          );
          if (kcheckMods.length > 0)
            for (const m of kcheckMods) dogfoodRoots.add(m);
          else flags.fullDogfood = true;
        } else if (under(f, "rust/proofseam-kcheck-core")) {
          if (
            canScopeCore &&
            context.coreCandidates.includes(
              "packages/ops/src/kcheck-realize.mbt.test.ts"
            )
          )
            coreRoots.add("packages/ops/src/kcheck-realize.mbt.test.ts");
          else flags.fullCore = true;
          const kcheckMods = (context?.leanModules ?? []).filter((m) =>
            m.startsWith("proofseam.kcheck.")
          );
          if (kcheckMods.length > 0)
            for (const m of kcheckMods) dogfoodRoots.add(m);
          else flags.fullDogfood = true;
        } else if (under(f, "rust/proofseam-core/src")) flags.fullCore = true;
      }
      if (under(f, "rust/proofseam-core")) flags.fullDogfood = true;
    }
    return true;
  };

  for (const f of files) {
    if (
      typeof f !== "string" ||
      isUnsafePath(f) ||
      BAD_GLOB.test(f) ||
      FAIL_BASENAME.test(f) ||
      under(f, ".github/workflows") ||
      under(f, ".semguard")
    )
      return fallback(`unsafe or global path ${JSON.stringify(f)}`);
    const twins = context?.twinInputs;
    if (twins && twins.size > 0) {
      if (dependents === undefined && CODE_FILE.test(f))
        return fallback("twin dependencies unavailable");
      const affected = isSpecsManifestFile(f)
        ? (context.specsAffected ?? [])
        : [f];
      const reached =
        dependents === undefined
          ? affected
          : importsOps.reverseClosureOf(affected, dependents);
      for (const file of reached)
        if (twins.has(file)) return fallback(`affected Spock twin via ${file}`);
    }
    if (
      leanAuditInputs.has(f) ||
      (dependents !== undefined &&
        !selected.has("lean") &&
        [...importsOps.reverseClosureOf([f], dependents)].some((dep) =>
          leanAuditInputs.has(dep)
        ))
    )
      add("lean");
    if (FAIL.has(f)) return fallback(`FAIL path ${f}`);
    if (isSpecsManifestFile(f)) {
      if (
        context?.specsAffected === undefined ||
        context.specsAffected.length === 0
      )
        return fallback("specs.json diff unavailable or empty");
      add("formal");
      flags.usedSpecsDiff = true;
      for (const suite of context.specsAffected) formalTargets.add(suite);
      addRuntimeTargets(f);
      continue;
    }
    if (under(f, "packages/core/src/contract")) {
      if (dependents === undefined || !CODE_FILE.test(f))
        return fallback(
          `contract dependencies unavailable or non-code path ${f}`
        );
      add("packages");
      const reached = importsOps.reverseClosureOf([f], dependents);
      for (const dep of reached) {
        if (dep === f || dep === "packages/core/src/contract/index.ts")
          continue;
        if (
          dep === "packages/core/src/index.ts" ||
          dep === "packages/core/src/mem.ts"
        )
          continue;
        if (triggers.has(dep)) {
          if (!triggers.has(f)) reverseOnly = true;
          add("formal");
          formalTargets.add(dep);
        }
        if (under(dep, "packages/core/src/contract")) continue;
        routeSingle(dep, true);
      }
      if (triggers.has(f)) {
        add("formal");
        formalTargets.add(f);
      }
      addRuntimeTargets(f);
      continue;
    }
    if (!routeSingle(f, false)) return fallback(`unrouted path ${f}`);
    addRuntimeTargets(f);
  }

  let coreFiles: ReadonlyArray<string> | undefined;
  if (
    selected.has("core-mbt") &&
    !flags.fullCore &&
    dependents !== undefined &&
    context?.coreCandidates !== undefined
  ) {
    const candidateSet = new Set(context.coreCandidates);
    const reached = importsOps.reverseClosureOf([...coreRoots], dependents);
    coreFiles = [...reached].filter((file) => candidateSet.has(file)).sort();
  }

  let dogfoodModules: ReadonlyArray<string> | undefined;
  if (!flags.fullDogfood) {
    const collected = new Set<string>(dogfoodRoots);
    if (changedLean.length > 0) {
      const closed =
        context?.tree === undefined
          ? undefined
          : leanReverseClosure({ tree: context.tree, changedLean });
      if (closed === undefined) flags.fullDogfood = true;
      else for (const mod of closed) collected.add(mod);
    }
    if (!flags.fullDogfood) dogfoodModules = [...collected].sort();
  }

  const replay = formalTargets.has(KCHECK_REPLAY);
  if (flags.usedDerivedTargets) {
    if (selected.has("formal") && !flags.fullFormal) {
      const original = flags.usedSpecsDiff
        ? formalTargets
        : new Set(replay ? [...files, KCHECK_REPLAY] : files);
      const reached = context?.suites?.filter((suite) =>
        [...original].some(
          (file) =>
            typeof file === "string" &&
            (suite.closure ?? suite.inputs).has(file)
        )
      );
      if (
        (reverseOnly && !flags.usedSpecsDiff) ||
        reached === undefined ||
        reached.length === 0 ||
        reached.some((suite) =>
          [...original].some(
            (input) =>
              typeof input === "string" &&
              suite.closure?.has(input) === true &&
              !suite.inputs.has(input)
          )
        )
      ) {
        flags.fullFormal = true;
        reason = "runtime targets cannot replace a full fallback";
      }
    }
    add("formal");
    if (!flags.usedSpecsDiff && !replay) formalTargets.clear();
    for (const suite of runtimeTargets) formalTargets.add(suite);
  }
  const ids = ALL_SHARDS.filter((id) => selected.has(id));
  const includeFormalTargets =
    (flags.usedSpecsDiff || flags.usedDerivedTargets || replay) &&
    !flags.fullFormal;
  return {
    ids,
    fullFormal: flags.fullFormal,
    reason,
    ...(coreFiles === undefined ? {} : { coreFiles }),
    ...(dogfoodModules === undefined ? {} : { dogfoodModules }),
    ...(includeFormalTargets && formalTargets.size > 0
      ? { formalTargets: [...formalTargets].sort() }
      : {}),
  };
};

export const selectShards = (input: {
  readonly files: ReadonlyArray<unknown>;
  readonly triggers: ReadonlySet<string>;
}): Array<string> => {
  const { files, triggers } = input;
  if (!Array.isArray(files) || files.length === 0) return [...ALL_SHARDS];
  return [...routeFiles(files, triggers).ids];
};

export interface SelectPlan {
  readonly reason?: string;
  readonly ids: ReadonlyArray<string>;
  readonly fullFormal: boolean;
  readonly coreFiles?: ReadonlyArray<string>;
  readonly dogfoodModules?: ReadonlyArray<string>;
  readonly formalTargets?: ReadonlyArray<string>;
}

const fullRun = (cause: unknown): SelectPlan => ({
  ids: [...ALL_SHARDS],
  fullFormal: true,
  reason: String(cause),
});

export const selectPlan = (input: {
  readonly files: ReadonlyArray<unknown>;
  readonly triggers: ReadonlySet<string>;
  readonly context?: ScopeContext;
}): SelectPlan => {
  const { files, triggers, context } = input;
  if (!Array.isArray(files) || files.length === 0)
    return { ids: [...ALL_SHARDS], fullFormal: true, reason: "empty diff" };
  try {
    return routeFiles(files, triggers, context);
  } catch (cause) {
    return fullRun(cause);
  }
};

export interface SelectMatrixEntry {
  readonly id:
    | `formal-${number}`
    | "lean"
    | `core-${number}`
    | `dogfood-${number}`;
  readonly formal: boolean;
  readonly formal_scoped?: boolean;
  readonly formal_slots?: string;
  readonly formal_total?: number;
  readonly formal_targets?: string;
  readonly lean: boolean;
  readonly core_mbt: boolean;
  readonly core_shard?: string;
  readonly core_files?: string;
  readonly dogfood: boolean;
  readonly dogfood_modules?: string;
  readonly dogfood_extras?: boolean;
}

export interface SelectOutput {
  readonly matrix: ReadonlyArray<SelectMatrixEntry>;
  readonly has_shards: boolean;
  readonly packages: boolean;
  readonly rust: boolean;
  readonly payload: string;
  readonly summary: string;
}

export const buildSelectOutput = ({
  ids,
  reason,
  fullFormal,
  coreFiles,
  dogfoodModules,
  formalTargets,
  suites,
  changed,
  coreCandidates,
  leanModules,
}: SelectPlan & {
  readonly suites: ReadonlyArray<FormalSuite>;
  readonly changed: ReadonlyArray<string>;
  readonly coreCandidates?: ReadonlyArray<string>;
  readonly leanModules?: ReadonlyArray<string>;
}): SelectOutput => {
  const selected = new Set(ids);
  if (fullFormal && !selected.has("formal"))
    throw new Error("full formal run must include formal shard");
  const formalMatrix: Array<SelectMatrixEntry> = [];
  const otherMatrix: Array<SelectMatrixEntry> = [];
  const lean = selected.has("lean");
  const core_mbt = selected.has("core-mbt");
  const idle = { formal: false, lean: false, core_mbt: false, dogfood: false };
  if (lean) otherMatrix.push({ ...idle, id: "lean", lean });
  if (core_mbt) {
    if (coreFiles !== undefined) {
      const shards = packCoreShards({
        files: coreFiles,
        targetSeconds: CORE_SHARD_TARGET_SECONDS,
      });
      for (const [position, shard] of shards.entries())
        otherMatrix.push({
          ...idle,
          id: `core-${position + 1}`,
          core_mbt: true,
          core_files: shard.files.join(" "),
        });
    } else if (coreCandidates !== undefined && coreCandidates.length > 0) {
      const shards = packCoreShards({
        files: coreCandidates,
        maxShards: CORE_SHARD_COUNT,
      });
      for (const [position, shard] of shards.entries())
        otherMatrix.push({
          ...idle,
          id: `core-${position + 1}`,
          core_mbt: true,
          core_files: shard.files.join(" "),
        });
    } else {
      for (let index = 1; index <= CORE_SHARD_COUNT; index += 1)
        otherMatrix.push({
          ...idle,
          id: `core-${index}`,
          core_mbt: true,
          core_shard: `${index}/${CORE_SHARD_COUNT}`,
        });
    }
    if (dogfoodModules === undefined) {
      if (leanModules !== undefined && leanModules.length > 0) {
        const shards = packDogfoodShards({
          modules: leanModules,
          maxShards: DOGFOOD_SHARD_COUNT,
          includeExtras: true,
        });
        for (const [position, shard] of shards.entries())
          otherMatrix.push({
            ...idle,
            id: `dogfood-${position + 1}`,
            dogfood: true,
            dogfood_modules: shard.modules.join(","),
            dogfood_extras: shard.extras,
          });
      } else {
        otherMatrix.push({
          ...idle,
          id: "dogfood-1",
          dogfood: true,
          dogfood_extras: true,
        });
      }
    } else if (dogfoodModules.length > 0) {
      const shards = packDogfoodShards({
        modules: dogfoodModules,
        maxShards: DOGFOOD_SHARD_COUNT,
        includeExtras: false,
      });
      for (const [position, shard] of shards.entries())
        otherMatrix.push({
          ...idle,
          id: `dogfood-${position + 1}`,
          dogfood: true,
          dogfood_modules: shard.modules.join(","),
          dogfood_extras: shard.extras,
        });
    }
  }
  let summary = "formal skipped";
  if (selected.has("formal")) {
    const hasTargets = formalTargets !== undefined && formalTargets.length > 0;
    const matchesSuite = (
      suite: FormalSuite,
      file: string,
      useClosure: boolean
    ): boolean =>
      file === suite.path ||
      (useClosure ? (suite.closure ?? suite.inputs) : suite.inputs).has(file);
    const extraChanged = hasTargets
      ? changed.filter(
          (file) =>
            !isSpecsManifestFile(file) &&
            !formalTargets.includes(file) &&
            suites.some((suite) => matchesSuite(suite, file, true))
        )
      : [];
    const targetFiles = hasTargets
      ? [...new Set([...formalTargets, ...extraChanged])].sort()
      : changed;
    const declared = suites.filter((suite) =>
      targetFiles.some((file) => matchesSuite(suite, file, false))
    );
    const reached = suites.filter((suite) =>
      targetFiles.some((file) => matchesSuite(suite, file, true))
    );
    const allTargetsSafe =
      !hasTargets ||
      targetFiles.every(
        (target) =>
          !isSpecsManifestFile(target) &&
          /^[a-zA-Z0-9._/-]+$/u.test(target) &&
          !target.startsWith("-") &&
          !target.startsWith("/") &&
          !target.includes("..")
      );
    const fallbackReason = (): string | undefined => {
      if (fullFormal) return reason ?? "full plan";
      if (!allTargetsSafe) return "unsafe target";
      if (reached.length === 0) return "no reached suites";
      if (formalTargets?.length === 0) return "empty targets";
      if (new Set(suites.map((suite) => suite.path)).size !== suites.length)
        return "ambiguous suite paths";
      const missing = formalTargets?.find(
        (file) => !reached.some((suite) => matchesSuite(suite, file, true))
      );
      if (missing !== undefined) return `unmatched target ${missing}`;
      if (
        suites.some(
          ({ inputs, closure, path }) =>
            closure === undefined ||
            !closure.has(path) ||
            [...inputs].some((input) => !closure.has(input))
        )
      )
        return "incomplete import closure";
      if (reached.length !== declared.length) return "undeclared dependency";
      return undefined;
    };
    const fallback = fallbackReason();
    const scoped = fallback === undefined;
    const affected = reached;
    const numbered = scoped ? affected : suites;
    summary = `formal ${fallback === undefined ? "declared" : `full (${fallback})`}: declared=${declared.length} reached=${reached.length} selected=${numbered.length}/${suites.length}`;
    const headroom =
      MAX_CONCURRENT_JOBS - FIXED_NON_SHARD_JOBS - otherMatrix.length;
    const ceiling = headroom < MAX_FORMAL_SHARDS ? headroom : MAX_FORMAL_SHARDS;
    const maxShards = ceiling > 1 ? ceiling : 1;
    const shards = packSlots({
      suites: numbered,
      numbered,
      targetSeconds: scoped
        ? SCOPED_FORMAL_SHARD_TARGET_SECONDS
        : FORMAL_SHARD_TARGET_SECONDS,
      maxShards,
    });
    const targetArg = scoped && hasTargets ? targetFiles.join(" ") : undefined;
    for (const [position, shard] of shards.entries())
      formalMatrix.push({
        ...idle,
        id: `formal-${position + 1}`,
        formal: true,
        formal_scoped: scoped,
        formal_slots: shard.slots.join(" "),
        formal_total: shard.total,
        ...(targetArg === undefined ? {} : { formal_targets: targetArg }),
      });
  }
  const matrix = [...formalMatrix, ...otherMatrix];
  const has_shards = matrix.length > 0;
  const packages = selected.has("packages");
  const rust = selected.has("rust");
  const payload = `matrix=${JSON.stringify(matrix)}\nhas_shards=${has_shards ? "true" : "false"}\npackages=${packages ? "true" : "false"}\nrust=${rust ? "true" : "false"}\n`;
  return { matrix, has_shards, packages, rust, payload, summary };
};

const PROMISOR_KEY = "remote.origin.promisor";

const loadHeadTree = (fetchBlobs = true): SourceTree => {
  const git = (args: ReadonlyArray<string>, input = ""): Buffer =>
    execFileSync("git", [...args], {
      input,
      maxBuffer: MAX_BUFFER,
      stdio: ["pipe", "pipe", "pipe"],
    });
  const blobs = new Map<string, string>();
  const symlinks = new Set<string>();
  for (const entry of git(["ls-tree", "-r", "-z", "HEAD"])
    .toString("utf8")
    .split("\0")) {
    const match = /^100\d{3} blob ([0-9a-f]+)\t([\s\S]+)$/u.exec(entry);
    if (match !== null) blobs.set(match[2] ?? "", match[1] ?? "");
    const link = /^120000 blob [0-9a-f]+\t([\s\S]+)$/u.exec(entry)?.[1];
    if (link !== undefined) symlinks.add(link);
  }
  const sources = new Map<string, string>();
  if (fetchBlobs) {
    const paths = [...blobs.keys()].filter(
      (path) =>
        path === "tsconfig.json" ||
        path === "specs.json" ||
        (path.startsWith("formal/specs/") && path.endsWith(".json")) ||
        path.endsWith("/Cargo.toml") ||
        path === TCB_MANIFEST_PATH ||
        path === CONTRACT_LOCK_PATH ||
        path === BUG_REPLAY_MANIFEST_PATH ||
        CODE_FILE.test(path) ||
        (path.startsWith("lean/") && path.endsWith(".lean")) ||
        (path.startsWith("rust/") && path.endsWith(".rs"))
    );
    const request = paths.map((path) => `${blobs.get(path) ?? ""}\n`).join("");
    const partial = git(["config", "--default", "", "--get", PROMISOR_KEY]);
    if (partial.toString("utf8").trim() === "true")
      git(
        [
          "-c",
          "fetch.negotiationAlgorithm=noop",
          "fetch",
          "origin",
          "--no-tags",
          "--no-write-fetch-head",
          "--recurse-submodules=no",
          "--filter=blob:none",
          "--stdin",
        ],
        request
      );
    const batch = git(["cat-file", "--batch"], request);
    let at = 0;
    for (const path of paths) {
      const end = batch.indexOf(0x0a, at);
      const header = batch.toString("utf8", at, end);
      const size = /^[0-9a-f]+ blob (\d+)$/u.exec(header)?.[1];
      if (end < 0 || size === undefined)
        throw new Error(`unreadable blob: ${path}`);
      at = end + 1 + Number(size);
      sources.set(path, batch.toString("utf8", end + 1, at));
      at += 1;
    }
  }
  return {
    files: new Set(blobs.keys()),
    symlinks,
    read: (path) => {
      const source = sources.get(path);
      if (source === undefined) throw new Error(`unreadable source: ${path}`);
      return source;
    },
  };
};

export const runCli = (
  env: Readonly<Record<string, string | undefined>> = process.env
): void => {
  const event = env["EVENT_NAME"] ?? "";
  const base = env["BASE"] ?? "";
  const mainPush = event === "push" && env["GITHUB_REF"] === "refs/heads/main";
  const canDiff =
    (event === "pull_request" || event === "push") &&
    !mainPush &&
    /^[0-9a-f]{40,64}$/iu.test(base) &&
    !/^0+$/u.test(base);
  const git = (args: ReadonlyArray<string>, trim = true): string => {
    const out = execFileSync("git", [...args], {
      encoding: "utf8",
      maxBuffer: MAX_BUFFER,
      stdio: ["ignore", "pipe", "pipe"],
    });
    return trim ? out.trim() : out;
  };
  let suites = loadFormalSuites();
  let changed: ReadonlyArray<string> = [];
  let coreCandidates: ReadonlyArray<string> | undefined;
  let leanModules: ReadonlyArray<string> | undefined;
  const defaultReason = (): string => {
    if (canDiff) return "sidecar or missing merge base";
    if (mainPush) return "main push";
    if (event === "pull_request" || event === "push") return "invalid base";
    return event;
  };
  let plan: SelectPlan = {
    ids: [...ALL_SHARDS],
    fullFormal: true,
    reason: defaultReason(),
  };
  try {
    const tree = loadHeadTree(canDiff);
    coreCandidates = coreMbtFiles(tree);
    leanModules = allLeanModules(tree);
    if (canDiff) {
      if (event === "push") git(["merge-base", "--is-ancestor", base, "HEAD"]);
      const mb =
        event === "push"
          ? base.toLowerCase()
          : git(["merge-base", base, "HEAD"]);
      const sidecars = [...tree.files].some((f) =>
        f.toLowerCase().endsWith(".spec.json")
      );
      if (mb.length > 0 && !sidecars) {
        const diff = git(
          ["diff", "--name-status", "--no-renames", "-z", mb, "HEAD"],
          false
        )
          .split("\0")
          .filter((f) => f.length > 0);
        if (diff.some((field, index) => index % 2 === 0 && field === "D"))
          throw new Error("deletion or rename");
        changed = diff.filter((_, index) => index % 2 === 1);
        const closed = closeFormalSuites({ suites, tree });
        let dependents: ReadonlyMap<string, ReadonlySet<string>> | undefined;
        try {
          const allPkgSources = [...tree.files]
            .filter(
              (file) =>
                CODE_FILE.test(file) &&
                PKG_CODE.test(file) &&
                !file.startsWith("packages/ops/src/fixtures/")
            )
            .map((file) => [file, tree.read(file)] as const);
          if (allPkgSources.length > 0)
            dependents = buildReverseImports({
              tree,
              modules: readProductionModules(allPkgSources),
            });
        } catch (cause) {
          process.stderr.write(`reverse closure fallback: ${String(cause)}\n`);
        }
        let specsAffected: ReadonlyArray<string> | undefined;
        if (changed.some(isSpecsManifestFile)) {
          try {
            const baseRaw = JSON.stringify(
              resolveSpecsManifest({
                entry: "specs.json",
                readFile: (rel) => git(["show", `${mb}:${rel}`], false),
              })
            );
            const headRaw = JSON.stringify(
              resolveSpecsManifest({
                entry: "specs.json",
                readFile: (rel) => tree.read(rel),
              })
            );
            specsAffected = diffSpecsJson({ baseRaw, headRaw })?.affectedSuites;
          } catch (cause) {
            process.stderr.write(`specs diff fallback: ${String(cause)}\n`);
          }
        }
        const runtimeDependents = deriveRuntimeDependents({
          tree,
          suites: closed,
        });
        plan = selectPlan({
          files: changed,
          triggers: closeTriggers({
            triggers: loadSpecsTriggers(),
            suites: closed,
          }),
          context: {
            twinInputs: twinInputsOf(readSpecs("specs.json")),
            tree,
            suites: closed,
            runtimeDependents,
            coreCandidates,
            leanModules,
            ...(dependents === undefined ? {} : { dependents }),
            ...(specsAffected === undefined ? {} : { specsAffected }),
          },
        });
        suites = closed;
      }
    }
  } catch (cause) {
    process.stderr.write(`selecting every shard: ${String(cause)}\n`);
    plan = fullRun(cause);
  }
  const { payload, summary } = buildSelectOutput({
    ...plan,
    suites,
    changed,
    ...(coreCandidates === undefined ? {} : { coreCandidates }),
    ...(leanModules === undefined ? {} : { leanModules }),
  });
  process.stderr.write(`${JSON.stringify(summary)}\n`);
  const out = env["GITHUB_OUTPUT"];
  if (out !== undefined && out !== "") appendFileSync(out, payload, "utf8");
  else process.stdout.write(payload);
};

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
