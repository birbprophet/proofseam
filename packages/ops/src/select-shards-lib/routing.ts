import { importsOps, type SourceTree } from "./imports.ts";
import {
  deriveRuntimeDependents,
  leanReverseClosure,
  type RuntimeDependents,
  runtimeSuitesForFile,
} from "./runtime-and-packing.ts";
import { type FormalSuite, isUnsafePath } from "./specs.ts";
import {
  ALL_SHARDS,
  BAD_GLOB,
  CLI_TOOLING,
  CODE_FILE,
  DOGFOOD_MINT_ARTIFACTS,
  KCHECK_REPLAY,
  PROOF_SOURCE,
} from "./weights.ts";

const FAIL = new Set<string>([
  "packages/core/src/specs-anchors-runner.fake.ts",
  "bun.lock",
  "toolchain.manifest.json",
  ".node-version",
  ".github/workflows/ready.yml",
  "packages/ops/src/select-shards.ts",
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

const under = (f: string, prefix: string): boolean =>
  f === prefix || f.startsWith(`${prefix}/`);
const below = (f: string, prefix: string): boolean =>
  f.startsWith(`${prefix}/`);
export const isSpecsManifestFile = (f: string): boolean =>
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
  "packages/core/src/verifier/verdict-axioms/schema.ts",
  "packages/core/src/verifier/verdict-axioms/ledger.ts",
  "packages/core/src/verifier/verdict-axioms/extract.ts",
  "packages/core/src/verifier/verdict-axioms/diff.ts",
  "packages/core/src/verifier/statement-inspect.ts",
  "packages/core/src/verifier/statement-inspect/driver.ts",
  "packages/core/src/verifier/statement-inspect/output.ts",
  "packages/core/src/verifier/statement-inspect/scan.ts",
  "lean/lean-toolchain",
  "packages/core/src/realize/arith-parity.mbt.test.ts",
  "packages/core/src/realize/aeneas-differential.mbt.test.ts",
  "packages/core/src/realize/lean-root-audit.ts",
  "packages/core/src/realize/lean-root-audit/axioms.ts",
  "packages/core/src/realize/lean-root-audit/proc.ts",
  "packages/core/src/realize/lean-root-audit/scan.ts",
  "packages/core/src/realize/lean-root-audit/types.ts",
  "packages/core/src/realize/lean-rust-diff.ts",
  "packages/core/src/realize/lean-rust-diff/evaluate.ts",
  "packages/core/src/realize/lean-rust-diff/protocol.ts",
  "packages/core/src/realize/lean-rust-diff/types.ts",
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

export const fullRun = (cause: unknown): SelectPlan => ({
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
