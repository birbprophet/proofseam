import {
  ALL_SHARDS,
  CLI_TOOLING,
  CODE_FILE,
  DOGFOOD_MINT_ARTIFACTS,
  FAIL,
  KCHECK_REPLAY,
  leanAuditInputs,
  PROOF_SOURCE,
} from "./constants.ts";
import { reverseClosureOf } from "./packing.ts";
import { runtimeSuitesForFile } from "./runtime-deps.ts";
import type {
  FormalSuite,
  RuntimeDependents,
  ScopeContext,
  SelectPlan,
  SourceTree,
} from "./types.ts";

export const under = (f: string, prefix: string): boolean =>
  f === prefix || f.startsWith(`${prefix}/`);

export const below = (f: string, prefix: string): boolean =>
  f.startsWith(`${prefix}/`);

const isDogfoodFullTrigger = (f: string): boolean =>
  under(f, "packages/cli") ||
  f === "lean/proofseam.lean" ||
  under(f, "packages/ops/src/fixtures") ||
  under(f, "rust/proofseam-core") ||
  (f.startsWith("packages/ops/src/dogfood-") && !PROOF_SOURCE.test(f)) ||
  ((below(f, "packages/core/src/verifier") ||
    below(f, "packages/core/src/witness")) &&
    !PROOF_SOURCE.test(f));

export interface RouteFlags {
  fullFormal: boolean;
  fullCore: boolean;
  fullDogfood: boolean;
  usedSpecsDiff: boolean;
  usedDerivedTargets: boolean;
}

export interface RouteHooks {
  readonly deriveRuntimeDependents: (input: {
    readonly tree: SourceTree;
    readonly suites: ReadonlyArray<FormalSuite>;
  }) => RuntimeDependents;
  readonly leanReverseClosure: (input: {
    readonly tree: SourceTree;
    readonly changedLean: ReadonlyArray<string>;
  }) => ReadonlyArray<string> | undefined;
  readonly ug: (f: unknown) => boolean;
  readonly tw: (twins: ReadonlySet<string>, file: string) => boolean;
  readonly op: (f: string) => boolean;
  readonly qs: (flags: RouteFlags) => void;
  readonly dc: (f: string) => boolean;
  readonly cv: (
    f: string,
    add: (...ids: ReadonlyArray<string>) => void
  ) => void;
  readonly tm: (f: string) => boolean;
  readonly dr: (f: string, coreRoots: Set<string>) => void;
  readonly kl: (
    fromClosure: boolean,
    add: (...ids: ReadonlyArray<string>) => void
  ) => void;
  readonly wp: (
    f: string,
    add: (...ids: ReadonlyArray<string>) => void
  ) => void;
  readonly ln: (
    f: string,
    add: (...ids: ReadonlyArray<string>) => void
  ) => boolean;
  readonly rc: (f: string) => boolean;
  readonly rs: (
    f: string,
    add: (...ids: ReadonlyArray<string>) => void
  ) => void;
  readonly ct: (
    f: string,
    triggers: ReadonlySet<string>,
    setReverseOnly: (v: boolean) => void
  ) => void;
  readonly sd: (selected: ReadonlySet<string>, flags: RouteFlags) => boolean;
  readonly uc: (suite: FormalSuite, input: string) => boolean;
  readonly ft: (flags: RouteFlags, replay: boolean) => boolean;
}

export const fullRun = (cause: unknown): SelectPlan => ({
  ids: [...ALL_SHARDS],
  fullFormal: true,
  reason: String(cause),
});

export const routeFilesImpl = (
  files: ReadonlyArray<unknown>,
  triggers: ReadonlySet<string>,
  context: ScopeContext | undefined,
  hooks: RouteHooks
): SelectPlan => {
  const selected = new Set<string>();
  let reason = "";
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

  const flags: RouteFlags = {
    fullFormal: false,
    fullCore: false,
    fullDogfood: false,
    usedSpecsDiff: false,
    usedDerivedTargets: false,
  };
  const runtime =
    context?.runtimeDependents ??
    (context !== undefined &&
    context.tree !== undefined &&
    context.suites !== undefined
      ? hooks.deriveRuntimeDependents({
          tree: context.tree,
          suites: context.suites,
        })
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
      (below(f, "packages/ops/src/kcheck-bench") && CODE_FILE.test(f)) ||
      (below(f, "packages/ops/src/bug-replay") && CODE_FILE.test(f)) ||
      hooks.op(f)
    ) {
      add("packages");
      return true;
    }
    if (under(f, "examples/quickstart")) {
      add("packages", "core-mbt");
      hooks.qs(flags);
      return true;
    }
    if (
      hooks.dc(f) ||
      under(f, "apps/web") ||
      under(f, "examples") ||
      (!f.includes("/") && f.endsWith(".md"))
    )
      return true;
    if (f === "rust/proofseam-core/examples/arith_eval.rs") add("lean");
    hooks.cv(f, add);
    if (f === "rust/proofseam-kcheck/vectors/whnf-boundary.ndjson") add("lean");
    for (const [artifact, mod] of DOGFOOD_MINT_ARTIFACTS)
      if (f === artifact) dogfoodRoots.add(mod);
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
      hooks.tm(f) ||
      (below(f, "packages/ops/src/tcb-manifest-guard") && CODE_FILE.test(f)) ||
      f === "packages/ops/src/eager-import-guard.ts" ||
      (below(f, "packages/ops/src/eager-import-guard") && CODE_FILE.test(f)) ||
      f === "packages/ops/src/contract-mirror-guard.ts" ||
      (below(f, "packages/ops/src/contract-mirror-guard") &&
        CODE_FILE.test(f)) ||
      f === "packages/ops/src/kcheck-alloc-guard.ts" ||
      (below(f, "packages/ops/src/kcheck-alloc-guard") && CODE_FILE.test(f))
    ) {
      add("packages");
      if (canScopeCore && CODE_FILE.test(f)) {
        const candidateSet = new Set(context.coreCandidates);
        const reached = reverseClosureOf([f], dependents);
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
        hooks.dr(f, coreRoots);
      } else flags.fullCore = true;
      return true;
    }
    if (
      f === "packages/ops/src/kcheck-self-check.ts" ||
      (below(f, "packages/ops/src/kcheck-optimize-gate") && CODE_FILE.test(f))
    ) {
      hooks.kl(fromClosure, add);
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
      hooks.wp(f, add);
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
    } else if (!hooks.ln(f, add)) {
      if (under(f, "rust") || f === "deny.toml") {
        add("rust");
        const isCargoConfig = hooks.rc(f);
        if (under(f, "rust/proofseam-kcheck-core") || isCargoConfig) {
          add("formal", "core-mbt");
          if (isCargoConfig) flags.fullFormal = true;
          else formalTargets.add(KCHECK_REPLAY);
          if (canScopeCore && context.coreCandidates.includes(KCHECK_REPLAY))
            coreRoots.add(KCHECK_REPLAY);
          else flags.fullCore = true;
        }
        hooks.rs(f, add);
      } else return false;
    }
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
      hooks.ug(f) ||
      under(f, ".github/workflows") ||
      under(f, ".semguard")
    )
      return fallback(`unsafe or global path ${JSON.stringify(f)}`);
    const twins = context?.twinInputs;
    if (twins && twins.size > 0) {
      if (dependents === undefined && CODE_FILE.test(f))
        return fallback("twin dependencies unavailable");
      const affected = f === "specs.json" ? (context.specsAffected ?? []) : [f];
      const reached =
        dependents === undefined
          ? affected
          : reverseClosureOf(affected, dependents);
      for (const file of reached)
        if (hooks.tw(twins, file))
          return fallback(`affected Spock twin via ${file}`);
    }
    if (
      leanAuditInputs.has(f) ||
      (dependents !== undefined &&
        !selected.has("lean") &&
        [...reverseClosureOf([f], dependents)].some((dep) =>
          leanAuditInputs.has(dep)
        ))
    )
      add("lean");
    if (FAIL.has(f)) return fallback(`FAIL path ${f}`);
    if (f === "specs.json") {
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
      const reached = reverseClosureOf([f], dependents);
      for (const dep of reached) {
        if (dep === f || dep === "packages/core/src/contract/index.ts")
          continue;
        if (
          dep === "packages/core/src/index.ts" ||
          dep === "packages/core/src/mem.ts"
        )
          continue;
        if (triggers.has(dep)) {
          hooks.ct(f, triggers, (v) => {
            reverseOnly = v;
          });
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
    const reached = reverseClosureOf([...coreRoots], dependents);
    coreFiles = [...reached].filter((file) => candidateSet.has(file)).sort();
  }

  let dogfoodModules: ReadonlyArray<string> | undefined;
  if (!flags.fullDogfood) {
    const collected = new Set<string>(dogfoodRoots);
    if (changedLean.length > 0) {
      const closed =
        context?.tree === undefined
          ? undefined
          : hooks.leanReverseClosure({ tree: context.tree, changedLean });
      if (closed === undefined) flags.fullDogfood = true;
      else for (const mod of closed) collected.add(mod);
    }
    if (!flags.fullDogfood) dogfoodModules = [...collected].sort();
  }

  const replay = formalTargets.has(KCHECK_REPLAY);
  if (flags.usedDerivedTargets) {
    if (hooks.sd(selected, flags)) {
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
              hooks.uc(suite, input)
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
  const includeFormalTargets = hooks.ft(flags, replay);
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
