import {
  CLI_VERIFIER_SUITES,
  CODE_FILE,
  CORE_SHARD_COUNT,
  DEFAULT_DOGFOOD_SECONDS,
  DEFAULT_RUN_SECONDS,
  DOGFOOD_EXTRAS_SECONDS,
  DOGFOOD_MINT_MODULES,
  DOGFOOD_MINT_STAGE_SECONDS,
  DOGFOOD_SHARD_COUNT,
  DOGFOOD_WEIGHTS,
  FORMAL_SHARD_TARGET_SECONDS,
  OPS_VERIFIER_SUITES,
  PKG_CODE,
  SUITE_START_SECONDS,
} from "./constants.ts";
import { CORE_RUN_SECONDS, RUN_SECONDS } from "./core-run-seconds.ts";
import type {
  CoreShard,
  DogfoodShard,
  FormalShard,
  FormalSuite,
  ModuleImports,
  PackBin,
  SourceTree,
} from "./types.ts";

export interface PackSlotsHooks {
  readonly formalSuiteSeconds: (
    suite: Pick<FormalSuite, "path" | "breaks">
  ) => number;
  readonly cd: (work: number, targetSeconds: number) => number;
  readonly cl: (
    work: number,
    desired: number,
    maxShards: number | undefined,
    bounded: number
  ) => number;
  readonly mb: () => PackBin;
  readonly pl: (bins: ReadonlyArray<PackBin>, count: number) => PackBin;
}

export const nextStart = (workers: ReadonlyArray<number>): number =>
  workers.reduce((earliest, time) => (time < earliest ? time : earliest));

export const formalSuiteSecondsImpl = (
  { path, breaks }: Pick<FormalSuite, "path" | "breaks">,
  splitOriginal: (p: string) => string
): number =>
  SUITE_START_SECONDS +
  (breaks + 1) *
    (RUN_SECONDS.get(path) ??
      RUN_SECONDS.get(splitOriginal(path)) ??
      DEFAULT_RUN_SECONDS);

export const packSlotsImpl = (
  {
    suites,
    numbered,
    targetSeconds = FORMAL_SHARD_TARGET_SECONDS,
    maxShards,
  }: {
    readonly suites: ReadonlyArray<FormalSuite>;
    readonly numbered: ReadonlyArray<FormalSuite>;
    readonly targetSeconds?: number | undefined;
    readonly maxShards?: number | undefined;
  },
  hooks: PackSlotsHooks
): ReadonlyArray<FormalShard> => {
  const bySlot = (a: FormalSuite, b: FormalSuite): number => {
    if (a.breaks !== b.breaks) return b.breaks - a.breaks;
    return a.path < b.path ? -1 : 1;
  };
  const chosen = new Set(suites.map(({ path }) => path));
  const costs = [...numbered]
    .sort(bySlot)
    .flatMap((suite, index) =>
      chosen.has(suite.path)
        ? [{ slot: index + 1, seconds: hooks.formalSuiteSeconds(suite) }]
        : []
    );
  if (costs.length !== suites.length)
    throw new Error("every packed suite needs exactly one slot");
  if (costs.length === 0) return [{ slots: [1], total: 1, seconds: 0 }];
  const work = costs.reduce((sum, { seconds }) => sum + seconds, 0);
  const desired = Math.max(1, hooks.cd(work, targetSeconds));
  const bounded = maxShards !== undefined && maxShards > 1 ? maxShards : 1;
  const limit = hooks.cl(work, desired, maxShards, bounded);
  const capped = desired < limit ? desired : limit;
  const count = costs.length < capped ? costs.length : capped;
  const bins = Array.from({ length: count }, () => hooks.mb());
  for (const { slot, seconds } of costs.sort((a, b) => b.seconds - a.seconds)) {
    const lightest = hooks.pl(bins, count);
    const start = nextStart(lightest.workers);
    lightest.workers[lightest.workers.indexOf(start)] = start + seconds;
    lightest.slots.push(slot);
    lightest.seconds += seconds;
  }
  return bins.map(({ slots, seconds }) => ({
    slots,
    seconds,
    total: numbered.length,
  }));
};

export const coreMbtFiles = (tree: SourceTree): ReadonlyArray<string> =>
  [...tree.files]
    .filter((file) => {
      if (!file.endsWith(".test.ts")) return false;
      if (CLI_VERIFIER_SUITES.has(file) || OPS_VERIFIER_SUITES.has(file))
        return true;
      if (/-\d+\.mbt\.test\.ts$/u.test(file)) return false;
      if (file.startsWith("packages/core/src/witness/")) return true;
      return (
        file.startsWith("packages/core/src/verifier/") &&
        !/\/kcheck-[^/]*-mutants\.mbt\.test\.ts$/u.test(file)
      );
    })
    .sort();

export const reverseClosureOf = (
  roots: ReadonlyArray<string>,
  dependents: ReadonlyMap<string, ReadonlySet<string>>
): Set<string> => {
  const seen = new Set(roots);
  for (const file of seen) {
    const next = dependents.get(file);
    if (next === undefined) continue;
    for (const dep of next) seen.add(dep);
  }
  return seen;
};

export const buildReverseImportsImpl = (
  {
    tree,
    modules,
  }: {
    readonly tree: SourceTree;
    readonly modules: ReadonlyMap<string, ModuleImports>;
  },
  deps: {
    readonly readAliases: (
      tree: SourceTree
    ) => ReadonlyArray<readonly [string, string]>;
    readonly requireParsedImports: (
      importer: string,
      modules: ReadonlyMap<string, ModuleImports>
    ) => ModuleImports;
    readonly candidateTargets: (input: {
      readonly importer: string;
      readonly specifier: string;
      readonly aliases: ReadonlyArray<readonly [string, string]>;
      readonly tree: SourceTree;
    }) => ReadonlyArray<string>;
  }
): ReadonlyMap<string, ReadonlySet<string>> => {
  const aliases = deps.readAliases(tree);
  const reverse = new Map<string, Set<string>>();
  for (const importer of tree.files) {
    if (
      !CODE_FILE.test(importer) ||
      !PKG_CODE.test(importer) ||
      importer.startsWith("packages/ops/src/fixtures/")
    )
      continue;
    const parsed = deps.requireParsedImports(importer, modules);
    for (const specifier of parsed.specifiers) {
      const targets = deps.candidateTargets({
        importer,
        specifier,
        aliases,
        tree,
      });
      for (const target of targets) {
        if (!tree.files.has(target)) continue;
        const set = reverse.get(target) ?? new Set<string>();
        set.add(importer);
        reverse.set(target, set);
      }
    }
  }
  return reverse;
};

const coreSuiteSeconds = (file: string): number =>
  CORE_RUN_SECONDS.get(file) ?? RUN_SECONDS.get(file) ?? DEFAULT_RUN_SECONDS;

export const packCoreShards = ({
  files,
  maxShards = CORE_SHARD_COUNT,
  targetSeconds,
}: {
  readonly files: ReadonlyArray<string>;
  readonly maxShards?: number;
  readonly targetSeconds?: number;
}): ReadonlyArray<CoreShard> => {
  if (files.length === 0) return [];
  const costs = [...new Set(files)]
    .map((file) => ({ file, seconds: coreSuiteSeconds(file) }))
    .sort((a, b) => {
      if (b.seconds !== a.seconds) return b.seconds - a.seconds;
      return a.file < b.file ? -1 : 1;
    });
  const total = costs.reduce((sum, { seconds }) => sum + seconds, 0);
  const desired =
    targetSeconds === undefined
      ? maxShards
      : Math.max(1, Math.ceil(total / targetSeconds));
  const count = Math.min(costs.length, maxShards, desired);
  const bins = Array.from({ length: count }, () => ({
    files: new Array<string>(),
    seconds: 0,
  }));
  for (const { file, seconds } of costs) {
    const lightest = bins.reduce((best, bin) =>
      bin.seconds < best.seconds ? bin : best
    );
    lightest.files.push(file);
    lightest.seconds += seconds;
  }
  return bins
    .filter((bin) => bin.files.length > 0)
    .map((bin) => ({ files: bin.files.sort(), seconds: bin.seconds }));
};

export const leanPathToModule = (file: string): string | undefined =>
  file.startsWith("lean/proofseam/") && file.endsWith(".lean")
    ? file.slice("lean/".length, -".lean".length).replaceAll("/", ".")
    : undefined;

export const allLeanModules = (tree: SourceTree): ReadonlyArray<string> =>
  [...tree.files]
    .flatMap((file) => {
      const mod = leanPathToModule(file);
      return mod === undefined ? [] : [mod];
    })
    .sort();

export const leanReverseClosureImpl = (
  {
    tree,
    changedLean,
  }: {
    readonly tree: SourceTree;
    readonly changedLean: ReadonlyArray<string>;
  },
  leanImports: (tree: SourceTree, file: string) => ReadonlyArray<string>
): ReadonlyArray<string> | undefined => {
  const allFiles = [...tree.files].filter(
    (file) => file.startsWith("lean/proofseam/") && file.endsWith(".lean")
  );
  if (allFiles.length === 0) return undefined;
  const reverse = new Map<string, Set<string>>();
  for (const file of allFiles) {
    const mod = leanPathToModule(file);
    if (mod === undefined) continue;
    for (const dep of leanImports(tree, file)) {
      const set = reverse.get(dep) ?? new Set<string>();
      set.add(mod);
      reverse.set(dep, set);
    }
  }
  const roots: Array<string> = [];
  for (const file of changedLean) {
    const mod = leanPathToModule(file);
    if (mod === undefined || !tree.files.has(file)) return undefined;
    roots.push(mod);
  }
  return [...reverseClosureOf(roots, reverse)].sort();
};

const dogfoodModuleSeconds = (mod: string): number =>
  DOGFOOD_WEIGHTS.get(mod) ?? DEFAULT_DOGFOOD_SECONDS;

export const packDogfoodShards = ({
  modules,
  maxShards = DOGFOOD_SHARD_COUNT,
  includeExtras = true,
}: {
  readonly modules: ReadonlyArray<string>;
  readonly maxShards?: number;
  readonly includeExtras?: boolean;
}): ReadonlyArray<DogfoodShard> => {
  const unique = [...new Set(modules)].sort();
  if (unique.length === 0)
    return includeExtras
      ? [{ modules: [], extras: true, seconds: DOGFOOD_EXTRAS_SECONDS }]
      : [];
  const costs = unique
    .map((mod) => ({ mod, seconds: dogfoodModuleSeconds(mod) }))
    .sort((a, b) => {
      if (b.seconds !== a.seconds) return b.seconds - a.seconds;
      return a.mod < b.mod ? -1 : 1;
    });
  const count = Math.min(costs.length, maxShards <= 1 ? 1 : maxShards);
  const bins = Array.from({ length: count }, () => ({
    modules: new Array<string>(),
    seconds: 0,
  }));
  for (const { mod, seconds } of costs) {
    const lightest = bins.reduce((best, bin) =>
      bin.seconds < best.seconds ? bin : best
    );
    lightest.modules.push(mod);
    lightest.seconds += seconds;
  }
  const extrasScore = (bin: {
    readonly modules: ReadonlyArray<string>;
    readonly seconds: number;
  }): number =>
    bin.seconds +
    (bin.modules.some((mod) => DOGFOOD_MINT_MODULES.has(mod))
      ? DOGFOOD_MINT_STAGE_SECONDS
      : 0);
  let extrasIndex = 0;
  for (let i = 1; i < bins.length; i += 1) {
    const cur = bins[i];
    const best = bins[extrasIndex];
    if (
      cur !== undefined &&
      best !== undefined &&
      extrasScore(cur) < extrasScore(best)
    )
      extrasIndex = i;
  }
  return bins.map((bin, index) => ({
    modules: bin.modules.sort(),
    extras: includeExtras && index === extrasIndex,
    seconds:
      bin.seconds +
      (includeExtras && index === extrasIndex ? DOGFOOD_EXTRAS_SECONDS : 0),
  }));
};
