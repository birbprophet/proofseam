import type { FormalSuite } from "./specs.ts";
import {
  CORE_RUN_SECONDS,
  CORE_SHARD_COUNT,
  DEFAULT_DOGFOOD_SECONDS,
  DEFAULT_RUN_SECONDS,
  DOGFOOD_EXTRAS_SECONDS,
  DOGFOOD_MINT_MODULES,
  DOGFOOD_MINT_STAGE_SECONDS,
  DOGFOOD_SHARD_COUNT,
  DOGFOOD_WEIGHTS,
  FORMAL_SHARD_TARGET_SECONDS,
  MAX_FORMAL_SHARDS,
  RUN_SECONDS,
  SPLIT_SUFFIX,
  SUITE_START_SECONDS,
} from "./weights.ts";

export const splitOriginal = (path: string): string =>
  path.replace(SPLIT_SUFFIX, "");

export const formalSuiteSeconds = ({
  path,
  breaks,
}: Pick<FormalSuite, "path" | "breaks">): number =>
  SUITE_START_SECONDS +
  (breaks + 1) *
    (RUN_SECONDS.get(path) ??
      RUN_SECONDS.get(splitOriginal(path)) ??
      DEFAULT_RUN_SECONDS);

export interface FormalShard {
  readonly slots: ReadonlyArray<number>;
  readonly total: number;
  readonly seconds: number;
}

const packSlotsCache = new WeakMap<
  ReadonlyArray<FormalSuite>,
  Map<string, ReadonlyArray<FormalShard>>
>();

export const packSlots = ({
  suites,
  numbered,
  targetSeconds = FORMAL_SHARD_TARGET_SECONDS,
  maxShards,
}: {
  readonly suites: ReadonlyArray<FormalSuite>;
  readonly numbered: ReadonlyArray<FormalSuite>;
  readonly targetSeconds?: number | undefined;
  readonly maxShards?: number | undefined;
}): ReadonlyArray<FormalShard> => {
  const cacheKey = `${targetSeconds}:${maxShards ?? ""}`;
  if (suites === numbered) {
    const cached = packSlotsCache.get(numbered)?.get(cacheKey);
    if (cached !== undefined) return cached;
  }
  const bySlot = (a: FormalSuite, b: FormalSuite): number => {
    if (a.breaks !== b.breaks) return b.breaks - a.breaks;
    return a.path < b.path ? -1 : 1;
  };
  const chosen = new Set(suites.map(({ path }) => path));
  const costs = [...numbered]
    .sort(bySlot)
    .flatMap((suite, index) =>
      chosen.has(suite.path)
        ? [{ slot: index + 1, seconds: formalSuiteSeconds(suite) }]
        : []
    );
  if (costs.length !== suites.length)
    throw new Error("every packed suite needs exactly one slot");
  if (costs.length === 0) return [{ slots: [1], total: 1, seconds: 0 }];
  const work = costs.reduce((sum, { seconds }) => sum + seconds, 0);
  const desired = Math.max(1, Math.ceil(work / targetSeconds));
  const bounded = maxShards !== undefined && maxShards > 1 ? maxShards : 1;
  const limit = maxShards === undefined ? desired : bounded;
  const capped = desired < limit ? desired : limit;
  const count = costs.length < capped ? costs.length : capped;
  const nextStart = (workers: ReadonlyArray<number>): number => {
    let earliest = workers[0] ?? 0;
    for (let i = 1; i < workers.length; i += 1) {
      const time = workers[i] ?? earliest;
      if (time < earliest) earliest = time;
    }
    return earliest;
  };
  const bins = Array.from({ length: count }, () => ({
    slots: new Array<number>(),
    workers: new Array<number>(0, 0, 0),
    seconds: 0,
  }));
  for (const { slot, seconds } of costs.sort((a, b) => b.seconds - a.seconds)) {
    const lightest = bins.reduce((best, bin) =>
      nextStart(bin.workers) < nextStart(best.workers) ||
      (nextStart(bin.workers) === nextStart(best.workers) &&
        bin.seconds < best.seconds)
        ? bin
        : best
    );
    const start = nextStart(lightest.workers);
    lightest.workers[lightest.workers.indexOf(start)] = start + seconds;
    lightest.slots.push(slot);
    lightest.seconds += seconds;
  }
  const result = bins.map(({ slots, seconds }) => ({
    slots,
    seconds,
    total: numbered.length,
  }));
  if (suites === numbered) {
    let byKey = packSlotsCache.get(numbered);
    if (byKey === undefined) {
      byKey = new Map();
      packSlotsCache.set(numbered, byKey);
    }
    byKey.set(cacheKey, result);
  }
  return result;
};

export const packFormalShards = (
  suites: ReadonlyArray<FormalSuite>
): ReadonlyArray<FormalShard> =>
  packSlots({ suites, numbered: suites, maxShards: MAX_FORMAL_SHARDS });

export interface CoreShard {
  readonly files: ReadonlyArray<string>;
  readonly seconds: number;
}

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

export interface DogfoodShard {
  readonly modules: ReadonlyArray<string>;
  readonly extras: boolean;
  readonly seconds: number;
}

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
