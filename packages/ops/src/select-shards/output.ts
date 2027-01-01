import {
  CORE_SHARD_COUNT,
  CORE_SHARD_TARGET_SECONDS,
  DOGFOOD_SHARD_COUNT,
  FORMAL_SHARD_TARGET_SECONDS,
  MAX_CONCURRENT_JOBS,
  MAX_FORMAL_SHARDS,
  SCOPED_FORMAL_SHARD_TARGET_SECONDS,
} from "./constants.ts";
import { packCoreShards, packDogfoodShards } from "./packing.ts";
import type {
  FormalShard,
  FormalSuite,
  SelectMatrixEntry,
  SelectOutput,
  SelectPlan,
} from "./types.ts";

export interface OutputHooks {
  readonly fixedNonShardJobs: number;
  readonly packSlots: (input: {
    readonly suites: ReadonlyArray<FormalSuite>;
    readonly numbered: ReadonlyArray<FormalSuite>;
    readonly targetSeconds?: number | undefined;
    readonly maxShards?: number | undefined;
  }) => ReadonlyArray<FormalShard>;
  readonly fr: (input: {
    readonly allTargetsSafe: boolean;
    readonly reached: ReadonlyArray<FormalSuite>;
    readonly declared: ReadonlyArray<FormalSuite>;
    readonly formalTargets: ReadonlyArray<string> | undefined;
    readonly suites: ReadonlyArray<FormalSuite>;
    readonly missing: string | undefined;
  }) => string | undefined;
  readonly pn: (
    scoped: boolean,
    affected: ReadonlyArray<FormalSuite>,
    suites: ReadonlyArray<FormalSuite>
  ) => ReadonlyArray<FormalSuite>;
  readonly ff: (fallback: string) => string;
  readonly fs: (scoped: boolean) => boolean;
  readonly hs: (matrix: ReadonlyArray<SelectMatrixEntry>) => boolean;
}

export const buildSelectOutputImpl = (
  {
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
  },
  hooks: OutputHooks
): SelectOutput => {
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
            file !== "specs.json" &&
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
          target !== "specs.json" &&
          /^[a-zA-Z0-9._/-]+$/u.test(target) &&
          !target.startsWith("-") &&
          !target.startsWith("/") &&
          !target.includes("..")
      );
    const missing = formalTargets?.find(
      (file) => !reached.some((suite) => matchesSuite(suite, file, true))
    );
    const fallback = fullFormal
      ? (reason ?? "full plan")
      : hooks.fr({
          allTargetsSafe,
          reached,
          declared,
          formalTargets,
          suites,
          missing,
        });
    const scoped = fallback === undefined;
    const affected = reached;
    const numbered = hooks.pn(scoped, affected, suites);
    summary = `formal ${fallback === undefined ? "declared" : hooks.ff(fallback)}: declared=${declared.length} reached=${reached.length} selected=${numbered.length}/${suites.length}`;
    const headroom =
      MAX_CONCURRENT_JOBS - hooks.fixedNonShardJobs - otherMatrix.length;
    const ceiling = headroom < MAX_FORMAL_SHARDS ? headroom : MAX_FORMAL_SHARDS;
    const maxShards = ceiling > 1 ? ceiling : 1;
    const shards = hooks.packSlots({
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
        formal_scoped: hooks.fs(scoped),
        formal_slots: shard.slots.join(" "),
        formal_total: shard.total,
        ...(targetArg === undefined ? {} : { formal_targets: targetArg }),
      });
  }
  const matrix = [...formalMatrix, ...otherMatrix];
  const has_shards = hooks.hs(matrix);
  const packages = selected.has("packages");
  const rust = selected.has("rust");
  const payload = `matrix=${JSON.stringify(matrix)}\nhas_shards=${has_shards ? "true" : "false"}\npackages=${packages ? "true" : "false"}\nrust=${rust ? "true" : "false"}\n`;
  return { matrix, has_shards, packages, rust, payload, summary };
};
