import { spawnSync } from "node:child_process";
import {
  lstatSync,
  mkdirSync,
  readdirSync,
  readFileSync,
  realpathSync,
  writeFileSync,
} from "node:fs";
import { dirname, join, relative } from "node:path";

import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as FileSystem from "effect/FileSystem";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Str from "effect/String";

const LEAN_DIR = "lean";
const LEAN_PROOFSEAM_DIR = "lean/proofseam";
export const LEAN_BARREL_PATH = "lean/proofseam.lean";
export const LEAN_CONFIG_PATHS: ReadonlyArray<string> = [
  "lean/lean-toolchain",
  "lean/lakefile.toml",
  "lean/lake-manifest.json",
];
const LEAN_MODULE_PATH = /^lean\/(proofseam\/[a-z0-9_/]+)\.lean$/u;
const ZERO_SHA = Str.repeat(40)("0");

const isLeanConfigPath = (filePath: string): boolean =>
  Arr.contains(LEAN_CONFIG_PATHS, filePath);

export interface RetiredLeanModule {
  readonly module: string;
  readonly path: string;
  readonly sha256: C.Sha256Digest;
}

const APPROVED_RETIRED_LEAN_MODULES: ReadonlyArray<RetiredLeanModule> = [
  {
    module: "proofseam.ratchet",
    path: "lean/proofseam/ratchet.lean",
    sha256:
      "sha256:e6ad54a5c863004b14f8baf542f63aef010034c801de789c636090eccc13f71c",
  },
];

export type GitRunner = (input: {
  readonly root: string;
  readonly args: ReadonlyArray<string>;
}) => string | undefined;

const gitRaw: GitRunner = ({ root, args }) => {
  const r = spawnSync("git", args, {
    cwd: root,
    encoding: "utf8",
    maxBuffer: 67_108_864,
  });
  return r.status === 0 ? r.stdout : undefined;
};

const gitLine = (
  runGit: GitRunner,
  root: string,
  args: ReadonlyArray<string>
): string | undefined => {
  const out = runGit({ root, args });
  return out === undefined ? undefined : Str.trim(out);
};

const listed = (xs: ReadonlyArray<string>) =>
  xs.length > 20
    ? `${Arr.join(Arr.take(xs, 20), "; ")}; and ${String(xs.length - 20)} more`
    : Arr.join(xs, "; ");

export const resolveMergeBase = (input: {
  readonly root: string;
  readonly before?: string | undefined;
  readonly runGit?: GitRunner | undefined;
}): Result.Result<string, string> => {
  const { root, before, runGit = gitRaw } = input;
  if (
    gitLine(runGit, root, ["rev-parse", "--is-shallow-repository"]) !== "false"
  )
    return Result.fail(
      "cannot verify Lean statement immutability without full git history"
    );
  const head = gitLine(runGit, root, ["rev-parse", "HEAD"]);
  const merged = gitLine(runGit, root, ["merge-base", "origin/main", "HEAD"]);
  if (head === undefined || merged === undefined)
    return Result.fail("cannot find git merge-base with origin/main");
  if (merged !== head) return Result.succeed(merged);
  const pushed =
    before === undefined || before === "" || before === ZERO_SHA
      ? head
      : gitLine(runGit, root, [
          "merge-base",
          "--end-of-options",
          before,
          "HEAD",
        ]);
  if (pushed === undefined)
    return Result.fail(`cannot find previous commit ${before ?? ""}`);
  const previous =
    pushed === head ? gitLine(runGit, root, ["rev-parse", "HEAD^"]) : pushed;
  return previous === undefined
    ? Result.fail("cannot find parent commit of HEAD")
    : Result.succeed(previous);
};

export const readBaseLeanTree = (input: {
  readonly root: string;
  readonly base: string;
  readonly runGit?: GitRunner | undefined;
}): Result.Result<ReadonlyMap<string, string>, string> => {
  const { root, base, runGit = gitRaw } = input;
  const listedFiles = runGit({
    root,
    args: [
      "ls-tree",
      "-r",
      "--name-only",
      base,
      "--",
      LEAN_PROOFSEAM_DIR,
      LEAN_BARREL_PATH,
      ...LEAN_CONFIG_PATHS,
    ],
  });
  if (listedFiles === undefined)
    return Result.fail(`cannot list Lean files at ${base}`);
  const paths = Arr.filter(
    Arr.map(Str.split("\n")(listedFiles), Str.trim),
    (p) => p !== "" && (Str.endsWith(".lean")(p) || isLeanConfigPath(p))
  );
  const tree = new Map<string, string>();
  for (const file of paths) {
    const content = runGit({ root, args: ["show", `${base}:${file}`] });
    if (content === undefined)
      return Result.fail(`cannot read ${file} at ${base}`);
    tree.set(file, content);
  }
  return Result.succeed(tree);
};

const walkLeanFiles = (root: string, dir: string): Array<string> =>
  Arr.flatMap(readdirSync(dir, { withFileTypes: true }), (entry) => {
    const full = join(dir, entry.name);
    if (entry.isDirectory()) return walkLeanFiles(root, full);
    if (!entry.isFile() || !Str.endsWith(".lean")(entry.name)) return [];
    return [Str.replaceAll("\\", "/")(relative(root, full))];
  });

const readHeadLeanTree = (
  root: string
): Result.Result<ReadonlyMap<string, string>, string> =>
  Result.try({
    try: () => {
      const tree = new Map<string, string>();
      const barrelFull = join(root, LEAN_BARREL_PATH);
      if (lstatSync(barrelFull, { throwIfNoEntry: false })?.isFile())
        tree.set(LEAN_BARREL_PATH, readFileSync(barrelFull, "utf8"));
      for (const configPath of LEAN_CONFIG_PATHS) {
        const configFull = join(root, configPath);
        if (lstatSync(configFull, { throwIfNoEntry: false })?.isFile())
          tree.set(configPath, readFileSync(configFull, "utf8"));
      }
      const proofseamDir = join(root, LEAN_PROOFSEAM_DIR);
      if (lstatSync(proofseamDir, { throwIfNoEntry: false })?.isDirectory()) {
        for (const rel of Arr.sort(
          walkLeanFiles(root, proofseamDir),
          Order.String
        ))
          tree.set(rel, readFileSync(join(root, rel), "utf8"));
      }
      return tree;
    },
    catch: (cause) => `cannot read Lean files at HEAD: ${String(cause)}`,
  });

const moduleFromPath = (
  filePath: string
): { readonly module: string; readonly relPath: string } | undefined => {
  const match = LEAN_MODULE_PATH.exec(filePath);
  const stem = match?.[1];
  if (stem === undefined) return undefined;
  return {
    module: Str.replaceAll("/", ".")(stem),
    relPath: `${stem}.lean`,
  };
};

const pathFromModule = (moduleName: string): string =>
  `${Str.replaceAll(".", "/")(moduleName)}.lean`;

export interface LeanComparisonPlan {
  readonly kind: "unchanged" | "compare";
  readonly affectedModules: ReadonlyArray<string>;
  readonly retiredModules: ReadonlyArray<string>;
  readonly baseFiles: ReadonlyMap<string, string>;
  readonly headFiles: ReadonlyMap<string, string>;
}

const isApprovedRetirement = (input: {
  readonly module: string;
  readonly path: string;
  readonly baseSource: string;
  readonly retired: ReadonlyArray<RetiredLeanModule>;
}): boolean => {
  const digest = C.sha256Digest(input.baseSource);
  return Arr.some(
    input.retired,
    (pin) =>
      pin.module === input.module &&
      pin.path === input.path &&
      pin.sha256 === digest
  );
};

const bfs = (
  starts: ReadonlyArray<string>,
  neighbors: (node: string) => ReadonlyArray<string>
): ReadonlySet<string> => {
  const seen = new Set<string>();
  const queue = [...starts];
  for (let i = 0; i < queue.length; i += 1) {
    const cur = queue[i];
    if (cur === undefined || seen.has(cur)) continue;
    seen.add(cur);
    for (const next of neighbors(cur)) if (!seen.has(next)) queue.push(next);
  }
  return seen;
};

export const planLeanImmutability = (input: {
  readonly baseTree: ReadonlyMap<string, string>;
  readonly headTree: ReadonlyMap<string, string>;
  readonly retired?: ReadonlyArray<RetiredLeanModule> | undefined;
}): Result.Result<LeanComparisonPlan, string> => {
  const { baseTree, headTree, retired = APPROVED_RETIRED_LEAN_MODULES } = input;
  const baseBarrel = baseTree.get(LEAN_BARREL_PATH);
  if (baseBarrel !== undefined && !W.isImportOnlyLean(baseBarrel))
    return Result.fail(
      `${LEAN_BARREL_PATH} at merge-base contains non-import declarations`
    );
  const headBarrel = headTree.get(LEAN_BARREL_PATH);
  if (headBarrel !== undefined && !W.isImportOnlyLean(headBarrel))
    return Result.fail(
      `${LEAN_BARREL_PATH} at HEAD contains non-import declarations`
    );

  const baseByMod = new Map<string, string>();
  const headByMod = new Map<string, string>();
  const pathByMod = new Map<string, string>();

  for (const [filePath, source] of baseTree) {
    if (filePath === LEAN_BARREL_PATH || isLeanConfigPath(filePath)) continue;
    const parsed = moduleFromPath(filePath);
    if (parsed === undefined)
      return Result.fail(`unexpected Lean path at merge-base: ${filePath}`);
    baseByMod.set(parsed.module, source);
    pathByMod.set(parsed.module, filePath);
  }
  for (const [filePath, source] of headTree) {
    if (filePath === LEAN_BARREL_PATH || isLeanConfigPath(filePath)) continue;
    const parsed = moduleFromPath(filePath);
    if (parsed === undefined)
      return Result.fail(`unexpected Lean path at HEAD: ${filePath}`);
    headByMod.set(parsed.module, source);
    pathByMod.set(parsed.module, filePath);
  }

  const allMods = Arr.sort(
    Arr.dedupe([...baseByMod.keys(), ...headByMod.keys()]),
    Order.String
  );
  const baseSources = new Map<string, string>();
  const headSources = new Map<string, string>();
  const changedModules: Array<string> = [];
  const retiredModules: Array<string> = [];

  for (const mod of allMods) {
    const baseSrc = baseByMod.get(mod);
    const headSrc = headByMod.get(mod);
    const filePath = pathByMod.get(mod) ?? "";
    if (
      baseSrc !== undefined &&
      headSrc === undefined &&
      isApprovedRetirement({
        module: mod,
        path: filePath,
        baseSource: baseSrc,
        retired,
      })
    ) {
      retiredModules.push(mod);
      continue;
    }
    if (baseSrc !== undefined) baseSources.set(mod, baseSrc);
    if (headSrc !== undefined) headSources.set(mod, headSrc);
    if (baseSrc !== headSrc) changedModules.push(mod);
  }

  const changedConfigs = Arr.filter(
    LEAN_CONFIG_PATHS,
    (configPath) => baseTree.get(configPath) !== headTree.get(configPath)
  );
  if (changedConfigs.length > 0)
    return Result.fail(
      `Lean toolchain/Lake config changed (${Arr.join(changedConfigs, ", ")}); base and head cannot be compared under a single Lean config without explicit config-change approval`
    );

  if (changedModules.length === 0)
    return Result.succeed({
      kind: "unchanged",
      affectedModules: [],
      retiredModules,
      baseFiles: new Map(),
      headFiles: new Map(),
    });

  const knownMods = new Set([...baseSources.keys(), ...headSources.keys()]);
  const forward = new Map<string, Array<string>>();
  const reverse = new Map<string, Array<string>>();
  for (const mod of knownMods) {
    const imps = Arr.filter(
      Arr.dedupe([
        ...W.parseImports(baseSources.get(mod) ?? ""),
        ...W.parseImports(headSources.get(mod) ?? ""),
      ]),
      (dep) => knownMods.has(dep)
    );
    forward.set(mod, imps);
    for (const dep of imps) {
      const rev = reverse.get(dep) ?? [];
      rev.push(mod);
      reverse.set(dep, rev);
    }
  }

  const affectedModules = Arr.sort(
    [...bfs(changedModules, (mod) => reverse.get(mod) ?? [])],
    Order.String
  );
  const closureModules = Arr.sort(
    [...bfs(affectedModules, (mod) => forward.get(mod) ?? [])],
    Order.String
  );

  const baseFiles = new Map<string, string>();
  const headFiles = new Map<string, string>();
  for (const mod of closureModules) {
    const rel = pathFromModule(mod);
    const b = baseSources.get(mod);
    const h = headSources.get(mod);
    if (b !== undefined) baseFiles.set(rel, b);
    if (h !== undefined) headFiles.set(rel, h);
  }

  return Result.succeed({
    kind: "compare",
    affectedModules,
    retiredModules,
    baseFiles,
    headFiles,
  });
};

export interface ImmutabilitySummary {
  readonly checkedCount: number;
  readonly addedCount: number;
  readonly unchangedCount: number;
}

export const judgeImmutabilityReport = (input: {
  readonly report: W.StatementImmutabilityReport;
  readonly affectedModules: ReadonlyArray<string>;
}): Result.Result<ImmutabilitySummary, string> => {
  const { report, affectedModules } = input;
  if (affectedModules.length === 0)
    return Result.fail("expected at least one affected Lean module");
  if (
    report.checkedCount <= 0 ||
    report.entries.length === 0 ||
    report.checkedCount !== report.entries.length
  )
    return Result.fail(
      `expected checked Lean theorems for affected modules: ${listed(affectedModules)}`
    );
  const broken = Arr.filter(
    report.entries,
    (e) => e.status === "changed" || e.status === "removed"
  );
  if (!report.immutable || report.violations.length > 0 || broken.length > 0) {
    const entries = report.violations.length > 0 ? report.violations : broken;
    const details =
      entries.length > 0
        ? Arr.map(entries, (v) => `${v.status} ${v.name}`)
        : ["immutability check rejected without violation details"];
    return Result.fail(
      `Lean statements changed or removed since merge-base: ${listed(details)}`
    );
  }
  const addedCount = Arr.filter(
    report.entries,
    (e) => e.status === "added"
  ).length;
  const unchangedCount = Arr.filter(
    report.entries,
    (e) => e.status === "unchanged"
  ).length;
  return Result.succeed({
    checkedCount: report.checkedCount,
    addedCount,
    unchangedCount,
  });
};

const writeTree = (dir: string, files: ReadonlyMap<string, string>) => {
  mkdirSync(dir, { recursive: true });
  for (const [rel, content] of files) {
    const full = join(dir, rel);
    mkdirSync(dirname(full), { recursive: true });
    writeFileSync(full, content, "utf8");
  }
};

export interface StatementCheckOutcome {
  readonly base: string;
  readonly comparedModules: number;
  readonly checkedTheorems: number;
  readonly retiredModules: ReadonlyArray<string>;
}

export const checkLeanStatementImmutability = (input: {
  readonly root: string;
  readonly before?: string | undefined;
  readonly timeoutMs?: number | undefined;
}): Effect.Effect<StatementCheckOutcome, string, FileSystem.FileSystem> =>
  Effect.gen(function* () {
    const { root, before, timeoutMs = 300_000 } = input;
    const base = yield* Effect.fromResult(resolveMergeBase({ root, before }));
    const baseTree = yield* Effect.fromResult(readBaseLeanTree({ root, base }));
    const headTree = yield* Effect.fromResult(readHeadLeanTree(root));
    const plan = yield* Effect.fromResult(
      planLeanImmutability({ baseTree, headTree })
    );
    if (plan.kind === "unchanged")
      return {
        base,
        comparedModules: 0,
        checkedTheorems: 0,
        retiredModules: plan.retiredModules,
      };
    const fs = yield* FileSystem.FileSystem;
    const dir = yield* Effect.mapBoth(
      fs.makeTempDirectoryScoped({ prefix: "proofseam-stmts-" }),
      {
        onSuccess: (d) => realpathSync(d),
        onFailure: (cause) => String(cause),
      }
    );
    const baseDir = join(dir, "base");
    const headDir = join(dir, "head");
    writeTree(baseDir, plan.baseFiles);
    writeTree(headDir, plan.headFiles);
    const report = yield* W.verifyStatementImmutability({
      basePath: baseDir,
      headPath: headDir,
      projectDir: join(root, LEAN_DIR),
      timeoutMs,
    }).pipe(Effect.mapError((e) => e.message));
    const summary = yield* Effect.fromResult(
      judgeImmutabilityReport({
        report,
        affectedModules: plan.affectedModules,
      })
    );
    return {
      base,
      comparedModules: plan.affectedModules.length,
      checkedTheorems: summary.checkedCount,
      retiredModules: plan.retiredModules,
    };
  }).pipe(Effect.scoped);
