import { posix } from "node:path";

import { importsOps, type SourceTree } from "./imports.ts";
import {
  type FormalSuite,
  isRecord,
  isUnsafePath,
  parseStrictJson,
} from "./specs.ts";
import {
  CODE_FILE,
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
  PKG_CODE,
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
  const nextStart = (workers: ReadonlyArray<number>): number =>
    workers.reduce((earliest, time) => (time < earliest ? time : earliest));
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
  return bins.map(({ slots, seconds }) => ({
    slots,
    seconds,
    total: numbered.length,
  }));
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

const leanPathToModule = (file: string): string | undefined =>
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

const leanImports = (tree: SourceTree, file: string): ReadonlyArray<string> =>
  tree
    .read(file)
    .split("\n")
    .flatMap((line) => {
      if (!/\bimport\b/u.test(line)) return [];
      const names = /^\s*(?:public\s+)?import\s+([\w. \t]+)$/u
        .exec(line)?.[1]
        ?.trim();
      if (!names) throw new Error(`unresolved Lean import in ${file}`);
      return names.split(/\s+/u);
    });

export const leanReverseClosure = ({
  tree,
  changedLean,
}: {
  readonly tree: SourceTree;
  readonly changedLean: ReadonlyArray<string>;
}): ReadonlyArray<string> | undefined => {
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
  return [...importsOps.reverseClosureOf(roots, reverse)].sort();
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

export interface RuntimeRule {
  readonly label: string;
  readonly match: (file: string) => boolean;
  readonly suites: ReadonlySet<string>;
}

export interface RuntimeDependents {
  readonly direct: ReadonlyMap<string, ReadonlySet<string>>;
  readonly rules: ReadonlyArray<RuntimeRule>;
}

export const TCB_MANIFEST_PATH =
  "packages/ops/src/tcb-manifest-guard/tcb.manifest.json";
export const CONTRACT_LOCK_PATH = ".github/contract-lock.json";
export const BUG_REPLAY_MANIFEST_PATH =
  "packages/ops/src/bug-replay.manifest.json";
const SPECS_PATH = "specs.json";

const cargoRoots = (tree: SourceTree, roots: ReadonlyArray<string>) => {
  const dirs = new Set(roots);
  if (
    tree.files.has("rust/Cargo.toml") &&
    /\b(?:path|build)\b|\\/u.test(tree.read("rust/Cargo.toml"))
  )
    throw new Error("opaque Cargo workspace");
  for (const root of dirs) {
    const dir = posix.dirname(root);
    const file = dir + "/Cargo.toml";
    if (
      tree.files.has(dir + "/build.rs") ||
      tree.symlinks.has(dir + "/build.rs")
    )
      throw new Error(`Cargo build script in ${dir}`);
    if (tree.symlinks.has(file))
      throw new Error(`symlinked Cargo manifest ${file}`);
    if (!tree.files.has(file)) continue;
    for (const line of tree.read(file).split("\n")) {
      if (/\bbuild\b|\\/u.test(line))
        throw new Error(`opaque Cargo build: ${file}`);
      if (!/\bpath\b/u.test(line)) continue;
      const dep = /^[\w-]+\s*=\s*\{\s*path\s*=\s*"([\w./-]+)"\s*\}$/u.exec(
        line
      )?.[1];
      if (!dep || !tree.files.has(posix.join(dir, dep, "Cargo.toml")))
        throw new Error(`opaque Cargo path: ${file}`);
      dirs.add(posix.join(dir, dep, "src"));
    }
  }
  return [...dirs];
};

const rustTokens = (text: string, file: string): string => {
  const tokens =
    /\/\/[^\n]*|\/\*|\b[bc]?r(#*)"|"|'(?:\\(?:x[\da-fA-F]{2}|u\{[\da-fA-F_]+\}|.)|[^'\\])'|[{}]|\bmod\b/gu;
  const quoted = /(?:[^"\\]|\\[\s\S])*"/uy;
  const blocks = /\/\*|\*\//gu;
  const parts: Array<string> = [];
  let start = 0;
  let depth = 0;
  for (let token = tokens.exec(text); token; token = tokens.exec(text)) {
    parts.push(text.slice(start, token.index));
    const word = token[0];
    let value = " ";
    if (word === "/*") {
      blocks.lastIndex = tokens.lastIndex;
      let nesting = 1;
      while (nesting > 0) {
        const next = blocks.exec(text);
        if (!next) throw new Error(`unterminated Rust comment in ${file}`);
        nesting += next[0] === "/*" ? 1 : -1;
      }
      tokens.lastIndex = blocks.lastIndex;
    } else if (word === '"' || token[1] !== undefined) {
      const offset = tokens.lastIndex;
      const hashes = token[1];
      if (hashes === undefined) {
        quoted.lastIndex = offset;
        if (!quoted.test(text))
          throw new Error(`unterminated Rust string in ${file}`);
        tokens.lastIndex = quoted.lastIndex;
      } else {
        const end = text.indexOf('"' + hashes, offset);
        if (end < 0) throw new Error(`unterminated Rust raw string in ${file}`);
        tokens.lastIndex = end + 1 + hashes.length;
      }
      const literal = text.slice(
        offset,
        tokens.lastIndex - 1 - (hashes?.length ?? 0)
      );
      value = /^[\w./-]+$/u.test(literal) ? `"${literal}"` : '""';
    } else if (word === "{" || word === "}") {
      depth += word === "{" ? 1 : -1;
      value = word;
    } else if (word === "mod") {
      value = depth === 0 ? word : "nested_mod";
    }
    parts.push(value);
    start = tokens.lastIndex;
  }
  parts.push(text.slice(start));
  return parts.join("");
};

export const rustTargetClosure = ({
  tree,
  targetFile,
  crateSrcRoots = [],
}: {
  readonly tree: SourceTree;
  readonly targetFile: string;
  readonly crateSrcRoots?: ReadonlyArray<string>;
}): ReadonlySet<string> => {
  const found = new Set<string>();
  const queue: Array<string> = [];
  const bases = new Map<string, string | undefined>();
  const enqueue = (file: string, base?: string): void => {
    if (bases.has(file)) {
      if (bases.get(file) !== base)
        throw new Error(`conflicting Rust module bases in ${file}`);
      return;
    }
    bases.set(file, base);
    queue.push(file);
  };
  const roots = cargoRoots(tree, crateSrcRoots);
  for (const file of tree.files)
    if (
      file.endsWith(".rs") &&
      roots.some((root) => file.startsWith(root + "/"))
    )
      queue.push(file);
  for (const root of roots)
    for (const name of ["lib.rs", "main.rs"]) {
      const file = posix.join(root, name);
      if (tree.files.has(file)) enqueue(file, root);
    }
  enqueue(targetFile, posix.dirname(targetFile));
  const scanned = new Set<string>();
  while (queue.length > 0) {
    const file = queue.pop();
    if (file === undefined || scanned.has(file)) continue;
    scanned.add(file);
    const source = rustTokens(tree.read(file), file);
    const dir = posix.dirname(file);
    const resolveInput = (name: string): string => {
      const path = posix.join(dir, name);
      if (!tree.files.has(path))
        throw new Error(`missing Rust input ${name} in ${file}`);
      return path;
    };
    found.add(file);
    const includePattern =
      /\binclude(_str|_bytes)?\s*!\s*\(\s*"([\w./-]+)"\s*,?\s*\)/gu;
    const modPattern =
      /(?:#\s*\[\s*path\s*=\s*"([\w./-]+)"\s*\]\s*)?(?:pub(?:\s*\([^)]*\))?\s+)?\bmod\s+(?:r#)?(\w+)\s*;/gu;
    const rest = source
      .replace(includePattern, " ")
      .replace(modPattern, " ")
      .replace(/"[^"]*"/gu, " ")
      .replace(/\b(?:nested_)?mod\s+(?:r#)?\w+\s*\{/gu, "{")
      .replace(/\blet\s+path\s*=/gu, " ")
      .replace(/\bpath\b(?=\s*(?:[),.:{]|==|in\b))/gu, " ");
    if (/\binclude(?:_str|_bytes)?\b/u.test(rest))
      throw new Error(`unresolved include macro in ${file}`);
    if (/\b(?:mod|nested_mod|path)\b|\bfs\s*::\s*read\w*\b/u.test(rest))
      throw new Error(`opaque Rust input in ${file}`);
    for (const match of source.matchAll(includePattern)) {
      const path = resolveInput(match[2] ?? "");
      found.add(path);
      if (match[1] === undefined) enqueue(path);
    }
    for (const match of source.matchAll(modPattern)) {
      if (match[1] !== undefined) {
        enqueue(resolveInput(match[1]));
        continue;
      }
      const base = bases.get(file);
      if (base === undefined)
        throw new Error(`ambiguous Rust module base in ${file}`);
      const stem = posix.join(base, match[2] ?? "");
      const hits = [stem + ".rs", stem + "/mod.rs"].filter((path) =>
        tree.files.has(path)
      );
      if (hits.length !== 1 || hits[0] === undefined)
        throw new Error(`unresolved Rust module ${stem}`);
      enqueue(hits[0], stem);
    }
  }
  return found;
};

export const leanImportClosure = ({
  tree,
  rootFile,
}: {
  readonly tree: SourceTree;
  readonly rootFile: string;
}): ReadonlySet<string> => {
  const found = new Set<string>();
  if (!tree.files.has(rootFile))
    throw new Error(`missing Lean root ${rootFile}`);
  found.add(rootFile);
  for (const file of found) {
    for (const dep of leanImports(tree, file)) {
      const depFile = `lean/${dep.replaceAll(".", "/")}.lean`;
      if (!tree.files.has(depFile))
        throw new Error(`missing Lean import ${dep} in ${file}`);
      found.add(depFile);
    }
  }
  return found;
};

const readJsonObjectPaths = (
  tree: SourceTree,
  file: string,
  field: string,
  key = "path"
): ReadonlyArray<string> => {
  if (!tree.files.has(file)) return [];
  const parsed = parseStrictJson(tree.read(file));
  if (!isRecord(parsed)) throw new Error(`${file} must be a JSON object`);
  const list = parsed[field];
  if (list === undefined) return [];
  if (!Array.isArray(list))
    throw new Error(`${file}.${field} must be an array`);
  return list.map((item) => {
    if (
      !isRecord(item) ||
      typeof item[key] !== "string" ||
      isUnsafePath(item[key])
    )
      throw new Error(`invalid ${file}.${field} entry`);
    return item[key];
  });
};

const kcheckTargets = {
  arena_boundary: ["arena"],
  conformance: ["conformance", "rules"],
  session_boundary: ["session"],
  whnf_boundary: ["whnf"],
  cli: ["stream"],
};
export const deriveRuntimeDependents = ({
  tree,
  suites,
}: {
  readonly tree: SourceTree;
  readonly suites: ReadonlyArray<FormalSuite>;
}): RuntimeDependents => {
  const suitePaths = new Set(suites.map((suite) => suite.path));
  const present = (candidates: ReadonlyArray<string>): Set<string> =>
    new Set(candidates.filter((candidate) => suitePaths.has(candidate)));
  const direct = new Map<string, Set<string>>();
  const addDirect = (file: string, consumers: ReadonlySet<string>): void => {
    if (consumers.size === 0) return;
    const set = direct.get(file) ?? new Set<string>();
    for (const suite of consumers) set.add(suite);
    direct.set(file, set);
  };
  const rules: Array<RuntimeRule> = [];
  const addRule = (
    label: string,
    match: (file: string) => boolean,
    candidates: ReadonlyArray<string>
  ): void => {
    const consumers = present(candidates);
    if (consumers.size > 0) rules.push({ label, match, suites: consumers });
  };

  const native = (
    targetFile: string,
    crateSrcRoots: ReadonlyArray<string>,
    consumers: Set<string>
  ) => {
    if (consumers.size === 0) return;
    for (const file of rustTargetClosure({ tree, targetFile, crateSrcRoots }))
      addDirect(file, consumers);
  };
  const mutants = [...suitePaths].filter((path) =>
    /^packages\/core\/src\/verifier\/kcheck-.*-mutants\.mbt\.test\.ts$/u.test(
      path
    )
  );
  const sdf = "packages/core/src/realize/sdf-equiv.mbt.test.ts";
  const arithmetic =
    "packages/core/src/realize/rust-realize-arithmetic.mbt.test.ts";
  native(
    "rust/proofseam-core/src/lib.rs",
    ["rust/proofseam-core/src"],
    present([arithmetic])
  );

  for (const [target, families] of Object.entries(kcheckTargets)) {
    const consumers = new Set(
      mutants.filter((path) =>
        [...families, "harness"].some((name) =>
          splitOriginal(path).endsWith(`/kcheck-${name}-mutants.mbt.test.ts`)
        )
      )
    );
    native(
      `rust/proofseam-kcheck/tests/${target}.rs`,
      ["rust/proofseam-kcheck-core/src", "rust/proofseam-kcheck/src"],
      consumers
    );
  }
  native(
    "rust/proofseam-core/examples/sdf_eval.rs",
    ["rust/proofseam-core/src"],
    present([sdf])
  );
  addRule(
    "rust-kcheck-core-src",
    (file) =>
      file.startsWith("rust/proofseam-kcheck-core/src/") &&
      file.endsWith(".rs"),
    mutants
  );
  addRule(
    "rust-kcheck-bin-src",
    (file) =>
      file.startsWith("rust/proofseam-kcheck/src/") && file.endsWith(".rs"),
    mutants
  );
  addRule(
    "rust-core-src",
    (file) =>
      file.startsWith("rust/proofseam-core/src/") && file.endsWith(".rs"),
    [sdf, arithmetic]
  );

  addRule(
    "native-cli-build",
    (file) =>
      /^packages\/(?:cli|core)\/src\//u.test(file) &&
      CODE_FILE.test(file) &&
      !file.endsWith(".test.ts") &&
      !file.endsWith(".fake.ts"),
    ["packages/cli/src/runtime-loading.mbt.test.ts"]
  );
  addRule("cargo-config", (file) => file.startsWith("rust/.cargo/"), [
    ...mutants,
    arithmetic,
    sdf,
  ]);

  const sdfSuites = present([
    "packages/core/src/realize/sdf-equiv.mbt.test.ts",
  ]);
  if (sdfSuites.size > 0)
    for (const file of leanImportClosure({
      tree,
      rootFile: "lean/proofseam/sdf.lean",
    }))
      addDirect(file, sdfSuites);

  const tcbSuites = present([
    "packages/ops/src/tcb-manifest-guard.mbt.test.ts",
  ]);
  if (tcbSuites.size > 0) {
    addDirect("packages/core/src/verifier/lean-driver.ts", tcbSuites);
    for (const file of readJsonObjectPaths(tree, TCB_MANIFEST_PATH, "files"))
      addDirect(file, tcbSuites);
    addRule(
      "tcb-trust-roots",
      (file) =>
        (file.startsWith("lean/") &&
          file.endsWith(".lean") &&
          !file.startsWith("lean/.lake/") &&
          !file.startsWith("lean/pbt/")) ||
        (file.startsWith("rust/proofseam-kcheck-core/src/") &&
          file.endsWith(".rs")) ||
        (file.startsWith("packages/core/src/verifier/") &&
          file.endsWith(".ts") &&
          !file.endsWith(".test.ts") &&
          !file.endsWith(".fake.ts")),
      ["packages/ops/src/tcb-manifest-guard.mbt.test.ts"]
    );
  }

  addRule(
    "eager-import-guard",
    (file) =>
      file.startsWith("packages/core/src/") &&
      CODE_FILE.test(file) &&
      !file.endsWith(".test.ts") &&
      !file.endsWith(".fake.ts"),
    ["packages/ops/src/eager-import-guard.mbt.test.ts"]
  );

  const lockSelfSuites = present([
    "packages/ops/src/contract-lock-self.mbt.test.ts",
    "packages/ops/src/contract-lock-self-2.mbt.test.ts",
    "packages/ops/src/protocols.mbt.test.ts",
  ]);
  if (lockSelfSuites.size > 0) {
    for (const file of readJsonObjectPaths(
      tree,
      CONTRACT_LOCK_PATH,
      "governanceFiles"
    ))
      addDirect(file, lockSelfSuites);
    addDirect(CONTRACT_LOCK_PATH, lockSelfSuites);
  }

  const bugReplaySuites = present(["packages/ops/src/bug-replay.mbt.test.ts"]);
  if (bugReplaySuites.size > 0) {
    addDirect(BUG_REPLAY_MANIFEST_PATH, bugReplaySuites);
    for (const file of readJsonObjectPaths(
      tree,
      BUG_REPLAY_MANIFEST_PATH,
      "mutations",
      "file"
    ))
      addDirect(file, bugReplaySuites);
  }

  addDirect(
    SPECS_PATH,
    present([
      "packages/core/src/contract/coverage-drop.mbt.test.ts",
      "packages/core/src/contract/fault-strength-diff.mbt.test.ts",
      "packages/ops/src/select-shards.mbt.test.ts",
      "packages/ops/src/select-shards-imports.mbt.test.ts",
    ])
  );
  addRule(
    "formal-specs-includes",
    (file) => file.startsWith("formal/specs/") && file.endsWith(".json"),
    [
      "packages/core/src/contract/coverage-drop.mbt.test.ts",
      "packages/core/src/contract/fault-strength-diff.mbt.test.ts",
      "packages/ops/src/select-shards.mbt.test.ts",
      "packages/ops/src/select-shards-imports.mbt.test.ts",
    ]
  );

  const selectShardsSuites = present([
    "packages/ops/src/select-shards.mbt.test.ts",
  ]);
  if (selectShardsSuites.size > 0)
    for (const suitePath of suitePaths)
      addDirect(suitePath, selectShardsSuites);

  addRule(
    "select-shards-walk",
    (file) =>
      (PKG_CODE.test(file) &&
        CODE_FILE.test(file) &&
        !file.startsWith("packages/ops/src/fixtures/")) ||
      (file.startsWith("lean/proofseam/") && file.endsWith(".lean")) ||
      file.startsWith(".github/workflows/"),
    ["packages/ops/src/select-shards.mbt.test.ts"]
  );
  const isWalkRoot = (file: string): boolean =>
    !file.includes("/") || /^(?:\.github|apps|packages)\//u.test(file);
  addRule(
    "select-shards-imports-walk",
    (file) =>
      CODE_FILE.test(file) &&
      (isWalkRoot(file) || file.startsWith("examples/")) &&
      !file.includes("/node_modules/") &&
      !file.includes("/dist/"),
    ["packages/ops/src/select-shards-imports.mbt.test.ts"]
  );

  return { direct, rules };
};

export const runtimeSuitesForFile = ({
  file,
  runtime,
}: {
  readonly file: string;
  readonly runtime: RuntimeDependents;
}): ReadonlySet<string> => {
  const matched = new Set<string>();
  const directHit = runtime.direct.get(file);
  if (directHit !== undefined)
    for (const suite of directHit) matched.add(suite);
  for (const rule of runtime.rules)
    if (rule.match(file)) for (const suite of rule.suites) matched.add(suite);
  return matched;
};
