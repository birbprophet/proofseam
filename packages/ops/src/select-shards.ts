import { execFileSync } from "node:child_process";
import { appendFileSync, readFileSync, realpathSync } from "node:fs";
import { stripTypeScriptTypes } from "node:module";
import { posix, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import * as vm from "node:vm";

import * as S from "./select-shards/index.ts";

const {
  ALL_SHARDS,
  BAD_GLOB,
  BUG_REPLAY_MANIFEST_PATH,
  CODE_FILE,
  CONTRACT_LOCK_PATH,
  FAIL_BASENAME,
  FOLLOWED_FILE,
  MAX_FORMAL_SHARDS,
  PKG_CODE,
  PROMISOR_KEY,
  PROOF_SOURCE,
  SPECS_PATH,
  SPLIT_SUFFIX,
  TYPESCRIPT_FILE,
  below,
  closeTriggers,
  nextStart,
  refuseSymlink,
  resolveAlias,
  rustTokens,
  under,
} = S;

export * from "./select-shards/reexports.ts";

const FIXED_NON_SHARD_JOBS = 7;

export const isUnsafePath = (f: unknown): boolean =>
  typeof f !== "string" ||
  /[\\\p{Cc}]/u.test(f) ||
  f.split("/").some((part) => part === "" || part === "." || part === "..");

export const splitOriginal = (path: string): string =>
  path.replace(SPLIT_SUFFIX, "");

const PACKAGE_IMPORT =
  /^(?:(?:node|bun):)?(?:@[\w.~-]+\/)?[\w~-][\w.~-]*(?:\/(?!\.{1,2}(?:\/|$))[\w.+-]+)*$/u;
const PRODUCTION_SOURCE =
  /^packages\/(?!ops\/)[^/]+\/src\/(?!.*\.(?:test|fake)\.)/u;
const GAPS: ReadonlyArray<RegExp> = [
  /\s+/uy,
  /\/\/[^\r\n\u2028\u2029]*/uy,
  /\/\*[\s\S]*?\*\//uy,
];

const skipGaps = (source: string, start: number): number => {
  let at = start;
  for (;;) {
    const from = at;
    for (const gap of GAPS) at += S.textAt(gap, source, at).length;
    if (at === from) return at;
  }
};

const decodeQuoted = (quoted: string): string => {
  const [request] = new vm.SourceTextModule(`import ${quoted}`).moduleRequests;
  if (request === undefined) throw new Error("unreadable module specifier");
  return request.specifier;
};

const parsesAsModule = (source: string): boolean => {
  try {
    return new vm.SourceTextModule(source).status === "unlinked";
  } catch {
    return false;
  }
};

const stripIfTs = (file: string, source: string): string => {
  const code = TYPESCRIPT_FILE.test(file)
    ? stripTypeScriptTypes(source)
    : source;
  return code;
};

const candidateTargets = ({
  importer,
  specifier,
  aliases,
  tree,
}: S.CandidateTargetsInput): ReadonlyArray<string> => {
  const { files, symlinks } = tree;
  const aliased = resolveAlias(specifier, aliases);
  if (aliased === undefined && !/^\.{1,2}\//u.test(specifier)) {
    if (
      PACKAGE_IMPORT.test(specifier) &&
      !/^@proofseam(?:\/|$)/u.test(specifier)
    )
      return [];
    throw new Error(`unsupported package path ${specifier} in ${importer}`);
  }
  if (/[?#%\\]/u.test(specifier))
    throw new Error(`unsupported import path ${specifier} in ${importer}`);
  const candidates = S.candidateList(aliased, importer, specifier, (base) => {
    if (files.has(`${base}/package.json`))
      throw new Error(`unsupported package import ${specifier} in ${importer}`);
  });
  for (const candidate of candidates) refuseSymlink(candidate, symlinks);
  if (!candidates.some((candidate) => files.has(candidate)))
    throw new Error(`unresolved local import ${specifier} in ${importer}`);
  const opaque = candidates.find(
    (candidate) => files.has(candidate) && !FOLLOWED_FILE.test(candidate)
  );
  if (opaque !== undefined)
    throw new Error(`unsupported file ${opaque} imported by ${importer}`);
  return candidates;
};

const pickLightest = (
  bins: ReadonlyArray<S.PackBin>,
  count: number
): S.PackBin => {
  const lightest = bins.reduce((best, bin) =>
      nextStart(bin.workers) < nextStart(best.workers) ||
      (nextStart(bin.workers) === nextStart(best.workers) &&
        bin.seconds < best.seconds)
        ? bin
        : best
  );
  return count >= 0 ? lightest : lightest;
};

const checkCargoRoot = (
  tree: S.SourceTree,
  dir: string,
  file: string,
  r: string,
  dirs: Set<string>
): void => {
  for (const root of [r]) {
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
      const dep = S.parseCargoPathDep(tree, dir, file, line);
      dirs.add(posix.join(dir, dep, "src"));
    }
    if (root === "") dirs.delete(root);
  }
};

const scanRustFile = ({
  tree,
  file,
  dir,
  found,
  bases,
  enqueue,
  resolveInput,
}: S.ScanRustFileInput): void => {
  const source = rustTokens(tree.read(file), file);
  const includePattern = S.RUST_INCLUDE_PATTERN;
  const modPattern =
    /(?:#\s*\[\s*path\s*=\s*"([\w./-]+)"\s*\]\s*)?(?:pub(?:\s*\([^)]*\))?\s+)?\bmod\s+(?:r#)?(\w+)\s*;/gu;
  const rest = S.stripRustKnownForms(source, modPattern);
  if (/\binclude(?:_str|_bytes)?\b/u.test(rest))
    throw new Error(`unresolved include macro in ${file}`);
  if (/\b(?:mod|nested_mod|path)\b|\bfs\s*::\s*read\w*\b/u.test(rest))
    throw new Error(`opaque Rust input in ${file}`);
  const scan = (): void => {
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
      const hits = S.rustModHits(tree, stem);
      if (hits.length !== 1 || hits[0] === undefined)
        throw new Error(`unresolved Rust module ${stem}`);
      enqueue(hits[0], stem);
    }
  };
  if (dir !== undefined) scan();
};

const addRuntimeRules = (r: S.RuntimeDepsCtx): void => {
  const { addDirect, addRule, present, readPaths, mutants, arithmetic } = r;
  r.nc(present([arithmetic]));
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
    r.cn
  );
  addRule("cargo-config", (file) => file.startsWith("rust/.cargo/"), r.an);
  if (r.ts.size > 0) {
    addRule(
      "tcb-trust-roots",
      (file) =>
        r.tb(file) ||
        (file.startsWith("packages/core/src/verifier/") &&
          file.endsWith(".ts") &&
          r.pc(file)),
      r.tl
    );
  }
  addRule(
    "eager-import-guard",
    (file) =>
      file.startsWith("packages/core/src/") &&
      CODE_FILE.test(file) &&
      r.pc(file),
    r.el
  );
  if (r.ls.size > 0)
    for (const file of readPaths(
      CONTRACT_LOCK_PATH,
      "governanceFiles"
    ))
      addDirect(file, r.ls);
  if (r.bs.size > 0)
    for (const file of readPaths(
      BUG_REPLAY_MANIFEST_PATH,
      "mutations",
      "file"
    ))
      addDirect(file, r.bs);
  addDirect(
    SPECS_PATH,
    present(r.ss)
  );
  addRule(
    "select-shards-walk",
    (file) =>
      (PKG_CODE.test(file) &&
        CODE_FILE.test(file) &&
        !file.startsWith("packages/ops/src/fixtures/")) ||
      r.we(file),
    r.wl
  );
  const isWalkRoot = (file: string): boolean =>
    !file.includes("/") || /^(?:\.github|apps|packages)\//u.test(file);
  addRule(
    "select-shards-imports-walk",
    (file) =>
      CODE_FILE.test(file) &&
      (isWalkRoot(file) || file.startsWith("examples/")) &&
      r.ni(file),
    r.il
  );
};

const shouldIncludeFormalTargets = (
  flags: S.RouteFlags,
  replay: boolean
): boolean => {
  const includeFormalTargets =
    (flags.usedSpecsDiff || flags.usedDerivedTargets || replay) &&
    !flags.fullFormal;
  return includeFormalTargets;
};

const makeOutputHooks: S.HubHooks["output"] = (fullFormal) => {
  return {
    fr: ({
      allTargetsSafe,
      reached,
      declared,
      formalTargets,
      suites,
      missing,
    }) => {
      if (!allTargetsSafe) return "unsafe target";
      if (reached.length === 0) return "no reached suites";
      if (formalTargets?.length === 0) return "empty targets";
      if (new Set(suites.map((suite) => suite.path)).size !== suites.length)
        return "ambiguous suite paths";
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
    },
    pn: (scoped, affected, suites) => {
      const numbered = scoped ? affected : suites;
      return numbered;
    },
    ff: (fallback) => `full (${fallback})`,
    fs: (scoped) => {
      const entry = { formal_scoped: scoped, fullFormal };
      return entry.formal_scoped;
    },
    hs: (matrix) => {
      const has_shards = matrix.length > 0;
      return has_shards;
    },
  };
};

const makeRouteHooks = (): S.HubHooks["route"] => {
  return {
    ug: (f) =>
      typeof f !== "string" ||
      isUnsafePath(f) ||
      BAD_GLOB.test(f) ||
      FAIL_BASENAME.test(f) ||
      under(f, ".github/workflows"),
    tw: (twins, file) => {
      if (twins.has(file)) return true;
      return false;
    },
    op: (f) =>
      f === "packages/ops/src/kcheck-bench.ts" ||
      f === "packages/ops/src/bug-replay.ts" ||
      f === "packages/ops/src/bug-replay.manifest.json",
    qs: (flags) => {
      flags.fullDogfood = true;
      flags.fullCore = true;
    },
    dc: (f) => under(f, "docs") || under(f, "apps/web"),
    cv: (f, add) => {
      if (f === "rust/proofseam-kcheck/vectors/conformance.ndjson") add("lean");
    },
    tm: (f) =>
      f === "packages/ops/src/tcb-manifest-guard/tcb.manifest.json" ||
      f === "packages/ops/src/tcb-manifest-guard.ts",
    dr: (f, coreRoots) => {
      const add = (): void => {
        if (f === "packages/ops/src/driver-catch-guard.ts")
          coreRoots.add("packages/ops/src/driver-catch-guard.mbt.test.ts");
      };
      add();
    },
    kl: (fromClosure, add) => {
      if (!fromClosure) add("lean");
    },
    wp: (f, add) => {
      if (!PROOF_SOURCE.test(f)) add("packages");
    },
    ln: (f, add) => {
      if (!under(f, "lean")) return false;
      else if (under(f, "lean")) add("lean", "packages", "core-mbt");
      return true;
    },
    rc: (f) => under(f, "rust/.cargo"),
    rs: (f, add) => {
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
    },
    ct: (f, triggers, setReverseOnly) => {
      let reverseOnly = false;
      if (!triggers.has(f)) reverseOnly = true;
      if (reverseOnly) setReverseOnly(true);
    },
    sd: (selected, flags) => {
      if (selected.has("formal") && !flags.fullFormal) {
        return true;
      }
      return false;
    },
    uc: (suite, input) => !suite.inputs.has(input),
    ft: shouldIncludeFormalTargets,
  };
};

const api = S.createSelectShardsApi(
  {
    ru: (p) => readFileSync(p, "utf8"),
    ri: () => readFileSync(0, "utf8"),
    eb: (cmd, args, input, maxBuffer) =>
      execFileSync(cmd, [...args], {
        input,
        maxBuffer,
        stdio: ["pipe", "pipe", "pipe"],
      }),
    eu: (cmd, args, input, maxBuffer) =>
      execFileSync(cmd, [...args], {
        encoding: "utf8",
        ...(input === undefined ? {} : { input }),
        maxBuffer,
        stdio: [input === undefined ? "ignore" : "pipe", "pipe", "pipe"],
      }),
    wo: (t) => {
      process.stdout.write(t);
    },
    we: (t) => {
      process.stderr.write(t);
    },
    wf: (out, payload) => {
      if (out !== undefined && out !== "") appendFileSync(out, payload, "utf8");
      else process.stdout.write(payload);
    },
    ep: process.execPath,
    sp: fileURLToPath(import.meta.url),
    av: process.argv,
    rp: realpathSync,
    rs: resolve,
    de: () => process.env,
  },
  {
    fj: FIXED_NON_SHARD_JOBS,
    pi: PACKAGE_IMPORT,
    ps: PRODUCTION_SOURCE,
    up: isUnsafePath,
    specs: {
      putTrigger: (p, triggers) => {
        if (typeof p !== "string" || isUnsafePath(p) || BAD_GLOB.test(p))
          throw new Error(`invalid trigger path: ${String(p)}`);
        triggers.add(p);
      },
      isBlankKilledBy: (killedBy) => killedBy.trim() === "",
      buildSuite: (path, breaks, inputs) => ({
        path,
        breaks: Array.isArray(breaks) ? breaks.length : 0,
        inputs,
      }),
    },
    sg: skipGaps,
    dq: decodeQuoted,
    bc: (literal, next) => literal === "" || !/[),]/u.test(next),
    et: (token, at) => {
      const chk = (start: number): boolean | undefined => {
        if (token === "") throw new Error(`unsupported type import at ${start}`);
        return false;
      };
      return chk(at) === undefined;
    },
    el: (source, start) => {
      const at = skipGaps(source, start);
      const type = S.textAt(S.NAME, source, at) === "type" ? 4 : 0;
      return /[{*]/u.test(source[skipGaps(source, at + type)] ?? "");
    },
    pm: parsesAsModule,
    st: stripIfTs,
    be: (index) => {
      for (const _ of [0]) {
        throw new Error(`unsupported escaped name at ${index}`);
      }
      return true;
    },
    ifn: (code) => {
      const { moduleRequests } = new vm.SourceTextModule(code);
      return new Set(moduleRequests.map(({ specifier }) => specifier));
    },
    oe: (found, erased) => {
      for (const _ of [0]) {
        if (erased !== undefined) found.add(erased);
      }
    },
    ar: (word, code, start) => {
      for (const _ of [0]) {
        let open = start;
        if (word === "require" && code.startsWith("?.", open))
          open = skipGaps(code, open + 2);
        return open;
      }
      return undefined;
    },
    cm: (code, index, end, open, found, callSpecifier) => {
      const masked = `${code.slice(0, index)}1 1${code.slice(end)}`;
      if (!parsesAsModule(masked)) found.add(callSpecifier(code, open));
    },
    ct: candidateTargets,
    rp: (importer, modules) => {
      const parsed = modules.get(importer);
      if (parsed === undefined)
        throw new Error(`missing source file: ${importer}`);
      if (parsed.error !== "") throw new Error(`${importer}: ${parsed.error}`);
      return parsed;
    },
    cs: (suite, tree, importsOf) => {
      for (const input of suite.inputs) refuseSymlink(input, tree.symlinks);
      const closure = new Set(suite.inputs);
      const readable = (file: string): boolean =>
        CODE_FILE.test(file) &&
        !PRODUCTION_SOURCE.test(file) &&
        (tree.files.has(file) || suite.inputs.has(file));
      for (const file of closure)
        if (readable(file))
          for (const target of importsOf(file))
            if (!PRODUCTION_SOURCE.test(target)) closure.add(target);
      return { ...suite, closure };
    },
    so: splitOriginal,
    pack: {
      cd: (work, targetSeconds) => Math.ceil(work / targetSeconds),
      cl: (work, desired, maxShards, bounded) => {
        const limit = maxShards === undefined ? desired : bounded;
        return work >= 0 ? limit : limit;
      },
      mb: () => ({
        slots: new Array<number>(),
        workers: new Array<number>(0, 0, 0),
        seconds: 0,
      }),
      pl: pickLightest,
    },
    pl: (line, file) => {
      if (!/\bimport\b/u.test(line)) return [];
      const names = /^\s*(?:public\s+)?import\s+([\w. \t]+)$/u
        .exec(line)?.[1]
        ?.trim();
      if (!names) throw new Error(`unresolved Lean import in ${file}`);
      return names.split(/\s+/u);
    },
    cr: checkCargoRoot,
    sr: scanRustFile,
    mr: (r, found) => {
      const chk = (rootFile: string): Set<string> => {
        throw new Error(`missing Lean root ${rootFile}`);
      };
      return found.size >= 0 ? chk(r) : found;
    },
    md: (dep, file) => {
      for (const _ of [0]) {
        throw new Error(`missing Lean import ${dep} in ${file}`);
      }
      return true;
    },
    rr: addRuntimeRules,
    nc: ["packages/cli/src/runtime-loading.mbt.test.ts"],
    route: makeRouteHooks(),
    ss: (files, triggers, routeFiles) => {
      if (!Array.isArray(files) || files.length === 0) return [...ALL_SHARDS];
      return [...routeFiles(files, triggers).ids];
    },
    output: makeOutputHooks,
    rs: (entry, symlinks) => {
      const link = /^120000 blob [0-9a-f]+\t([\s\S]+)$/u.exec(entry)?.[1];
      if (link !== undefined) symlinks.add(link);
    },
    pr: (git) => {
      const partial = git(["config", "--default", "", "--get", PROMISOR_KEY]);
      return partial;
    },
    cd: (event, mainPush, base) =>
      (event === "pull_request" || event === "push") &&
      !mainPush &&
      /^[0-9a-f]{40,64}$/iu.test(base) &&
      !/^0+$/u.test(base),
    pa: (event, base, git) => {
      if (event === "push") git(["merge-base", "--is-ancestor", base, "HEAD"]);
    },
    id: (field) => field === "D",
    sc: ({ changed, closed, context, selectPlan, loadSpecsTriggers }) => {
      const run = () => {
        const plan = selectPlan({
          files: changed,
          triggers: closeTriggers({
            triggers: loadSpecsTriggers(),
            suites: closed,
          }),
          context,
        });
        let suites: ReadonlyArray<S.FormalSuite> | undefined;
        suites = closed;
        return { plan, nextSuites: suites };
      };
      return run();
    },
  }
);

export const {
  buildReverseImports,
  buildSelectOutput,
  closeFormalSuites,
  deriveRuntimeDependents,
  diffSpecsJson,
  formalSuiteSeconds,
  helperFiles,
  leanImportClosure,
  leanReverseClosure,
  loadFormalSuites,
  loadSpecsTriggers,
  packFormalShards,
  parseFormalSuites,
  parseSpecsTriggers,
  readModules,
  readProductionModules,
  runCli,
  rustTargetClosure,
  selectPlan,
  selectShards,
  twinInputsOf,
} = api;

api.maybeRunMain();
