import {
  ALL_SHARDS,
  BUG_REPLAY_MANIFEST_PATH,
  CODE_FILE,
  CONTRACT_LOCK_PATH,
  PKG_CODE,
  TCB_MANIFEST_PATH,
} from "./constants.ts";
import { allLeanModules, coreMbtFiles } from "./packing.ts";
import { fullRun } from "./routing.ts";
import type {
  FormalSuite,
  ModuleImports,
  RuntimeDependents,
  ScopeContext,
  SelectOutput,
  SelectPlan,
  SourceTree,
} from "./types.ts";

export interface LoadHeadTreeHooks {
  readonly git: (args: ReadonlyArray<string>, input?: string) => Buffer;
  readonly recordSymlink: (
    entry: string,
    symlinks: Set<string>
  ) => void;
  readonly readPromisor: (
    git: (args: ReadonlyArray<string>, input?: string) => Buffer
  ) => Buffer;
}

export const loadHeadTreeImpl = (
  fetchBlobs: boolean,
  hooks: LoadHeadTreeHooks
): SourceTree => {
  const { git } = hooks;
  const blobs = new Map<string, string>();
  const symlinks = new Set<string>();
  for (const entry of git(["ls-tree", "-r", "-z", "HEAD"])
    .toString("utf8")
    .split("\0")) {
    const match = /^100\d{3} blob ([0-9a-f]+)\t([\s\S]+)$/u.exec(entry);
    if (match !== null) blobs.set(match[2] ?? "", match[1] ?? "");
    hooks.recordSymlink(entry, symlinks);
  }
  const sources = new Map<string, string>();
  if (fetchBlobs) {
    const paths = [...blobs.keys()].filter(
      (path) =>
        path === "tsconfig.json" ||
        path === "specs.json" ||
        path.endsWith("/Cargo.toml") ||
        path === TCB_MANIFEST_PATH ||
        path === CONTRACT_LOCK_PATH ||
        path === BUG_REPLAY_MANIFEST_PATH ||
        CODE_FILE.test(path) ||
        (path.startsWith("lean/") && path.endsWith(".lean")) ||
        (path.startsWith("rust/") && path.endsWith(".rs"))
    );
    const request = paths.map((path) => `${blobs.get(path) ?? ""}\n`).join("");
    const partial = hooks.readPromisor(git);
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

export interface RunCliHooks {
  readonly git: (args: ReadonlyArray<string>, trim?: boolean) => string;
  readonly writeStderr: (text: string) => void;
  readonly writeOutput: (out: string | undefined, payload: string) => void;
  readonly loadHeadTree: (fetchBlobs?: boolean) => SourceTree;
  readonly loadFormalSuites: () => ReadonlyArray<FormalSuite>;
  readonly closeFormalSuites: (input: {
    readonly suites: ReadonlyArray<FormalSuite>;
    readonly tree: SourceTree;
  }) => ReadonlyArray<FormalSuite>;
  readonly readProductionModules: (
    sources: ReadonlyArray<readonly [file: string, source: string]>
  ) => ReadonlyMap<string, ModuleImports>;
  readonly buildReverseImports: (input: {
    readonly tree: SourceTree;
    readonly modules: ReadonlyMap<string, ModuleImports>;
  }) => ReadonlyMap<string, ReadonlySet<string>>;
  readonly diffSpecsJson: (input: {
    readonly baseRaw: string;
    readonly headRaw: string;
  }) => { readonly affectedSuites: ReadonlyArray<string> } | undefined;
  readonly deriveRuntimeDependents: (input: {
    readonly tree: SourceTree;
    readonly suites: ReadonlyArray<FormalSuite>;
  }) => RuntimeDependents;
  readonly readSpecs: (filePath: string) => unknown;
  readonly twinInputsOf: (raw: unknown) => ReadonlySet<string>;
  readonly buildSelectOutput: (
    input: SelectPlan & {
      readonly suites: ReadonlyArray<FormalSuite>;
      readonly changed: ReadonlyArray<string>;
      readonly coreCandidates?: ReadonlyArray<string>;
      readonly leanModules?: ReadonlyArray<string>;
    }
  ) => SelectOutput;
  readonly canDiff: (event: string, mainPush: boolean, base: string) => boolean;
  readonly pushAnc: (
    event: string,
    base: string,
    git: (args: ReadonlyArray<string>, trim?: boolean) => string
  ) => void;
  readonly isDel: (field: string) => boolean;
  readonly selectClosed: (input: {
    readonly changed: ReadonlyArray<string>;
    readonly closed: ReadonlyArray<FormalSuite>;
    readonly context: ScopeContext;
  }) => {
    readonly plan: SelectPlan;
    readonly nextSuites: ReadonlyArray<FormalSuite> | undefined;
  };
}

export const runCliImpl = (
  env: Readonly<Record<string, string | undefined>>,
  hooks: RunCliHooks
): void => {
  const event = env["EVENT_NAME"] ?? "";
  const base = env["BASE"] ?? "";
  const mainPush = event === "push" && env["GITHUB_REF"] === "refs/heads/main";
  const canDiff = hooks.canDiff(event, mainPush, base);
  let suites = hooks.loadFormalSuites();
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
    const tree = hooks.loadHeadTree(canDiff);
    coreCandidates = coreMbtFiles(tree);
    leanModules = allLeanModules(tree);
    if (canDiff) {
      hooks.pushAnc(event, base, hooks.git);
      const mb =
        event === "push"
          ? base.toLowerCase()
          : hooks.git(["merge-base", base, "HEAD"]);
      const sidecars = [...tree.files].some((f) =>
        f.toLowerCase().endsWith(".spec.json")
      );
      if (mb.length > 0 && !sidecars) {
        const diff = hooks
          .git(
            ["diff", "--name-status", "--no-renames", "-z", mb, "HEAD"],
            false
          )
          .split("\0")
          .filter((f) => f.length > 0);
        if (
          diff.some((field, index) => index % 2 === 0 && hooks.isDel(field))
        )
          throw new Error("deletion or rename");
        changed = diff.filter((_, index) => index % 2 === 1);
        const closed = hooks.closeFormalSuites({ suites, tree });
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
            dependents = hooks.buildReverseImports({
              tree,
              modules: hooks.readProductionModules(allPkgSources),
            });
        } catch (cause) {
          hooks.writeStderr(`reverse closure fallback: ${String(cause)}\n`);
        }
        let specsAffected: ReadonlyArray<string> | undefined;
        if (changed.includes("specs.json")) {
          try {
            const baseRaw = hooks.git(["show", `${mb}:specs.json`], false);
            const headRaw = tree.read("specs.json");
            specsAffected = hooks.diffSpecsJson({
              baseRaw,
              headRaw,
            })?.affectedSuites;
          } catch (cause) {
            hooks.writeStderr(`specs diff fallback: ${String(cause)}\n`);
          }
        }
        const runtimeDependents = hooks.deriveRuntimeDependents({
          tree,
          suites: closed,
        });
        const selected = hooks.selectClosed({
          changed,
          closed,
          context: {
            twinInputs: hooks.twinInputsOf(hooks.readSpecs("specs.json")),
            tree,
            suites: closed,
            runtimeDependents,
            coreCandidates,
            leanModules,
            ...(dependents === undefined ? {} : { dependents }),
            ...(specsAffected === undefined ? {} : { specsAffected }),
          },
        });
        plan = selected.plan;
        if (selected.nextSuites !== undefined) suites = selected.nextSuites;
      }
    }
  } catch (cause) {
    hooks.writeStderr(`selecting every shard: ${String(cause)}\n`);
    plan = fullRun(cause);
  }
  const { payload, summary } = hooks.buildSelectOutput({
    ...plan,
    suites,
    changed,
    ...(coreCandidates === undefined ? {} : { coreCandidates }),
    ...(leanModules === undefined ? {} : { leanModules }),
  });
  hooks.writeStderr(`${JSON.stringify(summary)}\n`);
  hooks.writeOutput(env["GITHUB_OUTPUT"], payload);
};
