import { execFileSync } from "node:child_process";
import { appendFileSync } from "node:fs";

import {
  buildReverseImports,
  closeFormalSuites,
  closeTriggers,
  coreMbtFiles,
  helperFiles,
  readProductionModules,
  type SourceTree,
} from "./imports.ts";
import { buildSelectOutput } from "./matrix.ts";
import {
  type SelectPlan,
  selectPlan,
  fullRun,
  isSpecsManifestFile,
} from "./routing.ts";
import {
  allLeanModules,
  BUG_REPLAY_MANIFEST_PATH,
  CONTRACT_LOCK_PATH,
  deriveRuntimeDependents,
  TCB_MANIFEST_PATH,
} from "./runtime-and-packing.ts";
import {
  diffSpecsJson,
  loadFormalSuites,
  loadSpecsTriggers,
  readSpecs,
  resolveSpecsManifest,
  twinInputsOf,
} from "./specs.ts";
import { ALL_SHARDS, CODE_FILE, MAX_BUFFER, PKG_CODE } from "./weights.ts";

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
        const helperSources = helperFiles(tree);
        const pkgFiles = [...tree.files].filter(
          (file) =>
            CODE_FILE.test(file) &&
            PKG_CODE.test(file) &&
            !file.startsWith("packages/ops/src/fixtures/")
        );
        const seenSources = new Set(helperSources.map(([file]) => file));
        const combinedSources = [...helperSources];
        for (const file of pkgFiles)
          if (!seenSources.has(file))
            combinedSources.push([file, tree.read(file)]);
        const modules = readProductionModules(combinedSources);
        const closed = closeFormalSuites({ suites, tree, modules });
        let dependents: ReadonlyMap<string, ReadonlySet<string>> | undefined;
        try {
          if (pkgFiles.length > 0)
            dependents = buildReverseImports({ tree, modules });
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
