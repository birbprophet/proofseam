import { execFileSync } from "node:child_process";
import { readFileSync, realpathSync } from "node:fs";
import { posix, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import {
  importsParseOps,
  type ModuleImports,
  PACKAGE_IMPORT,
  PARSE_MODULES,
  PRODUCTION_SOURCE,
} from "./imports-parse.ts";
import { type FormalSuite, isRecord, parseStrictJson } from "./specs.ts";
import {
  CLI_VERIFIER_SUITES,
  CODE_FILE,
  MAX_BUFFER,
  OPS_VERIFIER_SUITES,
  PKG_CODE,
} from "./weights.ts";

export { PARSE_MODULES };

const FOLLOWED_FILE = /\.(?:[cm]?[jt]sx?|json)$/u;
const SOURCE_ENDINGS: ReadonlyArray<string> = [
  ".ts",
  ".tsx",
  ".d.ts",
  ".js",
  ".jsx",
  ".mts",
  ".d.mts",
  ".mjs",
  ".cts",
  ".d.cts",
  ".cjs",
  ".json",
];

const endingsForFlavor = (flavor: string): ReadonlyArray<string> =>
  SOURCE_ENDINGS.filter((ending) => {
    const [, kind] = /\.([cm]?)[jt]sx?$/u.exec(ending) ?? [];
    return kind === flavor;
  });

const FLAVOR_ENDINGS: Readonly<Record<string, ReadonlyArray<string>>> = {
  "": endingsForFlavor(""),
  c: endingsForFlavor("c"),
  m: endingsForFlavor("m"),
};

const runReadModules = (
  sources: ReadonlyArray<readonly [file: string, source: string]>,
  allowProdRequire: boolean
): ReadonlyMap<string, ModuleImports> => {
  if (sources.length === 0) return new Map();
  const output = execFileSync(
    process.execPath,
    [
      "--no-warnings",
      "--experimental-vm-modules",
      fileURLToPath(import.meta.url),
      PARSE_MODULES,
      ...(allowProdRequire ? ["--production"] : []),
    ],
    {
      encoding: "utf8",
      input: JSON.stringify(sources),
      maxBuffer: MAX_BUFFER,
      stdio: ["pipe", "pipe", "pipe"],
    }
  );
  return new Map(
    importsParseOps
      .parseTexts(output, 2)
      .map(([file = "", error = "", ...specifiers]) => [
        file,
        { error, specifiers },
      ])
  );
};

export const readModules = (
  sources: ReadonlyArray<readonly [file: string, source: string]>
): ReadonlyMap<string, ModuleImports> => runReadModules(sources, false);

export const readProductionModules = (
  sources: ReadonlyArray<readonly [file: string, source: string]>
): ReadonlyMap<string, ModuleImports> => runReadModules(sources, true);

export interface SourceTree {
  readonly files: ReadonlySet<string>;
  readonly symlinks: ReadonlySet<string>;
  readonly read: (path: string) => string;
}

const refuseSymlink = (path: string, symlinks: ReadonlySet<string>): void => {
  if (symlinks.size === 0) return;
  let at = path.indexOf("/");
  while (at >= 0) {
    if (symlinks.has(path.slice(0, at)))
      throw new Error(`unsupported symbolic link: ${path}`);
    at = path.indexOf("/", at + 1);
  }
  if (symlinks.has(path)) throw new Error(`unsupported symbolic link: ${path}`);
};

export const helperFiles = (
  tree: SourceTree
): ReadonlyArray<readonly [file: string, source: string]> =>
  [...tree.files]
    .filter((file) => CODE_FILE.test(file) && !PRODUCTION_SOURCE.test(file))
    .map((file) => [file, tree.read(file)]);

const readAliases = (
  tree: SourceTree
): ReadonlyArray<readonly [string, string]> => {
  const config = parseStrictJson(tree.read("tsconfig.json"));
  const options = isRecord(config) ? config["compilerOptions"] : undefined;
  const paths = isRecord(options) ? options["paths"] : undefined;
  if (!isRecord(paths)) throw new Error("tsconfig.json must declare paths");
  return Object.entries(paths).map(([alias, targets]) => {
    const target: unknown = Array.isArray(targets) ? targets[0] : undefined;
    if (
      !Array.isArray(targets) ||
      targets.length !== 1 ||
      typeof target !== "string" ||
      !target.startsWith("./") ||
      alias.split("*").length > 2 ||
      alias.split("*").length !== target.split("*").length
    )
      throw new Error(`unsupported tsconfig path: ${alias}`);
    return [alias, target.slice(2)] as const;
  });
};

const resolveAlias = (
  specifier: string,
  aliases: ReadonlyArray<readonly [string, string]>
): string | undefined => {
  const exact = aliases.find(([alias]) => alias === specifier);
  if (exact !== undefined) return exact[1];
  let best: { readonly size: number; readonly path: string } | undefined;
  for (const [alias, target] of aliases) {
    const [head = "", tail] = alias.split("*");
    if (
      tail !== undefined &&
      head.length > (best?.size ?? -1) &&
      specifier.length >= head.length + tail.length &&
      specifier.startsWith(head) &&
      specifier.endsWith(tail)
    )
      best = {
        size: head.length,
        path: target
          .split("*")
          .join(specifier.slice(head.length, specifier.length - tail.length)),
      };
  }
  return best?.path;
};

const candidateTargets = (input: {
  readonly importer: string;
  readonly specifier: string;
  readonly aliases: ReadonlyArray<readonly [string, string]>;
  readonly tree: SourceTree;
}): ReadonlyArray<string> => {
  const { importer, specifier, aliases, tree } = input;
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
  const base =
    aliased ??
    posix.join(posix.dirname(importer), specifier).replace(/\/$/u, "");
  if (files.has(`${base}/package.json`))
    throw new Error(`unsupported package import ${specifier} in ${importer}`);
  const [, stem, flavor] = /^(.*)\.([cm]?)jsx?$/u.exec(base) ?? [];
  const candidates = [
    base,
    `${base}/package.json`,
    base.replace(/\.([^./]+)$/u, ".d.$1.ts"),
    ...(stem === undefined
      ? []
      : (FLAVOR_ENDINGS[flavor ?? ""] ?? []).map(
          (ending) => `${stem}${ending}`
        )),
    ...SOURCE_ENDINGS.flatMap((ending) => [
      `${base}${ending}`,
      `${base}/index${ending}`,
    ]),
  ];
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

const requireParsedImports = (
  importer: string,
  modules: ReadonlyMap<string, ModuleImports>
): ModuleImports => {
  const parsed = modules.get(importer);
  if (parsed === undefined) throw new Error(`missing source file: ${importer}`);
  if (parsed.error !== "") throw new Error(`${importer}: ${parsed.error}`);
  return parsed;
};

export const closeFormalSuites = ({
  suites,
  tree,
  modules = readModules(helperFiles(tree)),
}: {
  readonly suites: ReadonlyArray<FormalSuite>;
  readonly tree: SourceTree;
  readonly modules?: ReadonlyMap<string, ModuleImports>;
}): ReadonlyArray<FormalSuite> => {
  const aliases = readAliases(tree);
  const edges = new Map<string, ReadonlyArray<string>>();
  const importsOf = (importer: string): ReadonlyArray<string> => {
    const known = edges.get(importer);
    if (known !== undefined) return known;
    const parsed = requireParsedImports(importer, modules);
    const targets = parsed.specifiers.flatMap((specifier) =>
      candidateTargets({ importer, specifier, aliases, tree })
    );
    edges.set(importer, targets);
    return targets;
  };
  return suites.map((suite) => {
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
  });
};

export const closeTriggers = ({
  triggers,
  suites,
}: {
  readonly triggers: ReadonlySet<string>;
  readonly suites: ReadonlyArray<FormalSuite>;
}): ReadonlySet<string> =>
  new Set([
    ...triggers,
    ...suites.flatMap(({ inputs, closure }) => [...(closure ?? inputs)]),
  ]);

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

export const buildReverseImports = ({
  tree,
  modules,
}: {
  readonly tree: SourceTree;
  readonly modules: ReadonlyMap<string, ModuleImports>;
}): ReadonlyMap<string, ReadonlySet<string>> => {
  const aliases = readAliases(tree);
  const reverse = new Map<string, Set<string>>();
  for (const importer of tree.files) {
    if (
      !CODE_FILE.test(importer) ||
      !PKG_CODE.test(importer) ||
      importer.startsWith("packages/ops/src/fixtures/")
    )
      continue;
    const parsed = requireParsedImports(importer, modules);
    for (const specifier of parsed.specifiers) {
      const targets = candidateTargets({ importer, specifier, aliases, tree });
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

const reverseClosureOf = (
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

export const importsOps = {
  parseModules: importsParseOps.parseModules,
  reverseClosureOf,
};

const isImportsMain = (): boolean => {
  const argv1 = process.argv[1];
  if (argv1 === undefined || argv1 === "") return false;
  try {
    return (
      realpathSync(resolve(argv1)) ===
      realpathSync(fileURLToPath(import.meta.url))
    );
  } catch {
    return false;
  }
};

if (isImportsMain() && process.argv[2] === PARSE_MODULES)
  process.stdout.write(
    importsParseOps.parseModules(
      readFileSync(0, "utf8"),
      process.argv[3] === "--production"
    )
  );
