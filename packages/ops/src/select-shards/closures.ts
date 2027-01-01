import { posix } from "node:path";

import {
  CODE_FILE,
  NAME,
  PLAIN_TEMPLATE,
  QUOTED,
} from "./constants.ts";
import { expandCandidatePaths, textAt } from "./ts-imports.ts";
import type {
  AliasList,
  FormalSuite,
  ModuleImports,
  SourceTree,
} from "./types.ts";

export const rustTokens = (text: string, file: string): string => {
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

export const RUST_INCLUDE_PATTERN =
  /\binclude(_str|_bytes)?\s*!\s*\(\s*"([\w./-]+)"\s*,?\s*\)/gu;

export const stripRustKnownForms = (
  source: string,
  modPattern: RegExp
): string =>
  source
    .replace(RUST_INCLUDE_PATTERN, " ")
    .replace(modPattern, " ")
    .replace(/"[^"]*"/gu, " ")
    .replace(/\b(?:nested_)?mod\s+(?:r#)?\w+\s*\{/gu, "{")
    .replace(/\blet\s+path\s*=/gu, " ")
    .replace(/\bpath\b(?=\s*(?:[),.:{]|==|in\b))/gu, " ");

export const checkCargoWorkspace = (tree: SourceTree): void => {
  if (
    tree.files.has("rust/Cargo.toml") &&
    /\b(?:path|build)\b|\\/u.test(tree.read("rust/Cargo.toml"))
  )
    throw new Error("opaque Cargo workspace");
};

export const parseCargoPathDep = (
  tree: SourceTree,
  dir: string,
  file: string,
  line: string
): string => {
  const dep = /^[\w-]+\s*=\s*\{\s*path\s*=\s*"([\w./-]+)"\s*\}$/u.exec(
    line
  )?.[1];
  if (!dep || !tree.files.has(posix.join(dir, dep, "Cargo.toml")))
    throw new Error(`opaque Cargo path: ${file}`);
  return dep;
};

export const cargoRootsImpl = (
  tree: SourceTree,
  roots: ReadonlyArray<string>,
  checkRoot: (
    tree: SourceTree,
    dir: string,
    file: string,
    root: string,
    dirs: Set<string>
  ) => void
): ReadonlyArray<string> => {
  const dirs = new Set(roots);
  checkCargoWorkspace(tree);
  for (const root of dirs) {
    const dir = posix.dirname(root);
    const file = dir + "/Cargo.toml";
    checkRoot(tree, dir, file, root, dirs);
  }
  return [...dirs];
};

export const callSpecifierImpl = (
  source: string,
  open: number,
  skipGaps: (s: string, at: number) => number,
  decodeQuoted: (q: string) => string,
  isBadCall: (literal: string, next: string) => boolean
): string => {
  if (source[open] !== "(")
    throw new Error(`unsupported module loader at ${open}`);
  const at = skipGaps(source, open + 1);
  const quoted = textAt(QUOTED, source, at);
  const literal = quoted || textAt(PLAIN_TEMPLATE, source, at);
  const next = source[skipGaps(source, at + literal.length)] ?? "";
  if (isBadCall(literal, next))
    throw new Error(`unsupported import call at ${open}`);
  return quoted === "" ? literal.slice(1, -1) : decodeQuoted(quoted);
};

export const erasedSpecifierImpl = (
  source: string,
  start: number,
  skipGaps: (s: string, at: number) => number,
  callSpecifier: (s: string, open: number) => string,
  decodeQuoted: (q: string) => string,
  onEmptyToken: (token: string, start: number) => boolean
): string | undefined => {
  let at = skipGaps(source, start);
  if (source[at] === "(") return callSpecifier(source, at);
  let previous = "from";
  for (;;) {
    const quoted = textAt(QUOTED, source, at);
    if (quoted !== "" && previous === "from") return decodeQuoted(quoted);
    const token =
      quoted || textAt(NAME, source, at) || textAt(/[{},*]/uy, source, at);
    if (previous === "}" && token !== "from" && token !== ",") return undefined;
    if (onEmptyToken(token, start)) return undefined;
    previous = token;
    at = skipGaps(source, at + token.length);
  }
};

export const helperFilesImpl = (
  tree: SourceTree,
  prodSource: RegExp
): ReadonlyArray<readonly [file: string, source: string]> =>
  [...tree.files]
    .filter((file) => CODE_FILE.test(file) && !prodSource.test(file))
    .map((file) => [file, tree.read(file)]);

export interface RustClosureHooks {
  readonly cargoRoots: (
    tree: SourceTree,
    roots: ReadonlyArray<string>
  ) => ReadonlyArray<string>;
  readonly scanFile: (input: {
    readonly tree: SourceTree;
    readonly file: string;
    readonly dir: string;
    readonly found: Set<string>;
    readonly bases: ReadonlyMap<string, string | undefined>;
    readonly enqueue: (file: string, base?: string) => void;
    readonly resolveInput: (name: string) => string;
  }) => void;
}

export const rustTargetClosureImpl = (
  {
    tree,
    targetFile,
    crateSrcRoots = [],
  }: {
    readonly tree: SourceTree;
    readonly targetFile: string;
    readonly crateSrcRoots?: ReadonlyArray<string>;
  },
  hooks: RustClosureHooks
): ReadonlySet<string> => {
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
  const roots = hooks.cargoRoots(tree, crateSrcRoots);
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
    const dir = posix.dirname(file);
    const resolveInput = (name: string): string => {
      const path = posix.join(dir, name);
      if (!tree.files.has(path))
        throw new Error(`missing Rust input ${name} in ${file}`);
      return path;
    };
    found.add(file);
    hooks.scanFile({
      tree,
      file,
      dir,
      found,
      bases,
      enqueue,
      resolveInput,
    });
  }
  return found;
};

export const rustModHits = (
  tree: SourceTree,
  stem: string
): ReadonlyArray<string> =>
  [stem + ".rs", stem + "/mod.rs"].filter((path) => tree.files.has(path));

export const resolveBase = (
  aliased: string | undefined,
  importer: string,
  specifier: string
): string =>
  aliased ??
  posix.join(posix.dirname(importer), specifier).replace(/\/$/u, "");

export const candidateList = (
  aliased: string | undefined,
  importer: string,
  specifier: string,
  checkPkg: (base: string) => void
): ReadonlyArray<string> => {
  const base = resolveBase(aliased, importer, specifier);
  checkPkg(base);
  return expandCandidatePaths(base);
};

export const leanImportsImpl = (
  tree: SourceTree,
  file: string,
  parseLine: (line: string, file: string) => ReadonlyArray<string>
): ReadonlyArray<string> =>
  tree
    .read(file)
    .split("\n")
    .flatMap((line) => parseLine(line, file));

export const leanImportClosureImpl = (
  tree: SourceTree,
  rootFile: string,
  leanImports: (tree: SourceTree, file: string) => ReadonlyArray<string>,
  onMissingRoot: (rootFile: string, found: Set<string>) => Set<string>,
  onMissingDep: (dep: string, file: string) => boolean
): ReadonlySet<string> => {
  const found = new Set<string>();
  if (!tree.files.has(rootFile)) return onMissingRoot(rootFile, found);
  found.add(rootFile);
  for (const file of found) {
    for (const dep of leanImports(tree, file)) {
      const depFile = `lean/${dep.replaceAll(".", "/")}.lean`;
      if (!tree.files.has(depFile)) {
        if (onMissingDep(dep, file)) continue;
      }
      found.add(depFile);
    }
  }
  return found;
};

export const closeFormalSuitesImpl = (
  suites: ReadonlyArray<FormalSuite>,
  tree: SourceTree,
  modules: ReadonlyMap<string, ModuleImports>,
  requireParsedImports: (
    importer: string,
    modules: ReadonlyMap<string, ModuleImports>
  ) => ModuleImports,
  candidateTargets: (input: {
    readonly importer: string;
    readonly specifier: string;
    readonly aliases: AliasList;
    readonly tree: SourceTree;
  }) => ReadonlyArray<string>,
  readAliases: (tree: SourceTree) => AliasList,
  closeOne: (
    suite: FormalSuite,
    importsOf: (importer: string) => ReadonlyArray<string>
  ) => FormalSuite
): ReadonlyArray<FormalSuite> => {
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
  return suites.map((suite) => closeOne(suite, importsOf));
};
