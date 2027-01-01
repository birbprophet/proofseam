import { execFileSync } from "node:child_process";
import { readFileSync, realpathSync } from "node:fs";
import { stripTypeScriptTypes } from "node:module";
import { posix, resolve } from "node:path";
import { fileURLToPath } from "node:url";
import * as vm from "node:vm";

import { type FormalSuite, isRecord, parseStrictJson } from "./specs.ts";
import {
  CLI_VERIFIER_SUITES,
  CODE_FILE,
  MAX_BUFFER,
  OPS_VERIFIER_SUITES,
  PKG_CODE,
  PROOF_SOURCE,
} from "./weights.ts";

const FOLLOWED_FILE = /\.(?:[cm]?[jt]sx?|json)$/u;
const TYPESCRIPT_FILE = /\.(?:[cm]?ts|tsx)$/u;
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
const PACKAGE_IMPORT =
  /^(?:(?:node|bun):)?(?:@[\w.~-]+\/)?[\w~-][\w.~-]*(?:\/(?!\.{1,2}(?:\/|$))[\w.+-]+)*$/u;
const PRODUCTION_SOURCE =
  /^packages\/(?!ops\/)[^/]+\/src\/(?!.*\.(?:test|fake)\.)/u;
export const PARSE_MODULES = "--parse-modules";
const GAPS: ReadonlyArray<RegExp> = [
  /\s+/uy,
  /\/\/[^\r\n\u2028\u2029]*/uy,
  /\/\*[\s\S]*?\*\//uy,
];
const QUOTED = /"(?:[^"\\\r\n]|\\[\s\S])*"|'(?:[^'\\\r\n]|\\[\s\S])*'/uy;
const PLAIN_TEMPLATE = /`[^`\\$]*`/uy;
const NAME = /(?:[\p{ID_Continue}$\u200c\u200d]|\\u)+/uy;

interface ModuleImports {
  readonly error: string;
  readonly specifiers: ReadonlyArray<string>;
}

const textAt = (pattern: RegExp, source: string, at: number): string => {
  pattern.lastIndex = at;
  return pattern.exec(source)?.[0] ?? "";
};

const skipGaps = (source: string, start: number): number => {
  let at = start;
  for (;;) {
    const from = at;
    for (const gap of GAPS) at += textAt(gap, source, at).length;
    if (at === from) return at;
  }
};

const decodeQuoted = (quoted: string): string => {
  const [request] = new vm.SourceTextModule(`import ${quoted}`).moduleRequests;
  if (request === undefined) throw new Error("unreadable module specifier");
  return request.specifier;
};

const callSpecifier = (source: string, open: number): string => {
  if (source[open] !== "(")
    throw new Error(`unsupported module loader at ${open}`);
  const at = skipGaps(source, open + 1);
  const quoted = textAt(QUOTED, source, at);
  const literal = quoted || textAt(PLAIN_TEMPLATE, source, at);
  const next = source[skipGaps(source, at + literal.length)] ?? "";
  if (literal === "" || !/[),]/u.test(next))
    throw new Error(`unsupported import call at ${open}`);
  return quoted === "" ? literal.slice(1, -1) : decodeQuoted(quoted);
};

const erasedSpecifier = (source: string, start: number): string | undefined => {
  let at = skipGaps(source, start);
  if (source[at] === "(") return callSpecifier(source, at);
  let previous = "from";
  for (;;) {
    const quoted = textAt(QUOTED, source, at);
    if (quoted !== "" && previous === "from") return decodeQuoted(quoted);
    const token =
      quoted || textAt(NAME, source, at) || textAt(/[{},*]/uy, source, at);
    if (previous === "}" && token !== "from" && token !== ",") return undefined;
    if (token === "") throw new Error(`unsupported type import at ${start}`);
    previous = token;
    at = skipGaps(source, at + token.length);
  }
};

const isErasedExportList = (source: string, start: number): boolean => {
  const at = skipGaps(source, start);
  const type = textAt(NAME, source, at) === "type" ? "type".length : 0;
  return /[{*]/u.test(source[skipGaps(source, at + type)] ?? "");
};

const parsesAsModule = (source: string): boolean => {
  try {
    return new vm.SourceTextModule(source).status === "unlinked";
  } catch {
    return false;
  }
};

const skipBackGaps = (source: string, index: number): number => {
  let at = index - 1;
  while (at >= 0 && /\s/u.test(source[at] ?? "")) at -= 1;
  return at;
};

const isPropertyKey = (code: string, index: number, open: number): boolean => {
  if (code[open] !== ":") return false;
  const prev = code[skipBackGaps(code, index)] ?? "";
  return prev === "{" || prev === ",";
};

const hasLocalRequireBinding = (code: string): boolean =>
  /(?:^|[;{}])\s*(?:const|let|var)\s+require\s*=\s*(?!require\b|createRequire\b|module\b)/mu.test(
    code
  );

const isExternalPackageSpecifier = (specifier: string): boolean =>
  PACKAGE_IMPORT.test(specifier) &&
  !/^@proofseam(?:\/|$)/u.test(specifier) &&
  !/^(?:node:)?module(?:\/|$)/u.test(specifier);

const isUnmaskedToken = (code: string, index: number, end: number): boolean =>
  !parsesAsModule(`${code.slice(0, index)}1 1${code.slice(end)}`);

const matchToken = (
  code: string,
  start: number,
  token: string
): number | undefined => {
  const at = skipGaps(code, start);
  if (!code.startsWith(token, at)) return undefined;
  const end = at + token.length;
  if (/^\w+$/u.test(token) && /[\p{ID_Continue}$]/u.test(code[end] ?? ""))
    return undefined;
  return end;
};

const matchImportMetaUrlCall = (
  code: string,
  open: number
): number | undefined => {
  if (code[open] !== "(") return undefined;
  let at: number | undefined = open + 1;
  for (const token of ["import", ".", "meta", ".", "url", ")"]) {
    at = matchToken(code, at, token);
    if (at === undefined) return undefined;
  }
  return at;
};

const isUnaliasedModuleCreateRequireImport = (
  code: string,
  index: number,
  end: number
): boolean => {
  const after = skipGaps(code, end);
  if (code[after] !== "," && code[after] !== "}") return false;
  const before = skipBackGaps(code, index);
  if (code[before] !== "{" && code[before] !== ",") return false;
  let back = before;
  while (back >= 0 && code[back] !== "{") {
    const ch = code[back] ?? "";
    if (ch === "," || /[\p{ID_Continue}$]/u.test(ch)) {
      back = skipBackGaps(code, back);
      continue;
    }
    if (ch === '"' || ch === "'") {
      const quote = ch;
      back -= 1;
      while (back >= 0 && code[back] !== quote) {
        if (code[back - 1] === "\\") back -= 2;
        else back -= 1;
      }
      if (back < 0) return false;
      back = skipBackGaps(code, back);
      continue;
    }
    return false;
  }
  if (back < 0 || code[back] !== "{") return false;
  const beforeBrace = skipBackGaps(code, back);
  const importStart = beforeBrace - "import".length + 1;
  if (
    importStart < 0 ||
    !code.startsWith("import", importStart) ||
    /[\p{ID_Continue}$]/u.test(code[importStart - 1] ?? "")
  )
    return false;
  const prevBeforeImport = skipBackGaps(code, importStart);
  if (prevBeforeImport >= 0 && code[prevBeforeImport] === ".") return false;
  let fwd = after;
  while (fwd < code.length && code[fwd] !== "}") {
    const tok =
      textAt(QUOTED, code, fwd) ||
      textAt(NAME, code, fwd) ||
      textAt(/,/uy, code, fwd);
    if (tok === "") return false;
    fwd = skipGaps(code, fwd + tok.length);
  }
  if (code[fwd] !== "}") return false;
  const fromAt = matchToken(code, fwd + 1, "from");
  if (fromAt === undefined) return false;
  const specAt = skipGaps(code, fromAt);
  const quoted = textAt(QUOTED, code, specAt);
  if (quoted === "") return false;
  const spec = decodeQuoted(quoted);
  return spec === "node:module" || spec === "module";
};

const matchConstBindingBefore = (
  code: string,
  index: number
): { readonly name: string; readonly nameStart: number } | undefined => {
  const eq = skipBackGaps(code, index);
  if (eq < 0 || code[eq] !== "=") return undefined;
  const beforeEq = code[eq - 1] ?? "";
  if (
    beforeEq === "=" ||
    beforeEq === "!" ||
    beforeEq === "<" ||
    beforeEq === ">"
  )
    return undefined;
  const nameEnd = skipBackGaps(code, eq) + 1;
  if (nameEnd <= 0) return undefined;
  let nameStart = nameEnd;
  while (nameStart > 0 && /[\p{ID_Continue}$]/u.test(code[nameStart - 1] ?? ""))
    nameStart -= 1;
  const name = code.slice(nameStart, nameEnd);
  if (
    !/^[A-Za-z_$][A-Za-z0-9_$]*$/u.test(name) ||
    name === "require" ||
    name === "createRequire" ||
    name === "import" ||
    name === "export"
  )
    return undefined;
  const constEnd = skipBackGaps(code, nameStart) + 1;
  const constStart = constEnd - "const".length;
  if (
    constStart < 0 ||
    !code.startsWith("const", constStart) ||
    /[\p{ID_Continue}$]/u.test(code[constStart - 1] ?? "")
  )
    return undefined;
  if (!parsesAsModule(`${code.slice(0, constStart)};${code.slice(constStart)}`))
    return undefined;
  return { name, nameStart };
};

const collectCreateRequireSpecifiers = (
  code: string
): ReadonlyArray<string> => {
  let imported = false;
  const loaders = new Map<string, number>();
  const specifiers: Array<string> = [];
  for (const { 0: word, index } of code.matchAll(/\bcreateRequire\b/gu)) {
    const end = index + word.length;
    if (!isUnmaskedToken(code, index, end)) continue;
    if (isUnaliasedModuleCreateRequireImport(code, index, end)) {
      imported = true;
      continue;
    }
    if (code[skipBackGaps(code, index)] === ".")
      throw new Error(`unsupported module loader at ${index}`);
    const open = skipGaps(code, end);
    const afterCall = matchImportMetaUrlCall(code, open);
    if (afterCall === undefined)
      throw new Error(`unsupported module loader at ${open}`);
    const next = skipGaps(code, afterCall);
    if (code[next] === "(") {
      const spec = callSpecifier(code, next);
      if (!isExternalPackageSpecifier(spec))
        throw new Error(`unsupported module loader at ${next}`);
      specifiers.push(spec);
      continue;
    }
    if (code[next] === "." || code[next] === "?" || code[next] === "[")
      throw new Error(`unsupported module loader at ${next}`);
    const binding = matchConstBindingBefore(code, index);
    if (binding === undefined || loaders.has(binding.name))
      throw new Error(`unsupported module loader at ${index}`);
    loaders.set(binding.name, binding.nameStart);
  }
  if (!imported) throw new Error("unsupported module loader");
  for (const [name, declStart] of loaders) {
    const escaped = name.replaceAll("$", "\\$");
    const identPattern = new RegExp(
      `(?<![\\p{ID_Continue}$])${escaped}(?![\\p{ID_Continue}$])`,
      "gu"
    );
    for (const { index: pos } of code.matchAll(identPattern)) {
      if (pos === declStart) continue;
      if (!isUnmaskedToken(code, pos, pos + name.length)) continue;
      if (code[skipBackGaps(code, pos)] === ".")
        throw new Error(`unsupported module loader at ${pos}`);
      let open = skipGaps(code, pos + name.length);
      if (code.startsWith("?.", open)) open = skipGaps(code, open + 2);
      const spec = callSpecifier(code, open);
      if (!isExternalPackageSpecifier(spec))
        throw new Error(`unsupported module loader at ${open}`);
      specifiers.push(spec);
    }
  }
  return specifiers;
};

const erasedKeywordOffsets = (
  source: string,
  code: string
): ReadonlySet<number> => {
  const offsets = new Set<number>();
  let i = 0;
  while (i < source.length) {
    if (source[i] === code[i]) {
      i += 1;
      continue;
    }
    let j = i;
    let lastDiff = i;
    while (j < source.length) {
      if (source[j] !== code[j]) lastDiff = j;
      else if (!/\s/u.test(source[j] ?? "")) break;
      j += 1;
    }
    const spanEnd = lastDiff + 1;
    let at = i;
    const templateBraces: Array<number> = [];
    const scanTemplate = (start: number): number => {
      let pos = start;
      while (pos < spanEnd) {
        const ch = source[pos];
        if (ch === "\\") {
          pos += 2;
          continue;
        }
        if (ch === "`") return pos + 1;
        if (ch === "$" && source[pos + 1] === "{") {
          templateBraces.push(0);
          return pos + 2;
        }
        pos += 1;
      }
      throw new Error(`unterminated type template at ${start}`);
    };
    while (at < spanEnd) {
      const ch = source[at] ?? "";
      if (/\s/u.test(ch)) {
        at += 1;
        continue;
      }
      if (source.startsWith("//", at)) {
        at += 2;
        while (at < spanEnd && !/[\r\n\u2028\u2029]/u.test(source[at] ?? ""))
          at += 1;
        continue;
      }
      if (source.startsWith("/*", at)) {
        const close = source.indexOf("*/", at + 2);
        if (close < 0 || close + 2 > spanEnd)
          throw new Error(`unterminated type comment at ${at}`);
        at = close + 2;
        continue;
      }
      if (ch === '"' || ch === "'") {
        const quote = ch;
        let pos = at + 1;
        let closed = false;
        while (pos < spanEnd) {
          const c = source[pos];
          if (c === "\\") {
            pos += 2;
            continue;
          }
          if (c === quote) {
            pos += 1;
            closed = true;
            break;
          }
          if (c === "\r" || c === "\n") break;
          pos += 1;
        }
        if (!closed) throw new Error(`unterminated type string at ${at}`);
        at = pos;
        continue;
      }
      if (ch === "`") {
        at = scanTemplate(at + 1);
        continue;
      }
      if (templateBraces.length > 0) {
        const top = templateBraces.length - 1;
        if (ch === "{") {
          templateBraces[top] = (templateBraces[top] ?? 0) + 1;
          at += 1;
          continue;
        }
        if (ch === "}") {
          const depth = templateBraces[top] ?? 0;
          if (depth === 0) {
            templateBraces.pop();
            at = scanTemplate(at + 1);
          } else {
            templateBraces[top] = depth - 1;
            at += 1;
          }
          continue;
        }
      }
      const ident = textAt(NAME, source, at);
      if (ident !== "") {
        if (ident === "import" || ident === "export") offsets.add(at);
        at += ident.length;
        continue;
      }
      at += 1;
    }
    if (templateBraces.length > 0)
      throw new Error(`unterminated type template at ${i}`);
    i = spanEnd;
  }
  return offsets;
};

const findSpecifiers = (
  file: string,
  source: string,
  allowProdRequire = false
): ReadonlySet<string> => {
  const code = TYPESCRIPT_FILE.test(file)
    ? stripTypeScriptTypes(source)
    : source;
  if (code.length !== source.length)
    throw new Error("type stripping moved the source");
  for (const { 0: escape, 1: short, 2: long, index } of code.matchAll(
    /\\u(?:00([0-7][\da-f])|\{0*([0-7]?[\da-f])\})/giu
  )) {
    const hex = `\\x${(short ?? long ?? "").padStart(2, "0")}`;
    const end = index + escape.length;
    if (!parsesAsModule(`${code.slice(0, index)}${hex}${code.slice(end)}`))
      throw new Error(`unsupported escaped name at ${index}`);
  }
  const { moduleRequests } = new vm.SourceTextModule(code);
  const found = new Set(moduleRequests.map(({ specifier }) => specifier));
  const importsModule = [...found].some(
    (s) => s === "module" || s === "node:module"
  );
  const localRequire =
    allowProdRequire && !importsModule && hasLocalRequireBinding(code);
  let erasedKeywords: ReadonlySet<number> | undefined;
  let hasCreateRequire = false;
  for (const { 0: word, index } of source.matchAll(
    /\b(?:import|export|require|createRequire)\b/gu
  )) {
    const end = index + word.length;
    if (!code.startsWith(word, index)) {
      if (word === "require" || word === "createRequire") continue;
      erasedKeywords ??= erasedKeywordOffsets(source, code);
      if (!erasedKeywords.has(index)) continue;
      if (word === "export" && !isErasedExportList(source, end)) continue;
      const erased = erasedSpecifier(source, end);
      if (erased !== undefined) found.add(erased);
      continue;
    }
    if (word === "createRequire") {
      if (isUnmaskedToken(code, index, end)) hasCreateRequire = true;
      continue;
    }
    let open = skipGaps(code, end);
    if (word === "require" && code.startsWith("?.", open))
      open = skipGaps(code, open + 2);
    if (word === "export" || (word === "import" && code[open] !== "("))
      continue;
    if (
      allowProdRequire &&
      word === "require" &&
      (localRequire || isPropertyKey(code, index, open))
    )
      continue;
    const masked = `${code.slice(0, index)}1 1${code.slice(end)}`;
    if (!parsesAsModule(masked)) found.add(callSpecifier(code, open));
  }
  if (hasCreateRequire)
    for (const spec of collectCreateRequireSpecifiers(code)) found.add(spec);
  return found;
};

const parseTexts = (
  input: string,
  width: number
): ReadonlyArray<ReadonlyArray<string>> => {
  const rows = parseStrictJson(input);
  if (!Array.isArray(rows)) throw new Error("expected module rows");
  return rows.map((row: unknown) => {
    const texts: ReadonlyArray<unknown> = Array.isArray(row) ? row : [];
    const strings = texts.filter((text) => typeof text === "string");
    if (strings.length < width || strings.length !== texts.length)
      throw new Error("invalid module row");
    return strings;
  });
};

const parseModules = (input: string, allowProdRequire = false): string =>
  JSON.stringify(
    parseTexts(input, 2).map(([file = "", source = ""]) => {
      try {
        return [
          file,
          "",
          ...findSpecifiers(
            file,
            source,
            allowProdRequire && PRODUCTION_SOURCE.test(file)
          ),
        ];
      } catch (cause) {
        return [file, String(cause)];
      }
    })
  );

const runReadModules = (
  sources: ReadonlyArray<readonly [file: string, source: string]>,
  allowProdRequire: boolean
): ReadonlyMap<string, ModuleImports> => {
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
    parseTexts(output, 2).map(([file = "", error = "", ...specifiers]) => [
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
  const segments = path.split("/");
  const linked = segments.some((_, index) =>
    symlinks.has(segments.slice(0, index + 1).join("/"))
  );
  if (linked) throw new Error(`unsupported symbolic link: ${path}`);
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
      : SOURCE_ENDINGS.filter((ending) => {
          const [, kind] = /\.([cm]?)[jt]sx?$/u.exec(ending) ?? [];
          return kind === flavor;
        }).map((ending) => `${stem}${ending}`)),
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
  parseModules,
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
    parseModules(readFileSync(0, "utf8"), process.argv[3] === "--production")
  );
