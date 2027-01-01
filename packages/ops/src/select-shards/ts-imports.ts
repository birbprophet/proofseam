import { NAME, QUOTED, SOURCE_ENDINGS } from "./constants.ts";
import { isRecord, parseStrictJson, parseTexts } from "./json.ts";
import type { FormalSuite, ModuleImports, SourceTree } from "./types.ts";

export interface TsImportHooks {
  readonly skipGaps: (source: string, start: number) => number;
  readonly decodeQuoted: (quoted: string) => string;
  readonly callSpecifier: (source: string, open: number) => string;
  readonly parsesAsModule: (source: string) => boolean;
  readonly isExternalPackage: (specifier: string) => boolean;
  readonly stripIfTs: (file: string, source: string) => string;
  readonly onBadEscape: (index: number) => boolean;
  readonly initialFound: (code: string) => Set<string>;
  readonly isErasedExportList: (source: string, start: number) => boolean;
  readonly erasedSpecifier: (source: string, start: number) => string | undefined;
  readonly onErased: (found: Set<string>, erased: string | undefined) => void;
  readonly advanceRequireOpt: (
    word: string,
    code: string,
    open: number
  ) => number | undefined;
  readonly checkMaskedCall: (
    code: string,
    index: number,
    end: number,
    open: number,
    found: Set<string>
  ) => void;
}

export const textAt = (pattern: RegExp, source: string, at: number): string => {
  pattern.lastIndex = at;
  return pattern.exec(source)?.[0] ?? "";
};

export const skipBackGaps = (source: string, index: number): number => {
  let at = index - 1;
  while (at >= 0 && /\s/u.test(source[at] ?? "")) at -= 1;
  return at;
};

export const isPropertyKey = (
  code: string,
  index: number,
  open: number
): boolean => {
  if (code[open] !== ":") return false;
  const prev = code[skipBackGaps(code, index)] ?? "";
  return prev === "{" || prev === ",";
};

export const hasLocalRequireBinding = (code: string): boolean =>
  /(?:^|[;{}])\s*(?:const|let|var)\s+require\s*=\s*(?!require\b|createRequire\b|module\b)/mu.test(
    code
  );

export const matchToken = (
  code: string,
  start: number,
  token: string,
  skipGaps: (source: string, start: number) => number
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
  open: number,
  skipGaps: (source: string, start: number) => number
): number | undefined => {
  if (code[open] !== "(") return undefined;
  let at: number | undefined = open + 1;
  for (const token of ["import", ".", "meta", ".", "url", ")"]) {
    at = matchToken(code, at, token, skipGaps);
    if (at === undefined) return undefined;
  }
  return at;
};

const isUnaliasedModuleCreateRequireImport = (
  code: string,
  index: number,
  end: number,
  hooks: TsImportHooks
): boolean => {
  const after = hooks.skipGaps(code, end);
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
    fwd = hooks.skipGaps(code, fwd + tok.length);
  }
  if (code[fwd] !== "}") return false;
  const fromAt = matchToken(code, fwd + 1, "from", hooks.skipGaps);
  if (fromAt === undefined) return false;
  const specAt = hooks.skipGaps(code, fromAt);
  const quoted = textAt(QUOTED, code, specAt);
  if (quoted === "") return false;
  const spec = hooks.decodeQuoted(quoted);
  return spec === "node:module" || spec === "module";
};

const matchConstBindingBefore = (
  code: string,
  index: number,
  parsesAsModule: (source: string) => boolean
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

const isUnmaskedToken = (
  code: string,
  index: number,
  end: number,
  parsesAsModule: (source: string) => boolean
): boolean => !parsesAsModule(`${code.slice(0, index)}1 1${code.slice(end)}`);

const collectCreateRequireSpecifiers = (
  code: string,
  hooks: TsImportHooks
): ReadonlyArray<string> => {
  let imported = false;
  const loaders = new Map<string, number>();
  const specifiers: Array<string> = [];
  for (const { 0: word, index } of code.matchAll(/\bcreateRequire\b/gu)) {
    const end = index + word.length;
    if (!isUnmaskedToken(code, index, end, hooks.parsesAsModule)) continue;
    if (isUnaliasedModuleCreateRequireImport(code, index, end, hooks)) {
      imported = true;
      continue;
    }
    if (code[skipBackGaps(code, index)] === ".")
      throw new Error(`unsupported module loader at ${index}`);
    const open = hooks.skipGaps(code, end);
    const afterCall = matchImportMetaUrlCall(code, open, hooks.skipGaps);
    if (afterCall === undefined)
      throw new Error(`unsupported module loader at ${open}`);
    const next = hooks.skipGaps(code, afterCall);
    if (code[next] === "(") {
      const spec = hooks.callSpecifier(code, next);
      if (!hooks.isExternalPackage(spec))
        throw new Error(`unsupported module loader at ${next}`);
      specifiers.push(spec);
      continue;
    }
    if (code[next] === "." || code[next] === "?" || code[next] === "[")
      throw new Error(`unsupported module loader at ${next}`);
    const binding = matchConstBindingBefore(code, index, hooks.parsesAsModule);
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
      if (!isUnmaskedToken(code, pos, pos + name.length, hooks.parsesAsModule))
        continue;
      if (code[skipBackGaps(code, pos)] === ".")
        throw new Error(`unsupported module loader at ${pos}`);
      let open = hooks.skipGaps(code, pos + name.length);
      if (code.startsWith("?.", open)) open = hooks.skipGaps(code, open + 2);
      const spec = hooks.callSpecifier(code, open);
      if (!hooks.isExternalPackage(spec))
        throw new Error(`unsupported module loader at ${open}`);
      specifiers.push(spec);
    }
  }
  return specifiers;
};

export const erasedKeywordOffsets = (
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

export const findSpecifiersImpl = (
  file: string,
  source: string,
  allowProdRequire: boolean,
  hooks: TsImportHooks
): ReadonlySet<string> => {
  const code = hooks.stripIfTs(file, source);
  if (code.length !== source.length)
    throw new Error("type stripping moved the source");
  for (const { 0: escape, 1: short, 2: long, index } of code.matchAll(
    /\\u(?:00([0-7][\da-f])|\{0*([0-7]?[\da-f])\})/giu
  )) {
    const hex = `\\x${(short ?? long ?? "").padStart(2, "0")}`;
    const end = index + escape.length;
    if (!hooks.parsesAsModule(`${code.slice(0, index)}${hex}${code.slice(end)}`))
      if (hooks.onBadEscape(index)) continue;
  }
  const found = hooks.initialFound(code);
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
      if (word === "export" && !hooks.isErasedExportList(source, end)) continue;
      const erased = hooks.erasedSpecifier(source, end);
      hooks.onErased(found, erased);
      continue;
    }
    if (word === "createRequire") {
      if (isUnmaskedToken(code, index, end, hooks.parsesAsModule))
        hasCreateRequire = true;
      continue;
    }
    const open = hooks.advanceRequireOpt(word, code, hooks.skipGaps(code, end));
    if (open === undefined) continue;
    if (word === "export" || (word === "import" && code[open] !== "("))
      continue;
    if (
      allowProdRequire &&
      word === "require" &&
      (localRequire || isPropertyKey(code, index, open))
    )
      continue;
    hooks.checkMaskedCall(code, index, end, open, found);
  }
  if (hasCreateRequire)
    for (const spec of collectCreateRequireSpecifiers(code, hooks))
      found.add(spec);
  return found;
};

export const refuseSymlink = (
  path: string,
  symlinks: ReadonlySet<string>
): void => {
  const segments = path.split("/");
  const linked = segments.some((_, index) =>
    symlinks.has(segments.slice(0, index + 1).join("/"))
  );
  if (linked) throw new Error(`unsupported symbolic link: ${path}`);
};

export const readAliases = (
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

export const resolveAlias = (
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

export const expandCandidatePaths = (base: string): ReadonlyArray<string> => {
  const [, stem, flavor] = /^(.*)\.([cm]?)jsx?$/u.exec(base) ?? [];
  return [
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
};

export const buildImportsOf = (
  tree: SourceTree,
  modules: ReadonlyMap<string, ModuleImports>,
  requireParsedImports: (
    importer: string,
    modules: ReadonlyMap<string, ModuleImports>
  ) => ModuleImports,
  candidateTargets: (input: {
    readonly importer: string;
    readonly specifier: string;
    readonly aliases: ReadonlyArray<readonly [string, string]>;
    readonly tree: SourceTree;
  }) => ReadonlyArray<string>
): ((importer: string) => ReadonlyArray<string>) => {
  const aliases = readAliases(tree);
  const edges = new Map<string, ReadonlyArray<string>>();
  return (importer: string): ReadonlyArray<string> => {
    const known = edges.get(importer);
    if (known !== undefined) return known;
    const parsed = requireParsedImports(importer, modules);
    const targets = parsed.specifiers.flatMap((specifier) =>
      candidateTargets({ importer, specifier, aliases, tree })
    );
    edges.set(importer, targets);
    return targets;
  };
};

export const isExternalPackageSpecifier = (
  specifier: string,
  packageImport: RegExp
): boolean =>
  packageImport.test(specifier) &&
  !/^@proofseam(?:\/|$)/u.test(specifier) &&
  !/^(?:node:)?module(?:\/|$)/u.test(specifier);

export const parseModulesImpl = (
  input: string,
  allowProdRequire: boolean,
  prodSource: RegExp,
  hooks: TsImportHooks
): string =>
  JSON.stringify(
    parseTexts(input, 2).map(([file = "", source = ""]) => {
      try {
        return [
          file,
          "",
          ...findSpecifiersImpl(
            file,
            source,
            allowProdRequire && prodSource.test(file),
            hooks
          ),
        ];
      } catch (cause) {
        return [file, String(cause)];
      }
    })
  );

export const mapModuleOutput = (
  output: string
): ReadonlyMap<string, ModuleImports> =>
  new Map(
    parseTexts(output, 2).map(([file = "", error = "", ...specifiers]) => [
      file,
      { error, specifiers },
    ])
  );

export const suitesWithClosure = (
  suites: ReadonlyArray<FormalSuite>,
  closeOne: (suite: FormalSuite) => FormalSuite
): ReadonlyArray<FormalSuite> => suites.map(closeOne);
