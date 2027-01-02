import { stripTypeScriptTypes } from "node:module";
import * as vm from "node:vm";

import { parseStrictJson } from "./specs.ts";

const TYPESCRIPT_FILE = /\.(?:[cm]?ts|tsx)$/u;
export const PACKAGE_IMPORT =
  /^(?:(?:node|bun):)?(?:@[\w.~-]+\/)?[\w~-][\w.~-]*(?:\/(?!\.{1,2}(?:\/|$))[\w.+-]+)*$/u;
export const PRODUCTION_SOURCE =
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

export interface ModuleImports {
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

const isPropertyKey = (code: string, index: number, open: number): boolean =>
  code[open] === ":" &&
  parsesAsModule(`${code.slice(0, index)}probe() {}, ${code.slice(index)}`);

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

interface TokenCandidate {
  readonly word: string;
  readonly index: number;
  readonly end: number;
  readonly open: number;
}

const maskRange = (
  code: string,
  candidates: ReadonlyArray<TokenCandidate>,
  from: number,
  to: number
): string => {
  let out = "";
  let cursor = 0;
  for (let i = from; i < to; i += 1) {
    const candidate = candidates[i];
    if (candidate === undefined) continue;
    out += `${code.slice(cursor, candidate.index)}1 1`;
    cursor = candidate.end;
  }
  return out + code.slice(cursor);
};

const collectLiveCandidates = (
  code: string,
  candidates: ReadonlyArray<TokenCandidate>
): ReadonlyArray<TokenCandidate> => {
  if (candidates.length <= 1) return candidates;
  const live: Array<TokenCandidate> = [];
  const probe = (from: number, to: number): void => {
    if (from >= to) return;
    if (parsesAsModule(maskRange(code, candidates, from, to))) return;
    if (to - from === 1) {
      const only = candidates[from];
      if (only !== undefined) live.push(only);
      return;
    }
    const mid = from + Math.floor((to - from) / 2);
    probe(from, mid);
    probe(mid, to);
  };
  probe(0, candidates.length);
  return live;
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
  const candidates: Array<TokenCandidate> = [];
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
      candidates.push({ word, index, end, open: end });
      continue;
    }
    let open = skipGaps(code, end);
    if (word === "require" && code.startsWith("?.", open))
      open = skipGaps(code, open + 2);
    if (word === "export" || (word === "import" && code[open] !== "("))
      continue;
    candidates.push({ word, index, end, open });
  }
  for (const { word, index, end, open } of collectLiveCandidates(
    code,
    candidates
  )) {
    if (word === "createRequire") {
      if (isUnmaskedToken(code, index, end)) hasCreateRequire = true;
      continue;
    }
    if (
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

export const importsParseOps = {
  parseModules,
  parseTexts,
};
