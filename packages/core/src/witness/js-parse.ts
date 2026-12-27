import { parse, type ParserOptions, type ParserPlugin } from "@babel/parser";
import * as A from "effect/Array";
import { dual } from "effect/Function";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import { OutsideProfileDiagnostic } from "../contract/index.ts";

interface JsParseError {
  readonly message: string;
  readonly pos?: number | undefined;
}
interface JsModuleRequest {
  readonly value: string;
}
interface JsModuleEntry {
  readonly isType: boolean;
}
interface JsStaticImport {
  readonly moduleRequest: JsModuleRequest;
  readonly entries: ReadonlyArray<JsModuleEntry>;
}
interface JsStaticExportEntry {
  readonly isType: boolean;
  readonly moduleRequest: JsModuleRequest | null;
}
interface JsStaticExport {
  readonly entries: ReadonlyArray<JsStaticExportEntry>;
}
interface JsDynamicImport {
  readonly start: number;
}
interface JsModuleRecord {
  readonly dynamicImports: ReadonlyArray<JsDynamicImport>;
  readonly staticImports: ReadonlyArray<JsStaticImport>;
  readonly staticExports: ReadonlyArray<JsStaticExport>;
}
interface JsProgram {
  readonly type: string;
  readonly body: ReadonlyArray<unknown>;
}
export interface JsParseResult {
  readonly errors: ReadonlyArray<JsParseError>;
  readonly module: JsModuleRecord;
  readonly program: JsProgram;
}

const EMPTY_MODULE: JsModuleRecord = {
  dynamicImports: [],
  staticImports: [],
  staticExports: [],
};
const EMPTY_PROGRAM: JsProgram = { type: "Program", body: [] };

const isRec = (v: unknown): v is Record<string, unknown> =>
  typeof v === "object" && v !== null && !A.isArray(v);
const strProp = (v: unknown, k: string): string | null => {
  if (!isRec(v)) return null;
  const x = v[k];
  return typeof x === "string" ? x : null;
};
const startProp = (v: unknown): number => {
  if (!isRec(v)) return 0;
  return typeof v["start"] === "number" ? v["start"] : 0;
};
const arrayProp = (v: unknown, k: string): ReadonlyArray<unknown> => {
  if (!isRec(v)) return [];
  const x = v[k];
  return A.isArray(x) ? x : [];
};
const literalString = (v: unknown): string | null => {
  if (!isRec(v) || v["type"] !== "Literal") return null;
  return typeof v["value"] === "string" ? v["value"] : null;
};
const isMetaKey = (k: string): boolean =>
  k === "loc" || k === "start" || k === "end" || k === "extra" || k === "raw";
const walkAst = (
  node: unknown,
  visit: (v: Record<string, unknown>) => void
): void => {
  if (A.isArray(node)) {
    for (let i = 0; i < node.length; i += 1) walkAst(node[i], visit);
    return;
  }
  if (!isRec(node)) return;
  visit(node);
  for (const k in node) {
    if (!isMetaKey(k) && Rec.has(node, k)) walkAst(node[k], visit);
  }
};

const buildModule = (
  body: ReadonlyArray<unknown>,
  source: string
): JsModuleRecord => {
  const staticImports: Array<JsStaticImport> = [];
  const staticExports: Array<JsStaticExport> = [];
  const dynamicImports: Array<JsDynamicImport> = [];
  const hasImport = Str.includes("import")(source);
  const hasExport = Str.includes("export")(source);
  if (!hasImport && !hasExport) return EMPTY_MODULE;
  for (const stmt of body) {
    const type = strProp(stmt, "type");
    if (type === "ImportDeclaration") {
      const value = literalString(isRec(stmt) ? stmt["source"] : null);
      if (value === null) continue;
      const declType = strProp(stmt, "importKind") === "type";
      staticImports.push({
        moduleRequest: { value },
        entries: A.map(arrayProp(stmt, "specifiers"), (s) => ({
          isType: declType || strProp(s, "importKind") === "type",
        })),
      });
    } else if (type === "ExportNamedDeclaration") {
      const value = literalString(isRec(stmt) ? stmt["source"] : null);
      const declType = strProp(stmt, "exportKind") === "type";
      const entries = A.map(arrayProp(stmt, "specifiers"), (s) => ({
        isType: declType || strProp(s, "exportKind") === "type",
        moduleRequest: value === null ? null : { value },
      }));
      if (value !== null || entries.length > 0) staticExports.push({ entries });
    } else if (type === "ExportAllDeclaration") {
      const value = literalString(isRec(stmt) ? stmt["source"] : null);
      if (value === null) continue;
      staticExports.push({
        entries: [
          {
            isType: strProp(stmt, "exportKind") === "type",
            moduleRequest: { value },
          },
        ],
      });
    }
  }
  if (hasImport && Str.includes("(")(source)) {
    walkAst(body, (node) => {
      const type = strProp(node, "type");
      if (type === "ImportExpression") {
        dynamicImports.push({ start: startProp(node) });
      } else if (
        type === "CallExpression" &&
        strProp(node["callee"], "type") === "Import"
      ) {
        dynamicImports.push({ start: startProp(node) });
      }
    });
  }
  return { dynamicImports, staticImports, staticExports };
};

interface ParseOrigin {
  readonly filename: string;
  readonly source: string;
  readonly modeKey: number;
  readonly jsxFallback: boolean;
  readonly program: JsProgram;
  readonly errors: ReadonlyArray<JsParseError>;
}

const PARSE_ORIGINS = new WeakMap<JsParseResult, ParseOrigin>();
const OPTIONS_CACHE = new Map<number, ParserOptions>();
const modeKeyFor = (filename: string): number => {
  const lower = Str.toLowerCase(filename);
  const isTs = /\.[cm]?tsx?$/u.test(lower);
  const isJsx = Str.endsWith(".jsx")(lower) || Str.endsWith(".tsx")(lower);
  const isDts = /\.d\.[cm]?ts$/u.test(lower);
  const isCjs = Str.endsWith(".cjs")(lower) || Str.endsWith(".cts")(lower);
  return (isTs ? 1 : 0) | (isJsx ? 2 : 0) | (isDts ? 4 : 0) | (isCjs ? 8 : 0);
};
const optionsFor = (filename: string): ParserOptions => {
  const lower = Str.toLowerCase(filename);
  const isTs = /\.[cm]?tsx?$/u.test(lower);
  const isJsx = Str.endsWith(".jsx")(lower) || Str.endsWith(".tsx")(lower);
  const isDts = /\.d\.[cm]?ts$/u.test(lower);
  const isCjs = Str.endsWith(".cjs")(lower) || Str.endsWith(".cts")(lower);
  const mask = modeKeyFor(filename);
  const cached = OPTIONS_CACHE.get(mask);
  if (cached !== undefined) return cached;
  const plugins: Array<ParserPlugin> = ["estree", "decorators-legacy"];
  if (isJsx) plugins.push("jsx");
  if (isTs) plugins.push(isDts ? ["typescript", { dts: true }] : "typescript");
  const built: ParserOptions = {
    sourceType: isCjs ? "commonjs" : "module",
    errorRecovery: true,
    createParenthesizedExpressions: true,
    attachComment: false,
    plugins,
  };
  OPTIONS_CACHE.set(mask, built);
  return built;
};

const toParseError = (e: unknown): JsParseError => {
  let message: string;
  if (e instanceof Error) message = e.message;
  else if (isRec(e) && typeof e["message"] === "string") message = e["message"];
  else message = String(e);
  const pos = isRec(e) && typeof e["pos"] === "number" ? e["pos"] : undefined;
  return pos === undefined ? { message } : { message, pos };
};

const makeParseResult = (
  errors: ReadonlyArray<JsParseError>,
  program: JsProgram,
  source: string
): JsParseResult => {
  let cachedModule: JsModuleRecord | undefined;
  const frozenErrors = Object.freeze(errors);
  return Object.freeze({
    errors: frozenErrors,
    program,
    get module(): JsModuleRecord {
      return (cachedModule ??= buildModule(program.body, source));
    },
  });
};

const parseJsInternal = (
  input: {
    readonly filename: string;
    readonly source: string;
  },
  originFilename?: string,
  jsxFallback = false
): JsParseResult => {
  const { filename, source } = input;
  const logicalFilename = originFilename ?? filename;
  let result: JsParseResult;
  try {
    const parsed = parse(source, optionsFor(filename));
    result = makeParseResult(
      A.map(parsed.errors, toParseError),
      parsed.program,
      source
    );
  } catch (e) {
    result = Object.freeze({
      errors: Object.freeze([toParseError(e)]),
      module: EMPTY_MODULE,
      program: EMPTY_PROGRAM,
    });
  }
  PARSE_ORIGINS.set(result, {
    filename: logicalFilename,
    source,
    modeKey: modeKeyFor(logicalFilename),
    jsxFallback,
    program: result.program,
    errors: result.errors,
  });
  return result;
};

const matchesOrigin = (input: {
  readonly filename: string;
  readonly source: string;
  readonly parsed: JsParseResult;
  readonly allowJsxFallback: boolean;
}): ParseOrigin | undefined => {
  const origin = PARSE_ORIGINS.get(input.parsed);
  if (
    origin === undefined ||
    origin.filename !== input.filename ||
    origin.source !== input.source ||
    origin.modeKey !== modeKeyFor(input.filename) ||
    input.parsed.program !== origin.program ||
    input.parsed.errors !== origin.errors
  )
    return undefined;
  if (
    origin.jsxFallback &&
    (!input.allowJsxFallback || !/\.js$/iu.test(input.filename))
  )
    return undefined;
  return origin;
};

export const parseJsSync = (input: {
  readonly filename: string;
  readonly source: string;
  readonly parsed?: JsParseResult | undefined;
}): JsParseResult => {
  const { filename, source, parsed } = input;
  if (
    parsed !== undefined &&
    matchesOrigin({
      filename,
      source,
      parsed,
      allowJsxFallback: false,
    }) !== undefined
  )
    return parsed;
  return parseJsInternal({ filename, source });
};

const JSX_FALLBACK_CACHE = new WeakMap<
  JsParseResult,
  {
    readonly filename: string;
    readonly source: string;
    readonly result: JsParseResult;
  }
>();

const parseJsxOrFallback = (
  filename: string,
  source: string,
  parsed: JsParseResult
): JsParseResult => {
  const asJsx = parseJsInternal(
    {
      filename: `${filename}x`,
      source,
    },
    filename,
    true
  );
  return asJsx.errors.length === 0 ? asJsx : parsed;
};

export const resolveJsxFallback = (input: {
  readonly filename: string;
  readonly source: string;
  readonly parsed: JsParseResult;
}): JsParseResult => {
  const { filename, source, parsed } = input;
  const origin = matchesOrigin({
    filename,
    source,
    parsed,
    allowJsxFallback: true,
  });
  if (origin === undefined) return parseSourceSync({ filename, source });
  if (
    parsed.errors.length === 0 ||
    origin.jsxFallback ||
    !/\.js$/iu.test(filename)
  )
    return parsed;
  const cached = JSX_FALLBACK_CACHE.get(parsed);
  if (
    cached !== undefined &&
    cached.filename === filename &&
    cached.source === source
  )
    return cached.result;
  const result = parseJsxOrFallback(filename, source, parsed);
  JSX_FALLBACK_CACHE.set(parsed, { filename, source, result });
  return result;
};

export const parseSourceSync = (input: {
  readonly filename: string;
  readonly source: string;
}): JsParseResult => {
  const { filename, source } = input;
  return resolveJsxFallback({
    filename,
    source,
    parsed: parseJsInternal({ filename, source }),
  });
};

const builtinRows = new Map([
  ["eval", "typescript.code"],
  ["Function", "typescript.code"],
  ["Proxy", "typescript.objects"],
  ["Reflect", "typescript.objects"],
]);
const builtinName = (node: unknown): string | null => {
  if (!isRec(node)) return null;
  switch (node["type"]) {
    case "Identifier":
      return strProp(node, "name");
    case "ParenthesizedExpression":
    case "TSAsExpression":
    case "TSNonNullExpression":
    case "ChainExpression":
      return builtinName(node["expression"]);
    case "SequenceExpression":
      return builtinName(arrayProp(node, "expressions").at(-1));
    case "MemberExpression": {
      const base = builtinName(node["object"]);
      if (base === "globalThis" || base === "window" || base === "self")
        return node["computed"] === true
          ? literalString(node["property"])
          : strProp(node["property"], "name");
      return null;
    }
    default:
      return null;
  }
};

export const classifyTsProfile: {
  (
    filePath: string
  ): (source: string) => ReadonlyArray<OutsideProfileDiagnostic>;
  (source: string, filePath: string): ReadonlyArray<OutsideProfileDiagnostic>;
} = dual(
  2,
  (
    source: string,
    filePath: string
  ): ReadonlyArray<OutsideProfileDiagnostic> => {
    const diagnostics: Array<OutsideProfileDiagnostic> = [];
    const report = (pos: unknown, construct: string, profileRow: string) => {
      const line =
        isRec(pos) && typeof pos["line"] === "number" ? pos["line"] : 1;
      const column =
        isRec(pos) && typeof pos["column"] === "number" ? pos["column"] + 1 : 1;
      diagnostics.push(
        OutsideProfileDiagnostic.make({
          file: filePath,
          line,
          column,
          construct,
          profileRow,
        })
      );
    };
    let parsed;
    try {
      parsed = parse(source, optionsFor(filePath));
    } catch (error) {
      report(
        isRec(error) ? error["loc"] : undefined,
        "syntax error",
        "typescript.syntax"
      );
      return diagnostics;
    }
    for (const error of parsed.errors)
      if (error.reasonCode !== "StrictWith")
        report(error.loc, "syntax error", "typescript.syntax");
    walkAst(parsed.program.body, (node) => {
      const loc = node["loc"];
      const pos = isRec(loc) ? loc["start"] : undefined;
      const type = node["type"];
      if (type === "WithStatement") report(pos, "with", "typescript.scope");
      if (type === "UnaryExpression" && node["operator"] === "delete")
        report(pos, "delete", "typescript.objects");
      if (
        type === "ImportExpression" ||
        (type === "CallExpression" &&
          strProp(node["callee"], "type") === "Import")
      )
        report(pos, "import()", "typescript.modules");
      if (
        type === "CallExpression" ||
        type === "NewExpression" ||
        type === "MemberExpression"
      ) {
        const name = builtinName(
          type === "MemberExpression" ? node["object"] : node["callee"]
        );
        if (name === null) return;
        const row = builtinRows.get(name);
        if (row !== undefined) report(pos, name, row);
      }
    });
    return diagnostics;
  }
);
