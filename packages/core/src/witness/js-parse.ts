import { parse, type ParserOptions, type ParserPlugin } from "@babel/parser";
import * as A from "effect/Array";
import { dual } from "effect/Function";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import { OutsideProfileDiagnostic } from "../contract/index.ts";
import {
  asJsNode,
  classifyWithPreset,
  JS_AST_METADATA_KEYS,
  type JsNode,
  TS_JS_WALKER_PRESET,
  walkAst,
} from "./ast-walker.ts";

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
  readonly internalFailure?: true;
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

const isRec = (v: unknown): v is JsNode =>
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
const MODULE_WALKER_CLASSIFICATION = classifyWithPreset({
  extraProvenInert: ["Import"],
  handled: ["ImportExpression", "CallExpression"],
  preset: TS_JS_WALKER_PRESET,
});

const PROFILE_WALKER_CLASSIFICATION = classifyWithPreset({
  extraProvenInert: ["Import"],
  handled: [
    "CallExpression",
    "ImportExpression",
    "MemberExpression",
    "NewExpression",
    "UnaryExpression",
    "WithStatement",
  ],
  preset: TS_JS_WALKER_PRESET,
});

export const extractJsModule = (input: {
  readonly program: JsNode;
  readonly source: string;
}): JsModuleRecord => {
  const { program, source } = input;
  const body = arrayProp(program, "body");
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
    const walked = walkAst({
      adapter: TS_JS_WALKER_PRESET.adapter,
      classification: MODULE_WALKER_CLASSIFICATION,
      handlers: {
        CallExpression: (node) => {
          if (strProp(node["callee"], "type") === "Import")
            dynamicImports.push({ start: startProp(node) });
        },
        ImportExpression: (node) => {
          dynamicImports.push({ start: startProp(node) });
        },
      },
      root: program,
    });
    for (const u of walked.unhandled)
      dynamicImports.push({ start: u.start ?? 0 });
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
      return (cachedModule ??= extractJsModule({
        program: asJsNode({ ...program }),
        source,
      }));
    },
  });
};

const MAX_PARSE_NESTING_DEPTH = 1_024;

const assertParseNestingDepth = (root: JsProgram): void => {
  const stack: Array<readonly [JsNode, number]> = [[asJsNode(root), 0]];
  while (stack.length > 0) {
    const top = stack.pop();
    if (top === undefined) break;
    const [node, depth] = top;
    if (depth > MAX_PARSE_NESTING_DEPTH)
      throw new Error("Maximum syntax nesting depth exceeded");
    const isLeftChain =
      node["type"] === "BinaryExpression" ||
      node["type"] === "LogicalExpression";
    for (const key of Rec.keys(node)) {
      if (JS_AST_METADATA_KEYS.has(key)) continue;
      const val = node[key];
      const nextDepth = isLeftChain && key === "left" ? depth : depth + 1;
      if (A.isArray(val)) {
        for (const item of val)
          if (isRec(item) && typeof item["type"] === "string")
            stack.push([item, nextDepth]);
      } else if (isRec(val) && typeof val["type"] === "string") {
        stack.push([val, nextDepth]);
      }
    }
  }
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
    assertParseNestingDepth(parsed.program);
    result = makeParseResult(
      A.map(parsed.errors, toParseError),
      parsed.program,
      source
    );
  } catch (e) {
    const syntax =
      e instanceof SyntaxError &&
      "code" in e &&
      (e.code === "BABEL_PARSER_SYNTAX_ERROR" ||
        e.code === "BABEL_PARSER_SOURCETYPE_MODULE_REQUIRED") &&
      "reasonCode" in e &&
      typeof e.reasonCode === "string";
    result = Object.freeze({
      ...(syntax ? {} : { internalFailure: true as const }),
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
  if (asJsx.internalFailure) return asJsx;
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
    parsed.internalFailure ||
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
  switch (typeof node["type"] === "string" ? node["type"] : "") {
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

const reportProfileDiagnostic = (
  diagnostics: Array<OutsideProfileDiagnostic>,
  filePath: string,
  pos: unknown,
  construct: string,
  profileRow: string
): void => {
  const line = isRec(pos) && typeof pos["line"] === "number" ? pos["line"] : 1;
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

export const classifyTsProgram = (input: {
  readonly program: JsNode;
  readonly filePath: string;
}): ReadonlyArray<OutsideProfileDiagnostic> => {
  const { filePath, program } = input;
  const diagnostics: Array<OutsideProfileDiagnostic> = [];
  const report = (pos: unknown, construct: string, profileRow: string) =>
    reportProfileDiagnostic(diagnostics, filePath, pos, construct, profileRow);
  const startPosOf = (node: JsNode): unknown => {
    const loc = node["loc"];
    return isRec(loc) ? loc["start"] : undefined;
  };
  const checkBuiltin = (node: JsNode, target: unknown): void => {
    const name = builtinName(target);
    if (name === null) return;
    const row = builtinRows.get(name);
    if (row !== undefined) report(startPosOf(node), name, row);
  };
  const walked = walkAst({
    adapter: TS_JS_WALKER_PRESET.adapter,
    classification: PROFILE_WALKER_CLASSIFICATION,
    handlers: {
      CallExpression: (node) => {
        if (strProp(node["callee"], "type") === "Import")
          report(startPosOf(node), "import()", "typescript.modules");
        checkBuiltin(node, node["callee"]);
      },
      ImportExpression: (node) => {
        report(startPosOf(node), "import()", "typescript.modules");
      },
      MemberExpression: (node) => {
        checkBuiltin(node, node["object"]);
      },
      NewExpression: (node) => {
        checkBuiltin(node, node["callee"]);
      },
      UnaryExpression: (node) => {
        if (node["operator"] === "delete")
          report(startPosOf(node), "delete", "typescript.objects");
      },
      WithStatement: (node) => {
        report(startPosOf(node), "with", "typescript.scope");
      },
    },
    root: program,
  });
  for (const u of walked.unhandled) {
    diagnostics.push(
      OutsideProfileDiagnostic.make({
        file: filePath,
        line: u.line ?? 1,
        column: (u.column ?? 0) + 1,
        construct: `unhandled AST node (${u.kind})`,
        profileRow: "typescript.syntax",
      })
    );
  }
  return diagnostics;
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
    const report = (pos: unknown, construct: string, profileRow: string) =>
      reportProfileDiagnostic(
        diagnostics,
        filePath,
        pos,
        construct,
        profileRow
      );
    let parsed;
    try {
      parsed = parse(source, optionsFor(filePath));
      assertParseNestingDepth(parsed.program);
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
    diagnostics.push(
      ...classifyTsProgram({
        program: asJsNode({ ...parsed.program }),
        filePath,
      })
    );
    return diagnostics;
  }
);
