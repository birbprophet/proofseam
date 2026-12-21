import { parse, type ParserOptions, type ParserPlugin } from "@babel/parser";
import * as A from "effect/Array";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

interface JsParseError {
  readonly message: string;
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
interface JsParseResult {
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
const walkAst = (
  node: unknown,
  visit: (v: Record<string, unknown>) => void
): void => {
  if (A.isArray(node)) {
    for (const c of node) walkAst(c, visit);
    return;
  }
  if (!isRec(node)) return;
  visit(node);
  for (const [k, v] of Rec.toEntries(node)) {
    if (k !== "loc") walkAst(v, visit);
  }
};

const buildModule = (body: ReadonlyArray<unknown>): JsModuleRecord => {
  const staticImports: Array<JsStaticImport> = [];
  const staticExports: Array<JsStaticExport> = [];
  const dynamicImports: Array<JsDynamicImport> = [];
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
  return { dynamicImports, staticImports, staticExports };
};

const optionsFor = (filename: string): ParserOptions => {
  const lower = Str.toLowerCase(filename);
  const isTs = /\.[cm]?tsx?$/u.test(lower);
  const isJsx = Str.endsWith(".jsx")(lower) || Str.endsWith(".tsx")(lower);
  const isDts = /\.d\.[cm]?ts$/u.test(lower);
  const isCjs = Str.endsWith(".cjs")(lower) || Str.endsWith(".cts")(lower);
  const plugins: Array<ParserPlugin> = ["estree", "decorators-legacy"];
  if (isJsx) plugins.push("jsx");
  if (isTs) plugins.push(isDts ? ["typescript", { dts: true }] : "typescript");
  return {
    sourceType: isCjs ? "commonjs" : "module",
    errorRecovery: true,
    createParenthesizedExpressions: true,
    attachComment: false,
    plugins,
  };
};

export const parseJsSync = (input: {
  readonly filename: string;
  readonly source: string;
}): JsParseResult => {
  try {
    const parsed = parse(input.source, optionsFor(input.filename));
    const program: JsProgram = { type: "Program", body: parsed.program.body };
    return {
      errors: A.map(parsed.errors, (e) => ({ message: e.message })),
      module: buildModule(program.body),
      program,
    };
  } catch (e) {
    return {
      errors: [{ message: e instanceof Error ? e.message : String(e) }],
      module: EMPTY_MODULE,
      program: EMPTY_PROGRAM,
    };
  }
};
