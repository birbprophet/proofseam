import { parse, type ParserOptions, type ParserPlugin } from "@babel/parser";
import * as A from "effect/Array";
import * as R from "effect/Result";
import * as Str from "effect/String";

import {
  type CoverageDiscoveredExport,
  type CoverageExportKind,
  coverageSchemaOps,
  type LocatedExport,
} from "./schemas.ts";

const lineOf = (node: unknown): number => {
  if (!coverageSchemaOps.isRec(node)) return 1;
  const loc = node["loc"];
  if (!coverageSchemaOps.isRec(loc)) return 1;
  const start = loc["start"];
  if (!coverageSchemaOps.isRec(start)) return 1;
  const line = start["line"];
  return typeof line === "number" && Number.isInteger(line) && line >= 1
    ? line
    : 1;
};

const colOf = (node: unknown): number => {
  if (!coverageSchemaOps.isRec(node)) return 1;
  const loc = node["loc"];
  if (!coverageSchemaOps.isRec(loc)) return 1;
  const start = loc["start"];
  if (!coverageSchemaOps.isRec(start)) return 1;
  const column = start["column"];
  return typeof column === "number" && Number.isInteger(column) && column >= 0
    ? column + 1
    : 1;
};

const strField = (node: unknown, key: string): string | null => {
  if (!coverageSchemaOps.isRec(node)) return null;
  const val = node[key];
  return typeof val === "string" ? val : null;
};

const collectPatternBindings = (
  pattern: unknown,
  out: Array<{
    readonly name: string;
    readonly line: number;
    readonly col: number;
  }>
): void => {
  if (!coverageSchemaOps.isRec(pattern)) return;
  const type = strField(pattern, "type");
  if (type === "Identifier") {
    const name = strField(pattern, "name");
    if (name !== null)
      out.push({ name, line: lineOf(pattern), col: colOf(pattern) });
    return;
  }
  if (type === "AssignmentPattern") {
    collectPatternBindings(pattern["left"], out);
    return;
  }
  if (type === "RestElement") {
    collectPatternBindings(pattern["argument"], out);
    return;
  }
  if (type === "ArrayPattern") {
    const elems = pattern["elements"];
    if (A.isArray(elems)) {
      for (const el of elems) collectPatternBindings(el, out);
    }
    return;
  }
  if (type === "ObjectPattern") {
    const props = pattern["properties"];
    if (A.isArray(props)) {
      for (const prop of props) {
        if (!coverageSchemaOps.isRec(prop)) continue;
        const pType = strField(prop, "type");
        if (pType === "RestElement") {
          collectPatternBindings(prop["argument"], out);
        } else if (pType === "ObjectProperty") {
          collectPatternBindings(prop["value"], out);
        }
      }
    }
  }
};

const tsOptionsFor = (
  filename: string,
  decorators: ParserPlugin
): ParserOptions => {
  const lower = Str.toLowerCase(filename);
  const isTs = /\.[cm]?tsx?$/u.test(lower);
  const isJsx = Str.endsWith(".jsx")(lower) || Str.endsWith(".tsx")(lower);
  const isDts = /\.d\.[cm]?ts$/u.test(lower);
  const isCjs = Str.endsWith(".cjs")(lower) || Str.endsWith(".cts")(lower);
  const plugins: Array<ParserPlugin> = [decorators];
  if (isJsx) plugins.push("jsx");
  if (isTs) plugins.push(isDts ? ["typescript", { dts: true }] : "typescript");
  return {
    sourceType: isCjs ? "script" : "unambiguous",
    allowReturnOutsideFunction: false,
    allowAwaitOutsideFunction: false,
    errorRecovery: false,
    plugins,
  };
};

const parseBabelProgram = (
  filename: string,
  source: string
): R.Result<Record<string, unknown>, string> => {
  const tryParse = (decorators: ParserPlugin) =>
    R.try({
      try: (): unknown => parse(source, tsOptionsFor(filename, decorators)),
      catch: (e) => (e instanceof Error ? e.message : String(e)),
    });
  const first = tryParse("decorators-legacy");
  if (R.isSuccess(first) && coverageSchemaOps.isRec(first.success))
    return R.succeed(first.success);
  const second = tryParse("decorators");
  if (R.isSuccess(second) && coverageSchemaOps.isRec(second.success))
    return R.succeed(second.success);
  return R.fail(
    `Parse error in ${filename}: ${R.isFailure(first) ? first.failure : "unexpected AST root"}`
  );
};

const exportNameOf = (node: unknown): string | null => {
  if (!coverageSchemaOps.isRec(node)) return null;
  const type = strField(node, "type");
  if (type === "Identifier") return strField(node, "name");
  if (type === "StringLiteral") return strField(node, "value");
  return null;
};

const extractTsExports = (input: {
  readonly file: string;
  readonly source: string;
}): R.Result<ReadonlyArray<CoverageDiscoveredExport>, string> => {
  const file = coverageSchemaOps.normalizeRepoFile(input.file);
  const parsed = parseBabelProgram(file, input.source);
  if (R.isFailure(parsed)) return R.fail(parsed.failure);
  const program = parsed.success["program"];
  if (!coverageSchemaOps.isRec(program) || !A.isArray(program["body"]))
    return R.fail(`Parse error in ${file}: missing program body`);
  const found: Array<LocatedExport> = [];
  const push = (
    symbol: string,
    kind: CoverageExportKind,
    line: number,
    col: number
  ): void => {
    found.push({
      export: { file, symbol, kind, line, attributes: [] },
      col,
    });
  };
  const localTypeNames = new Set<string>();
  const localValueNames = new Set<string>();
  const recordDeclBindings = (
    decl: Record<string, unknown>,
    isAmbientOrType: boolean
  ): void => {
    const dType = strField(decl, "type");
    const target = (ambient: boolean) =>
      ambient ? localTypeNames : localValueNames;
    if (
      dType === "TSInterfaceDeclaration" ||
      dType === "TSTypeAliasDeclaration" ||
      dType === "TSDeclareFunction"
    ) {
      const name = exportNameOf(decl["id"]);
      if (name !== null) localTypeNames.add(name);
    } else if (
      dType === "FunctionDeclaration" ||
      dType === "ClassDeclaration" ||
      dType === "TSEnumDeclaration" ||
      dType === "TSModuleDeclaration"
    ) {
      const name = exportNameOf(decl["id"]);
      if (name !== null) target(isAmbientOrType).add(name);
    } else if (dType === "VariableDeclaration") {
      const decls = decl["declarations"];
      if (A.isArray(decls)) {
        const bindings: Array<{
          readonly name: string;
          readonly line: number;
          readonly col: number;
        }> = [];
        for (const d of decls) {
          if (coverageSchemaOps.isRec(d))
            collectPatternBindings(d["id"], bindings);
        }
        for (const b of bindings) target(isAmbientOrType).add(b.name);
      }
    } else if (dType === "TSImportEqualsDeclaration") {
      const name = exportNameOf(decl["id"]);
      const isType = isAmbientOrType || strField(decl, "importKind") === "type";
      if (name !== null) target(isType).add(name);
    }
  };
  for (const stmt of program["body"]) {
    if (!coverageSchemaOps.isRec(stmt)) continue;
    const type = strField(stmt, "type");
    if (type === "ImportDeclaration") {
      const importIsType = strField(stmt, "importKind") === "type";
      const specs = stmt["specifiers"];
      if (A.isArray(specs)) {
        for (const spec of specs) {
          if (!coverageSchemaOps.isRec(spec)) continue;
          const name = exportNameOf(spec["local"]);
          if (name === null) continue;
          const specIsType =
            importIsType || strField(spec, "importKind") === "type";
          (specIsType ? localTypeNames : localValueNames).add(name);
        }
      }
    } else if (type === "ExportNamedDeclaration") {
      const decl = stmt["declaration"];
      if (coverageSchemaOps.isRec(decl)) {
        recordDeclBindings(
          decl,
          strField(stmt, "exportKind") === "type" || decl["declare"] === true
        );
      }
    } else {
      recordDeclBindings(stmt, stmt["declare"] === true);
    }
  }
  for (const stmt of program["body"]) {
    if (!coverageSchemaOps.isRec(stmt)) continue;
    const type = strField(stmt, "type");
    if (type === "ExportNamedDeclaration") {
      const exportKind = strField(stmt, "exportKind");
      const hasSource = stmt["source"] !== null && stmt["source"] !== undefined;
      const decl = stmt["declaration"];
      if (coverageSchemaOps.isRec(decl)) {
        const dType = strField(decl, "type");
        const dLine = lineOf(decl);
        const dCol = colOf(decl);
        const isDeclType = exportKind === "type" || decl["declare"] === true;
        if (dType === "FunctionDeclaration" || dType === "TSDeclareFunction") {
          const name = exportNameOf(decl["id"]);
          if (name !== null)
            push(name, isDeclType ? "ts_type" : "ts_function", dLine, dCol);
        } else if (dType === "ClassDeclaration") {
          const name = exportNameOf(decl["id"]);
          if (name !== null)
            push(name, isDeclType ? "ts_type" : "ts_class", dLine, dCol);
        } else if (dType === "VariableDeclaration") {
          const decls = decl["declarations"];
          if (A.isArray(decls)) {
            const bindings: Array<{
              readonly name: string;
              readonly line: number;
              readonly col: number;
            }> = [];
            for (const d of decls) {
              if (coverageSchemaOps.isRec(d))
            collectPatternBindings(d["id"], bindings);
            }
            for (const b of bindings)
              push(b.name, isDeclType ? "ts_type" : "ts_const", b.line, b.col);
          }
        } else if (
          dType === "TSTypeAliasDeclaration" ||
          dType === "TSInterfaceDeclaration"
        ) {
          const name = exportNameOf(decl["id"]);
          if (name !== null) push(name, "ts_type", dLine, dCol);
        } else if (
          dType === "TSEnumDeclaration" ||
          dType === "TSModuleDeclaration"
        ) {
          const name = exportNameOf(decl["id"]);
          if (name !== null)
            push(name, isDeclType ? "ts_type" : "ts_const", dLine, dCol);
        } else if (dType === "TSImportEqualsDeclaration") {
          const name = exportNameOf(decl["id"]);
          const isImportType =
            isDeclType || strField(decl, "importKind") === "type";
          if (name !== null)
            push(name, isImportType ? "ts_type" : "ts_reexport", dLine, dCol);
        }
      }
      const specifiers = stmt["specifiers"];
      if (A.isArray(specifiers)) {
        for (const spec of specifiers) {
          if (!coverageSchemaOps.isRec(spec)) continue;
          const sType = strField(spec, "type");
          const specKind = strField(spec, "exportKind");
          const isType = exportKind === "type" || specKind === "type";
          if (sType === "ExportSpecifier") {
            const name = exportNameOf(spec["exported"]);
            const localName = exportNameOf(spec["local"]);
            const isLocalTypeOnly =
              !hasSource &&
              localName !== null &&
              localTypeNames.has(localName) &&
              !localValueNames.has(localName);
            if (name !== null)
              push(
                name,
                isType || isLocalTypeOnly ? "ts_type" : "ts_reexport",
                lineOf(spec),
                colOf(spec)
              );
          } else if (sType === "ExportNamespaceSpecifier") {
            const name = exportNameOf(spec["exported"]);
            if (name !== null)
              push(
                name,
                isType ? "ts_type" : "ts_reexport",
                lineOf(spec),
                colOf(spec)
              );
          } else if (sType === "ExportDefaultSpecifier") {
            const name = exportNameOf(spec["exported"]);
            if (name !== null)
              push(
                name,
                isType ? "ts_type" : "ts_default",
                lineOf(spec),
                colOf(spec)
              );
          }
        }
      }
    } else if (type === "ExportDefaultDeclaration") {
      const decl = stmt["declaration"];
      const dType = coverageSchemaOps.isRec(decl)
        ? strField(decl, "type")
        : null;
      const identName =
        dType === "Identifier" && coverageSchemaOps.isRec(decl)
          ? strField(decl, "name")
          : null;
      const name =
        identName ??
        exportNameOf(coverageSchemaOps.isRec(decl) ? decl["id"] : null) ??
        "default";
      const isTypeDefault =
        dType === "TSInterfaceDeclaration" ||
        (identName !== null &&
          localTypeNames.has(identName) &&
          !localValueNames.has(identName));
      push(
        name,
        isTypeDefault ? "ts_type" : "ts_default",
        lineOf(stmt),
        colOf(stmt)
      );
    } else if (type === "ExportAllDeclaration") {
      const isType = strField(stmt, "exportKind") === "type";
      const name = exportNameOf(stmt["exported"]) ?? "*";
      push(name, isType ? "ts_type" : "ts_reexport", lineOf(stmt), colOf(stmt));
    }
  }
  return R.succeed(coverageSchemaOps.dedupeExports(found));
};

export const coverageTsOps = {
  extractTsExports,
};
