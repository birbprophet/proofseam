import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as Str from "effect/String";

import type { SeamRec } from "../../seam-value.ts";
import { tokenizeSpock } from "./spock-parse.ts";

const TS_PARSE_OPTS = {
  sourceType: "module" as const,
  plugins: ["typescript" as const, "jsx" as const],
  errorRecovery: false,
};

export const isRec = (v: unknown): v is SeamRec =>
  typeof v === "object" && v !== null && !Arr.isArray(v);

const extractCodeSymbols = (
  filePath: string,
  source: string
): R.Result<ReadonlySet<string>, string> => {
  const symbols = new Set<string>();
  const lower = Str.toLowerCase(filePath);
  if (
    Str.endsWith(".ts")(lower) ||
    Str.endsWith(".tsx")(lower) ||
    Str.endsWith(".mts")(lower) ||
    Str.endsWith(".js")(lower) ||
    Str.endsWith(".mjs")(lower)
  ) {
    const parsed = R.try({
      try: () => parse(source, TS_PARSE_OPTS),
      catch: (e) => (e instanceof Error ? e.message : String(e)),
    });
    if (R.isFailure(parsed)) return R.fail(parsed.failure);
    const collectDecl = (decl: unknown): void => {
      if (!isRec(decl)) return;
      const t = decl["type"];
      if (
        (t === "FunctionDeclaration" ||
          t === "ClassDeclaration" ||
          t === "TSTypeAliasDeclaration" ||
          t === "TSInterfaceDeclaration" ||
          t === "TSEnumDeclaration") &&
        isRec(decl["id"]) &&
        typeof decl["id"]["name"] === "string"
      ) {
        symbols.add(decl["id"]["name"]);
        return;
      }
      if (t === "VariableDeclaration" && Arr.isArray(decl["declarations"])) {
        for (const d of decl["declarations"]) {
          if (
            isRec(d) &&
            isRec(d["id"]) &&
            d["id"]["type"] === "Identifier" &&
            typeof d["id"]["name"] === "string"
          ) {
            symbols.add(d["id"]["name"]);
          }
        }
      }
    };
    const programBody: ReadonlyArray<unknown> = parsed.success.program.body;
    for (const stmt of programBody) {
      if (!isRec(stmt)) continue;
      if (stmt["type"] === "ExportNamedDeclaration") {
        collectDecl(stmt["declaration"]);
        if (Arr.isArray(stmt["specifiers"])) {
          for (const spec of stmt["specifiers"]) {
            if (
              isRec(spec) &&
              isRec(spec["exported"]) &&
              typeof spec["exported"]["name"] === "string"
            ) {
              symbols.add(spec["exported"]["name"]);
            }
          }
        }
      } else {
        collectDecl(stmt);
      }
    }
    return R.succeed(symbols);
  }
  const tokRes = tokenizeSpock(source);
  if (R.isFailure(tokRes)) return R.fail(tokRes.failure);
  const declKeywords = new Set([
    "fn",
    "struct",
    "enum",
    "const",
    "static",
    "trait",
    "type",
    "mod",
    "def",
    "theorem",
    "lemma",
    "structure",
    "inductive",
    "abbrev",
    "class",
  ]);
  const tokens = tokRes.success;
  for (let i = 0; i + 1 < tokens.length; i += 1) {
    const cur = tokens[i];
    const next = tokens[i + 1];
    if (
      cur?.kind === "ident" &&
      declKeywords.has(cur.text) &&
      next?.kind === "ident"
    ) {
      symbols.add(next.text);
    }
  }
  return R.succeed(symbols);
};

const calleeChain = (node: unknown): ReadonlyArray<string> | undefined => {
  if (!isRec(node)) return undefined;
  if (node["type"] === "Identifier" && typeof node["name"] === "string")
    return [node["name"]];
  if (
    node["type"] === "MemberExpression" &&
    node["computed"] !== true &&
    isRec(node["property"]) &&
    node["property"]["type"] === "Identifier" &&
    typeof node["property"]["name"] === "string"
  ) {
    const base = calleeChain(node["object"]);
    return base === undefined ? undefined : [...base, node["property"]["name"]];
  }
  if (node["type"] === "CallExpression") return calleeChain(node["callee"]);
  return undefined;
};

const staticStringArg = (arg: unknown): string | undefined => {
  if (!isRec(arg)) return undefined;
  if (arg["type"] === "StringLiteral" && typeof arg["value"] === "string")
    return arg["value"];
  if (
    arg["type"] === "TemplateLiteral" &&
    Arr.isArray(arg["expressions"]) &&
    arg["expressions"].length === 0 &&
    Arr.isArray(arg["quasis"]) &&
    arg["quasis"].length === 1
  ) {
    const q = arg["quasis"][0];
    if (
      isRec(q) &&
      isRec(q["value"]) &&
      typeof q["value"]["cooked"] === "string"
    )
      return q["value"]["cooked"];
  }
  return undefined;
};

const SKIP_MODIFIERS = new Set(["skip", "skipIf", "todo", "only"]);
const SKIP_CALLS = new Set(["xit", "xtest", "xdescribe", "fit", "ftest"]);
const TEST_ROOTS = new Set(["it", "test", "xit", "xtest", "fit", "ftest"]);
const DESCRIBE_ROOTS = new Set(["describe", "suite", "xdescribe"]);

interface TwinTestInspection {
  readonly matches: number;
  readonly skippedMatches: number;
}

const inspectTwinTestAst = (
  source: string,
  expectedTitle: string
): R.Result<TwinTestInspection, string> => {
  const parsed = R.try({
    try: () => parse(source, TS_PARSE_OPTS),
    catch: (e) => (e instanceof Error ? e.message : String(e)),
  });
  if (R.isFailure(parsed)) return R.fail(parsed.failure);
  let matches = 0;
  let skippedMatches = 0;
  const walk = (node: unknown, insideSkipped: boolean): void => {
    if (Arr.isArray(node)) {
      for (const item of node) walk(item, insideSkipped);
      return;
    }
    if (!isRec(node)) return;
    let nextSkipped = insideSkipped;
    if (node["type"] === "CallExpression") {
      const chain = calleeChain(node["callee"]);
      const args = Arr.isArray(node["arguments"]) ? node["arguments"] : [];
      if (chain !== undefined && chain.length > 0) {
        const root = chain[0] ?? "";
        const hasSkip =
          SKIP_CALLS.has(root) ||
          Arr.some(chain, (part) => SKIP_MODIFIERS.has(part));
        if (DESCRIBE_ROOTS.has(root) && hasSkip) nextSkipped = true;
        if (TEST_ROOTS.has(root)) {
          const title = staticStringArg(args[0]);
          if (title === expectedTitle) {
            matches += 1;
            if (insideSkipped || hasSkip) skippedMatches += 1;
          }
        }
      }
    }
    for (const key of Rec.keys(node)) {
      if (key === "loc" || key === "start" || key === "end") continue;
      walk(node[key], nextSkipped);
    }
  };
  walk(parsed.success.program, false);
  return R.succeed({ matches, skippedMatches });
};

export const twinCodeOps = {
  extractCodeSymbols,
  inspectTwinTestAst,
} as const;
