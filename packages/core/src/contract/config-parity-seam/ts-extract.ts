import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";

import { type ExtractionError, lexOps } from "./lex-common.ts";
import { type ExtractedBinding, FORBIDDEN_KEYS } from "./schema.ts";
import {
  type AstNode,
  hasDynamicEvaluation,
  hasTopLevelObjectBinding,
  isRecordNode,
  TS_PARSER_OPTIONS,
  tsSafetyOps,
} from "./ts-safety.ts";
import {
  nodeStartOffset,
  type TsValueHooks,
  tsValuesOps,
} from "./ts-values.ts";

const { extFail } = lexOps;
const { hasUnsafeIdentifierReference, isDeeplyFrozenTsTableExpr } = tsSafetyOps;
const { parseTsEnumNode, parseTsValue } = tsValuesOps;

const extractTsExport = (
  source: string,
  selector: string,
  ordered: boolean,
  wireEnum: boolean,
  hooks: TsValueHooks & {
    readonly tsWireEnum: (
      program: ReturnType<typeof parse>["program"],
      selector: string
    ) => Result.Result<ExtractedBinding, ExtractionError>;
    readonly isNonConstDecl: (decl: AstNode) => boolean;
  }
): Result.Result<ExtractedBinding, ExtractionError> => {
  if (
    !/^[A-Za-z_$][A-Za-z0-9_$]*$/u.test(selector) ||
    FORBIDDEN_KEYS.has(selector)
  )
    return extFail(
      "invalid-selector",
      `Invalid TS export selector: ${selector}`
    );
  let ast: unknown;
  try {
    const parsed = parse(source, TS_PARSER_OPTIONS);
    if (wireEnum) return hooks.tsWireEnum(parsed.program, selector);
    ast = parsed;
  } catch (err) {
    return extFail(
      "unparseable-expression",
      `Failed to parse TypeScript source: ${err instanceof Error ? err.message : String(err)}`
    );
  }
  if (!isRecordNode(ast) || !isRecordNode(ast["program"]))
    return extFail("unparseable-expression", "Invalid TypeScript AST");
  const errors = ast["errors"];
  if (Arr.isArray(errors) && errors.length > 0)
    return extFail(
      "unparseable-expression",
      "TypeScript source contains syntax errors"
    );
  const program = ast["program"];
  const body = program["body"];
  if (!Arr.isArray(body))
    return extFail("unparseable-expression", "Invalid TypeScript program body");
  const dynamicEval = hasDynamicEvaluation(program);
  const allowObjectFreeze = !hasTopLevelObjectBinding(body) && !dynamicEval;

  const hits: Array<() => Result.Result<ExtractedBinding, ExtractionError>> =
    [];
  for (const stmt of body) {
    if (!isRecordNode(stmt) || stmt["type"] !== "ExportNamedDeclaration")
      continue;
    const decl = stmt["declaration"];
    if (isRecordNode(decl)) {
      if (decl["type"] === "VariableDeclaration") {
        const decls = decl["declarations"];
        if (!Arr.isArray(decls)) continue;
        for (const d of decls) {
          if (
            !isRecordNode(d) ||
            !isRecordNode(d["id"]) ||
            d["id"]["type"] !== "Identifier" ||
            d["id"]["name"] !== selector
          )
            continue;
          if (hooks.isNonConstDecl(decl)) {
            const declKind = decl["kind"];
            const kindText =
              typeof declKind === "string" ? declKind : typeof declKind;
            hits.push(() =>
              extFail(
                "unparseable-expression",
                `TS export ${selector} must be 'const', not '${kindText}'`
              )
            );
            continue;
          }
          if (decl["declare"] === true) {
            hits.push(() =>
              extFail(
                "unparseable-expression",
                `TS export ${selector} is ambient 'declare' with no value`
              )
            );
            continue;
          }
          const init = d["init"];
          const declaratorNode = d;
          const resolvedDeclId = `${selector}@${nodeStartOffset(declaratorNode)}`;
          hits.push(() => {
            const parsed = parseTsValue(
              init,
              ordered,
              allowObjectFreeze,
              hooks
            );
            if (Result.isFailure(parsed)) return Result.fail(parsed.failure);
            if (
              parsed.success.kind === "table" &&
              !isDeeplyFrozenTsTableExpr(init, allowObjectFreeze) &&
              (dynamicEval ||
                hasUnsafeIdentifierReference(program, selector, declaratorNode))
            ) {
              return extFail(
                "unparseable-expression",
                `TS table export ${selector} is unfrozen and may be mutated or referenced outside its declaration`
              );
            }
            return Result.succeed({ value: parsed.success, resolvedDeclId });
          });
        }
      } else if (
        decl["type"] === "TSEnumDeclaration" &&
        isRecordNode(decl["id"]) &&
        decl["id"]["type"] === "Identifier" &&
        decl["id"]["name"] === selector
      ) {
        if (decl["declare"] === true) {
          hits.push(() =>
            extFail(
              "unparseable-expression",
              `TS enum ${selector} is ambient 'declare' with no value`
            )
          );
          continue;
        }
        const enumNode = decl;
        const resolvedDeclId = `${selector}@${nodeStartOffset(enumNode)}`;
        hits.push(() => {
          const parsed = parseTsEnumNode(
            enumNode,
            selector,
            allowObjectFreeze,
            hooks.isUnsafeTsInt
          );
          if (Result.isFailure(parsed)) return Result.fail(parsed.failure);
          if (
            enumNode["const"] !== true &&
            (dynamicEval ||
              hasUnsafeIdentifierReference(program, selector, enumNode))
          ) {
            return extFail(
              "unparseable-expression",
              `TS enum export ${selector} may be mutated or referenced outside its declaration`
            );
          }
          return Result.succeed({ value: parsed.success, resolvedDeclId });
        });
      }
      continue;
    }
    const specifiers = stmt["specifiers"];
    if (Arr.isArray(specifiers)) {
      for (const spec of specifiers) {
        if (!isRecordNode(spec) || spec["type"] !== "ExportSpecifier") continue;
        const exported = spec["exported"];
        let name: unknown;
        if (isRecordNode(exported) && exported["type"] === "Identifier") {
          name = exported["name"];
        } else if (
          isRecordNode(exported) &&
          exported["type"] === "StringLiteral"
        ) {
          name = exported["value"];
        }
        if (name === selector) {
          hits.push(() =>
            extFail(
              "unparseable-expression",
              `TS export ${selector} is a re-export or indirect export specifier`
            )
          );
        }
      }
    }
  }

  if (hits.length === 0)
    return extFail("unresolved-symbol", `TS export not found: ${selector}`);
  if (hits.length > 1)
    return extFail(
      "ambiguous-definition",
      `TS export defined ${String(hits.length)} times: ${selector}`
    );
  const firstHit = hits[0];
  if (firstHit === undefined)
    return extFail("unresolved-symbol", `TS export not found: ${selector}`);
  return firstHit();
};

export const tsOps = {
  extractTsExport,
};
