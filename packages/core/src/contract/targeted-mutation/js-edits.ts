import { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  FLIP_OP,
  type JsAstNode,
  jsAstOps,
  type JsFnTarget,
  NESTED_JS_SCOPE_NODES,
  SKIP_JS_KEYS,
  SKIP_JS_TYPE_NODES,
} from "./js-ast.ts";
import { parseStructuredKillOutput } from "./kill-output.ts";
import { rustEditsOps } from "./rust-edits.ts";
import type { RustFnTarget, RustToken } from "./rust-lexer.ts";
import {
  type AppliedMutationResult,
  type FlipGuardMode,
  MAX_TARGETED_MUTATION_SOURCE_CHARS,
  type MutationKillObservation,
  type MutationKind,
  type MutationLanguage,
  type NormalizedNumeric,
  type ReplacementEdit,
  type ReplacementSpan,
  schemaOps,
  type TargetedMutationEntry,
  type TargetedMutationViolationCode,
} from "./schema.ts";

const collectJsGuardEdits = (
  source: string,
  body: JsAstNode,
  mode: FlipGuardMode
): ReadonlyArray<ReplacementEdit> => {
  const edits: Array<ReplacementEdit> = [];

  const isFlippableOp = (node: JsAstNode | undefined): boolean =>
    node !== undefined &&
    (node.type === "BinaryExpression" || node.type === "LogicalExpression") &&
    typeof node["operator"] === "string" &&
    FLIP_OP.has(node["operator"]);

  const negateEditFor = (testRaw: unknown): ReplacementEdit | undefined => {
    const test = jsAstOps.unwrapExpr(testRaw);
    if (test === undefined) return undefined;
    const span = jsAstOps.nodeSpan(jsAstOps.isJsNode(testRaw) ? testRaw : test);
    if (span === undefined) return undefined;
    if (test.type === "UnaryExpression" && test["operator"] === "!") {
      const arg = test["argument"];
      const argSpan = jsAstOps.isJsNode(arg)
        ? jsAstOps.nodeSpan(arg)
        : undefined;
      if (argSpan === undefined) return undefined;
      return { span, text: Str.slice(argSpan.start, argSpan.end)(source) };
    }
    const rawText = Str.slice(span.start, span.end)(source);
    return { span, text: `!(${rawText})` };
  };

  const walk = (node: unknown, parent: JsAstNode | undefined): void => {
    if (Arr.isArray(node)) {
      for (const c of node) walk(c, parent);
      return;
    }
    if (!jsAstOps.isJsNode(node)) return;
    if (NESTED_JS_SCOPE_NODES.has(node.type)) return;
    if (SKIP_JS_TYPE_NODES.has(node.type)) {
      if (node.type === "TSAsExpression") walk(node["expression"], node);
      return;
    }
    if (
      node.type === "IfStatement" ||
      node.type === "ConditionalExpression" ||
      node.type === "WhileStatement"
    ) {
      const testRaw = node["test"];
      const unwrapped = jsAstOps.unwrapExpr(testRaw);
      if (mode === "negate") {
        const edit = negateEditFor(testRaw);
        if (edit !== undefined) edits.push(edit);
      } else if (mode === "auto" && !isFlippableOp(unwrapped)) {
        const edit = negateEditFor(testRaw);
        if (edit !== undefined) edits.push(edit);
      }
    }
    if (
      mode !== "negate" &&
      (node.type === "BinaryExpression" || node.type === "LogicalExpression") &&
      typeof node["operator"] === "string"
    ) {
      const flipped = FLIP_OP.get(node["operator"]);
      const left = jsAstOps.isJsNode(node["left"])
        ? jsAstOps.nodeSpan(node["left"])
        : undefined;
      const right = jsAstOps.isJsNode(node["right"])
        ? jsAstOps.nodeSpan(node["right"])
        : undefined;
      if (flipped !== undefined && left !== undefined && right !== undefined) {
        const opSpan = jsAstOps.findOperatorSpan(
          source,
          left.end,
          right.start,
          node["operator"]
        );
        if (opSpan !== undefined) {
          const fullSpan = jsAstOps.nodeSpan(node);
          if (
            fullSpan !== undefined &&
            jsAstOps.needsFlipParens(parent, flipped)
          ) {
            const inner = `${Str.slice(fullSpan.start, opSpan.start)(source)}${flipped}${Str.slice(opSpan.end, fullSpan.end)(source)}`;
            edits.push({ span: fullSpan, text: `(${inner})` });
          } else {
            edits.push({ span: opSpan, text: flipped });
          }
        }
      }
    }
    for (const [k, v] of Rec.toEntries(node)) {
      if (SKIP_JS_KEYS.has(k)) continue;
      walk(v, node);
    }
  };

  walk(body, undefined);
  return Arr.sort(edits, jsAstOps.bySpanStart);
};

const collectJsNumericEdits = (
  source: string,
  body: JsAstNode,
  fromNorm: NormalizedNumeric,
  toRaw: string,
  language: "typescript" | "javascript",
  matchesFrom: (lit: NormalizedNumeric, from: NormalizedNumeric) => boolean
): ReadonlyArray<ReplacementEdit> => {
  const edits: Array<ReplacementEdit> = [];
  const toNegative = Str.startsWith("-")(toRaw);

  const walk = (node: unknown, parentType: string | undefined): void => {
    if (Arr.isArray(node)) {
      for (const c of node) walk(c, parentType);
      return;
    }
    if (!jsAstOps.isJsNode(node)) return;
    if (NESTED_JS_SCOPE_NODES.has(node.type)) return;
    if (SKIP_JS_TYPE_NODES.has(node.type)) {
      if (node.type === "TSAsExpression") walk(node["expression"], node.type);
      return;
    }
    if (
      (node.type === "ObjectProperty" ||
        node.type === "ClassProperty" ||
        node.type === "PropertyDefinition") &&
      node["computed"] !== true
    ) {
      walk(node["value"], node.type);
      return;
    }
    if (
      (node.type === "ObjectMethod" || node.type === "ClassMethod") &&
      node["computed"] !== true
    ) {
      walk(node["params"], node.type);
      walk(node["body"], node.type);
      return;
    }
    if (
      node.type === "UnaryExpression" &&
      node["operator"] === "-" &&
      node["prefix"] === true
    ) {
      const arg = node["argument"];
      if (
        jsAstOps.isJsNode(arg) &&
        (arg.type === "NumericLiteral" || arg.type === "BigIntLiteral")
      ) {
        const span = jsAstOps.nodeSpan(node);
        const rawText =
          span === undefined ? "" : Str.slice(span.start, span.end)(source);
        const litNorm = schemaOps.parseNormalizedNumeric(
          Str.replace(/\s+/gu, "")(rawText),
          language
        );
        if (
          span !== undefined &&
          litNorm !== undefined &&
          matchesFrom(litNorm, fromNorm)
        ) {
          edits.push({ span, text: toRaw });
        }
        return;
      }
    }
    if (node.type === "NumericLiteral" || node.type === "BigIntLiteral") {
      const span = jsAstOps.nodeSpan(node);
      const rawText =
        span === undefined ? "" : Str.slice(span.start, span.end)(source);
      const litNorm = schemaOps.parseNormalizedNumeric(rawText, language);
      if (
        span !== undefined &&
        litNorm !== undefined &&
        matchesFrom(litNorm, fromNorm)
      ) {
        const needsParens =
          toNegative &&
          (parentType === "BinaryExpression" ||
            parentType === "UnaryExpression");
        edits.push({ span, text: needsParens ? `(${toRaw})` : toRaw });
      }
      return;
    }
    for (const [k, v] of Rec.toEntries(node)) {
      if (SKIP_JS_KEYS.has(k)) continue;
      walk(v, node.type);
    }
  };

  walk(body, undefined);
  return Arr.sort(edits, jsAstOps.bySpanStart);
};

const applyFindReplace = (
  source: string,
  entry: Extract<TargetedMutationEntry, { readonly find: string }>,
  kind: MutationKind,
  declaredLang: MutationLanguage
): AppliedMutationResult => {
  if (entry.find === entry.replace)
    return schemaOps.makeFailedApply(
      entry,
      declaredLang,
      "noop-mutation",
      `findReplace mutation ${entry.id} changes nothing`
    );
  const idx = Str.indexOf(entry.find)(source);
  if (Option.isNone(idx))
    return schemaOps.makeFailedApply(
      entry,
      declaredLang,
      "target-missing",
      `Pattern not found in ${entry.file}`
    );
  const nextIdx = Str.indexOf(entry.find, idx.value + 1)(source);
  if (Option.isSome(nextIdx))
    return schemaOps.makeFailedApply(
      entry,
      declaredLang,
      "target-ambiguous",
      `Pattern matched multiple locations in ${entry.file}`
    );
  const span: ReplacementSpan = {
    start: idx.value,
    end: idx.value + entry.find.length,
  };
  return {
    id: entry.id,
    file: entry.file,
    kind,
    applied: true,
    language: declaredLang,
    mutatedSource: schemaOps.spliceSpan(source, span, entry.replace),
    replacementSpan: span,
  };
};

const validateJsProbeStmt = (
  stmt: unknown,
  isConciseArrow: boolean,
  entry: TargetedMutationEntry,
  lang: "typescript" | "javascript"
): AppliedMutationResult | undefined => {
  const s = jsAstOps.isJsNode(stmt) ? stmt : undefined;
  if (isConciseArrow) {
    const rawDecls =
      s !== undefined &&
      s["type"] === "VariableDeclaration" &&
      Arr.isArray(s["declarations"])
        ? s["declarations"]
        : [];
    const first = rawDecls[0];
    const firstInit = jsAstOps.isJsNode(first) ? first["init"] : undefined;
    if (
      rawDecls.length !== 1 ||
      !jsAstOps.isJsNode(firstInit) ||
      firstInit["type"] !== "ArrowFunctionExpression"
    )
      return schemaOps.makeFailedApply(
        entry,
        lang,
        "mutation-parse-error",
        `Replacement body for concise arrow ${entry.id} must be a single expression or block`
      );
  } else if (s?.["type"] !== "FunctionDeclaration") {
    return schemaOps.makeFailedApply(
      entry,
      lang,
      "mutation-parse-error",
      `Replacement body for ${entry.id} must be a single block`
    );
  }
  return undefined;
};

const finalizeJsMutation = (input: {
  readonly source: string;
  readonly entry: TargetedMutationEntry;
  readonly kind: MutationKind;
  readonly symbol: string;
  readonly lang: "typescript" | "javascript";
  readonly edit: ReplacementEdit;
  readonly programNode: JsAstNode;
  readonly targetBodyPath: ReadonlyArray<string | number> | undefined;
}): AppliedMutationResult => {
  const { source, entry, kind, symbol, lang, edit, programNode } = input;
  const mutatedSource = schemaOps.spliceSpan(source, edit.span, edit.text);
  if (mutatedSource === source)
    return schemaOps.makeFailedApply(
      entry,
      lang,
      "noop-mutation",
      `Mutation ${entry.id} produced no change`
    );
  let reparsed;
  try {
    reparsed = parse(mutatedSource, jsAstOps.jsParserOptions(entry.file, lang));
  } catch (err) {
    return schemaOps.makeFailedApply(
      entry,
      lang,
      "mutation-parse-error",
      `Mutated source for ${entry.id} failed to parse: ${err instanceof Error ? err.message : String(err)}`
    );
  }
  if (reparsed.errors.length > 0)
    return schemaOps.makeFailedApply(
      entry,
      lang,
      "mutation-parse-error",
      `Mutated source for ${entry.id} has syntax error: ${reparsed.errors[0]?.message ?? "parse error"}`
    );
  if (
    entry.kind === "mutateFnBody" &&
    input.targetBodyPath !== undefined &&
    !jsAstOps.astMatchesOutsidePath(
      programNode,
      reparsed.program,
      input.targetBodyPath
    )
  ) {
    return schemaOps.makeFailedApply(
      entry,
      lang,
      "mutation-parse-error",
      `Mutated body for ${entry.id} modified AST structure outside target function body`
    );
  }
  return {
    id: entry.id,
    file: entry.file,
    kind,
    symbol,
    applied: true,
    language: lang,
    mutatedSource,
    replacementSpan: edit.span,
  };
};

type AstEntry = Exclude<TargetedMutationEntry, { readonly find: string }>;

const validateApplyInput = (
  source: string,
  entry: TargetedMutationEntry
): Result.Result<
  {
    readonly entry: AstEntry;
    readonly kind: MutationKind;
    readonly lang: "typescript" | "javascript" | "rust";
    readonly symbol: string;
  },
  AppliedMutationResult
> => {
  const kind = schemaOps.entryKindOf(entry);
  const lang = schemaOps.resolveLanguage(entry.file, entry.language);
  const declaredLang: MutationLanguage = entry.language ?? lang ?? "auto";
  if (source.length > MAX_TARGETED_MUTATION_SOURCE_CHARS)
    return Result.fail(
      schemaOps.makeFailedApply(
        entry,
        declaredLang,
        "oversized-input",
        `Source ${entry.file} exceeds ${String(MAX_TARGETED_MUTATION_SOURCE_CHARS)} characters`
      )
    );
  if (entry.kind === undefined || entry.kind === "findReplace")
    return Result.fail(applyFindReplace(source, entry, kind, declaredLang));
  if (!("symbol" in entry))
    return Result.fail(
      schemaOps.makeFailedApply(
        entry,
        declaredLang,
        "invalid-input",
        `Missing target symbol on ${entry.id}`
      )
    );
  if (lang === undefined)
    return Result.fail(
      schemaOps.makeFailedApply(
        entry,
        declaredLang,
        "unsupported-language",
        `Unsupported source language for AST-safe mutation on ${entry.file}`
      )
    );
  return Result.succeed({ entry, kind, lang, symbol: entry.symbol });
};

const pickRustNumericEdit = (input: {
  readonly code: ReadonlyArray<RustToken>;
  readonly target: RustFnTarget;
  readonly entry: Extract<
    TargetedMutationEntry,
    { readonly kind: "replaceNumericLiteral" }
  >;
  readonly symbol: string;
  readonly fromNorm: NormalizedNumeric;
  readonly toNorm: NormalizedNumeric;
  readonly literalMatchesFrom: (
    lit: NormalizedNumeric,
    from: NormalizedNumeric
  ) => boolean;
  readonly select: (
    edits: ReadonlyArray<ReplacementEdit>,
    occurrence: number | undefined,
    label: string
  ) => Result.Result<
    ReplacementEdit,
    readonly [TargetedMutationViolationCode, string]
  >;
}): Result.Result<ReplacementEdit, AppliedMutationResult> => {
  const edits = rustEditsOps.collectRustNumericEdits(
    input.code,
    input.target,
    input.fromNorm,
    input.toNorm.raw,
    input.toNorm,
    input.literalMatchesFrom
  );
  const picked = input.select(
    edits,
    input.entry.occurrence,
    `numeric literal ${input.fromNorm.raw} in ${input.symbol}`
  );
  return Result.isFailure(picked)
    ? Result.fail(
        schemaOps.makeFailedApply(
          input.entry,
          "rust",
          picked.failure[0],
          picked.failure[1]
        )
      )
    : Result.succeed(picked.success);
};

const resolveJsTargetBody = (
  programNode: JsAstNode,
  matches: ReadonlyArray<JsFnTarget>,
  entry: TargetedMutationEntry,
  lang: "typescript" | "javascript",
  symbol: string
): Result.Result<
  {
    readonly target: JsFnTarget;
    readonly bodySpan: ReplacementSpan;
    readonly targetBodyPath: ReadonlyArray<string | number> | undefined;
  },
  AppliedMutationResult
> => {
  if (matches.length > 1)
    return Result.fail(
      schemaOps.makeFailedApply(
        entry,
        lang,
        "target-ambiguous",
        `Function symbol ${symbol} is ambiguous (${String(matches.length)} definitions) in ${entry.file}`
      )
    );
  const target = matches[0];
  if (target === undefined)
    return Result.fail(
      schemaOps.makeFailedApply(
        entry,
        lang,
        "target-missing",
        `Function symbol ${symbol} not found in ${entry.file}`
      )
    );
  const bodySpan = jsAstOps.nodeSpan(target.bodyNode);
  if (bodySpan === undefined)
    return Result.fail(
      schemaOps.makeFailedApply(
        entry,
        lang,
        "source-parse-error",
        `Missing AST span for body of ${symbol}`
      )
    );
  const targetBodyPath =
    entry.kind === "mutateFnBody"
      ? jsAstOps.findNodePath(programNode, target.bodyNode)
      : undefined;
  if (entry.kind === "mutateFnBody" && targetBodyPath === undefined)
    return Result.fail(
      schemaOps.makeFailedApply(
        entry,
        lang,
        "source-parse-error",
        `Unable to locate AST path for body of ${symbol}`
      )
    );
  return Result.succeed({ target, bodySpan, targetBodyPath });
};

const buildKillContext = (input: {
  readonly id: string;
  readonly expectedInvariantId?: string;
  readonly expectedErrorCode?: string;
  readonly observation: MutationKillObservation;
}) => {
  const parsed = parseStructuredKillOutput(input.observation.output ?? "");
  const observedInvSet = new Set<string>([
    ...parsed.invariantIds,
    ...(input.observation.observedInvariantIds ?? []),
  ]);
  const observedErrSet = new Set<string>([
    ...parsed.errorCodes,
    ...(input.observation.observedErrorCodes ?? []),
  ]);
  const meta = {
    id: input.id,
    ...(input.expectedInvariantId === undefined
      ? {}
      : { expectedInvariantId: input.expectedInvariantId }),
    ...(input.expectedErrorCode === undefined
      ? {}
      : { expectedErrorCode: input.expectedErrorCode }),
    observedInvariantIds: schemaOps.sortedUnique(observedInvSet),
    observedErrorCodes: schemaOps.sortedUnique(observedErrSet),
  };
  return { parsed, observedInvSet, observedErrSet, meta };
};

export const jsEditsOps = {
  buildKillContext,
  collectJsGuardEdits,
  collectJsNumericEdits,
  finalizeJsMutation,
  pickRustNumericEdit,
  resolveJsTargetBody,
  validateApplyInput,
  validateJsProbeStmt,
};
