import type { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";

import { canonicalJson } from "../receipt.ts";
import { parseStrictJson } from "../strict-json.ts";
import { type Sha256Digest as H, kit } from "../text.ts";
import { type CompareResult, wireDiagnostic, wireValues } from "./compare.ts";
import type { ExtractionError } from "./lex-common.ts";
import {
  type ConfigParityBinding,
  type ConfigParityBindingResult,
  type ConfigParityExtractorKind,
  type ConfigParityFinding,
  type ConfigParityInput,
  type ConfigParitySource,
  type ConfigParitySymbol,
  type ConfigParityVerdictShape,
  type ExtractedBinding,
  MAX_CONFIG_PARITY_SOURCES,
  type ParityValue,
  sortStrings,
} from "./schema.ts";
import {
  bindingKeyOf,
  buildVerdict,
  canonicalBindingSortKey,
  canonicalSourceSortKey,
  canonOps,
  computeConfigParitySourcesDigest,
  extractSeamId,
  refuseConfigParitySeam,
} from "./value-canon.ts";

const { canonicalParityValue, refuseWithSeamId } = canonOps;

type ProgramNode = ReturnType<typeof parse>["program"];
type MemberPair = readonly [string | undefined, string | undefined];

type TsEnumMemberNode = {
  readonly id: {
    readonly type: string;
    readonly name?: string;
    readonly value?: string;
  };
  readonly initializer?: {
    readonly type: string;
    readonly value?: string;
  } | null;
};

type TsUnionTypeNode = {
  readonly type: string;
  readonly types?: ReadonlyArray<unknown>;
  readonly literal?: {
    readonly type: string;
    readonly value?: string;
  };
};

type TsArrayItemNode = {
  readonly type?: string;
  readonly value?: string;
} | null;

type DecodeErr = { readonly message: string };
type ConfigParityDecodeRes = Result.Result<ConfigParityInput, DecodeErr>;
type DecodeConfigParityFn = (raw: unknown) => ConfigParityDecodeRes;

const extractTsEnumMemberPairs = (
  members: ReadonlyArray<TsEnumMemberNode>
): ReadonlyArray<MemberPair> =>
  Arr.map(
    members,
    (member) =>
      [
        member.id.type === "Identifier" ? member.id.name : member.id.value,
        member.initializer?.type === "StringLiteral"
          ? member.initializer.value
          : undefined,
      ] as const
  );

const extractTsUnionMemberPairs = (
  type: TsUnionTypeNode
): ReadonlyArray<MemberPair> => {
  const parts =
    type.type === "TSUnionType" && Arr.isArray(type.types)
      ? type.types
      : [type];
  return Arr.map(parts, (part) => {
    const p = part as {
      readonly type?: string;
      readonly literal?: { readonly type?: string; readonly value?: string };
    };
    return [
      undefined,
      p.type === "TSLiteralType" && p.literal?.type === "StringLiteral"
        ? p.literal.value
        : undefined,
    ] as const;
  });
};

const extractTsObjectMemberPairs = (
  props: ReadonlyArray<unknown>
): ReadonlyArray<MemberPair> =>
  Arr.map(props, (rawProp) => {
    const prop = rawProp as {
      readonly type?: string;
      readonly computed?: boolean;
      readonly value?: { readonly type?: string; readonly value?: string };
      readonly key?: {
        readonly type?: string;
        readonly name?: string;
        readonly value?: string;
      };
    };
    if (
      prop.type !== "ObjectProperty" ||
      prop.computed ||
      prop.value?.type !== "StringLiteral"
    )
      return [undefined, undefined] as const;
    const key = prop.key;
    if (key?.type === "Identifier")
      return [key.name, prop.value.value] as const;
    return [
      key?.type === "StringLiteral" ? key.value : undefined,
      prop.value.value,
    ] as const;
  });

const extractTsArrayMemberPairs = (
  elements: ReadonlyArray<unknown>
): ReadonlyArray<MemberPair> =>
  Arr.map(elements, (item) => {
    const it = item as TsArrayItemNode;
    return [
      undefined,
      it?.type === "StringLiteral" ? it.value : undefined,
    ] as const;
  });

const getCompanionQuery = (program: ProgramNode, selector: string) => {
  const tail = program.body[2];
  const alias =
    tail?.type === "ExportNamedDeclaration" ? tail.declaration : undefined;
  return alias?.type === "TSTypeAliasDeclaration" &&
    !alias.declare &&
    !alias.typeParameters &&
    alias.id.name === selector
    ? alias.typeAnnotation
    : undefined;
};

const groupSortedSymbols = (
  parityTable: ReadonlyArray<ConfigParitySymbol>,
  canonicalSymbol: (sym: ConfigParitySymbol) => unknown
): Map<string, Array<ConfigParitySymbol>> => {
  const sortedSymbols = kit.sortBy(parityTable, (s) =>
    canonicalJson([s.symbolId, canonicalJson(canonicalSymbol(s))])
  );
  const symbolGroups = new Map<string, Array<ConfigParitySymbol>>();
  for (const sym of sortedSymbols) {
    const g = symbolGroups.get(sym.symbolId);
    if (g === undefined) symbolGroups.set(sym.symbolId, [sym]);
    else g.push(sym);
  }
  return symbolGroups;
};

export interface ExtractedItem {
  readonly named: boolean;
  readonly binding: ConfigParityBinding;
  readonly bindingKey: string;
  readonly value: ParityValue;
}

const extractUniqueBindings = (
  symbolId: string,
  first: ConfigParitySymbol,
  ordered: boolean,
  uniqueBindings: ReadonlyArray<ConfigParityBinding>,
  duplicateSourcePaths: ReadonlySet<string>,
  sourceMap: ReadonlyMap<string, string | null>,
  checkedSourcesSet: Set<string>,
  bindingResults: Array<ConfigParityBindingResult>,
  violations: Array<ConfigParityFinding>,
  extractBindingValue: (
    extractor: ConfigParityExtractorKind,
    source: string,
    selector: string,
    ordered: boolean,
    wireEnum: boolean
  ) => Result.Result<ExtractedBinding, ExtractionError>
): {
  readonly extracted: ReadonlyArray<ExtractedItem>;
  readonly resolvedCount: number;
} => {
  const seenResolvedTargets = new Set<string>();
  let duplicateResolvedCount = 0;
  let resolvedCount = 0;
  const extracted: Array<ExtractedItem> = [];

  for (const b of uniqueBindings) {
    const bKey = bindingKeyOf(b);
    if (duplicateSourcePaths.has(b.sourcePath)) {
      bindingResults.push({
        symbolId,
        bindingKey: bKey,
        extractor: b.extractor,
        sourcePath: b.sourcePath,
        selector: b.selector,
        value: null,
        ok: false,
      });
      continue;
    }
    const src = sourceMap.get(b.sourcePath);
    if (src === undefined || src === null) {
      violations.push({
        code: "unresolved-source",
        symbolId,
        bindingKey: bKey,
        extractor: b.extractor,
        sourcePath: b.sourcePath,
        selector: b.selector,
        message: `Source file missing or unreadable: ${b.sourcePath}`,
      });
      bindingResults.push({
        symbolId,
        bindingKey: bKey,
        extractor: b.extractor,
        sourcePath: b.sourcePath,
        selector: b.selector,
        value: null,
        ok: false,
      });
      continue;
    }
    checkedSourcesSet.add(b.sourcePath);
    const extRes = extractBindingValue(
      b.extractor,
      src,
      b.selector,
      ordered,
      first.wireEnum === true
    );
    if (Result.isFailure(extRes)) {
      violations.push({
        code: extRes.failure.code,
        symbolId,
        bindingKey: bKey,
        extractor: b.extractor,
        sourcePath: b.sourcePath,
        selector: b.selector,
        message: extRes.failure.message,
      });
      bindingResults.push({
        symbolId,
        bindingKey: bKey,
        extractor: b.extractor,
        sourcePath: b.sourcePath,
        selector: b.selector,
        value: null,
        ok: false,
      });
      continue;
    }
    const resolvedTargetKey = `${b.extractor}\0${b.sourcePath}\0${extRes.success.resolvedDeclId}`;
    if (seenResolvedTargets.has(resolvedTargetKey)) {
      duplicateResolvedCount += 1;
      violations.push({
        code: "duplicate-binding",
        symbolId,
        bindingKey: bKey,
        extractor: b.extractor,
        sourcePath: b.sourcePath,
        selector: b.selector,
        message: `Duplicate resolved declaration in symbol ${symbolId}: ${bKey} (${extRes.success.resolvedDeclId})`,
      });
      bindingResults.push({
        symbolId,
        bindingKey: bKey,
        extractor: b.extractor,
        sourcePath: b.sourcePath,
        selector: b.selector,
        value: null,
        ok: false,
      });
      continue;
    }
    seenResolvedTargets.add(resolvedTargetKey);
    resolvedCount += 1;
    extracted.push({
      named: extRes.success.named === true,
      binding: b,
      bindingKey: bKey,
      value: canonicalParityValue(extRes.success.value, ordered),
    });
  }

  if (
    uniqueBindings.length >= 2 &&
    duplicateResolvedCount > 0 &&
    uniqueBindings.length - duplicateResolvedCount < 2
  ) {
    violations.push({
      code: "insufficient-bindings",
      symbolId,
      message: `Symbol ${symbolId} must have at least 2 distinct cross-language bindings`,
    });
  }

  return { extracted, resolvedCount };
};

const pushBindingResults = (
  symbolId: string,
  first: ConfigParitySymbol,
  extracted: ReadonlyArray<ExtractedItem>,
  failed: ReadonlySet<string>,
  status: "compared" | "not-compared",
  bindingResults: Array<ConfigParityBindingResult>
): void => {
  for (const item of extracted) {
    bindingResults.push({
      symbolId,
      bindingKey: item.bindingKey,
      extractor: item.binding.extractor,
      sourcePath: item.binding.sourcePath,
      selector: item.binding.selector,
      value: item.value,
      ...(first.wireEnum
        ? {
            memberNames: item.named ? status : ("unavailable" as const),
          }
        : {}),
      ok: !failed.has(item.bindingKey),
    });
  }
};

const sortSources = (
  input: ConfigParityInput,
  externalSources?: ReadonlyArray<ConfigParitySource>
): ReadonlyArray<ConfigParitySource> => {
  const rawSourceList: ReadonlyArray<ConfigParitySource> =
    externalSources ??
    Arr.map(input.sources ?? [], (s) => ({ path: s.path, content: s.content }));
  return kit.sortBy(rawSourceList, canonicalSourceSortKey);
};

const finishVerdict = (
  input: ConfigParityInput,
  inputDigest: H,
  sourceList: ReadonlyArray<ConfigParitySource>,
  symbolGroups: ReadonlyMap<string, Array<ConfigParitySymbol>>,
  checkedSourcesSet: ReadonlySet<string>,
  bindingResults: ReadonlyArray<ConfigParityBindingResult>,
  totalBindings: number,
  resolvedBindings: number,
  violations: ReadonlyArray<ConfigParityFinding>
): ConfigParityVerdictShape =>
  buildVerdict({
    seamId: input.seamId,
    inputDigest,
    sourcesDigest: computeConfigParitySourcesDigest(sourceList),
    checkedSymbols: Arr.fromIterable(symbolGroups.keys()),
    checkedSources: Arr.fromIterable(checkedSourcesSet),
    bindings: bindingResults,
    totals: {
      symbols: symbolGroups.size,
      bindings: totalBindings,
      resolvedBindings,
      checkedSources: checkedSourcesSet.size,
    },
    violations,
  });

const createConfigParityEntries = (
  decode: DecodeConfigParityFn,
  evalDecoded: (
    input: ConfigParityInput,
    externalSources?: ReadonlyArray<ConfigParitySource>
  ) => ConfigParityVerdictShape
) => {
  const decodeJson = (
    raw: string
  ): Result.Result<ConfigParityInput, string> => {
    const parsed = parseStrictJson(raw);
    if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
    return Result.mapError(
      decode(parsed.success),
      (e) => `Invalid config-parity input: ${e.message}`
    );
  };
  const evaluate = (raw: unknown): ConfigParityVerdictShape => {
    const decoded = decode(raw);
    if (Result.isFailure(decoded))
      return refuseWithSeamId(
        `Invalid config-parity input: ${decoded.failure.message}`,
        extractSeamId(raw)
      );
    return evalDecoded(decoded.success);
  };
  const evaluateWithSources = (input: {
    readonly input: unknown;
    readonly sources: ReadonlyArray<ConfigParitySource>;
  }): ConfigParityVerdictShape => {
    const decoded = decode(input.input);
    if (Result.isFailure(decoded))
      return refuseWithSeamId(
        `Invalid config-parity input: ${decoded.failure.message}`,
        extractSeamId(input.input)
      );
    if (input.sources.length > MAX_CONFIG_PARITY_SOURCES)
      return refuseWithSeamId(
        `Sources count ${String(input.sources.length)} exceeds limit ${String(MAX_CONFIG_PARITY_SOURCES)}`,
        decoded.success.seamId
      );
    return evalDecoded(decoded.success, input.sources);
  };
  const evaluateJson = (raw: string): ConfigParityVerdictShape => {
    const parsed = parseStrictJson(raw);
    if (Result.isFailure(parsed))
      return refuseConfigParitySeam(parsed.failure.message);
    return evaluate(parsed.success);
  };
  return { decodeJson, evaluate, evaluateWithSources, evaluateJson };
};

const walkForForbiddenKeys = (
  root: unknown,
  maxNodes: number,
  targetCount: number,
  checkKey: (key: string, found: Set<string>) => void
): { readonly keys: ReadonlyArray<string>; readonly truncated: boolean } => {
  const seen = new Set<object>();
  const found = new Set<string>();
  const stack: Array<unknown> = [root];
  let visited = 0;
  while (stack.length > 0) {
    if (found.size === targetCount) break;
    const cur = stack.pop();
    if (typeof cur !== "object" || cur === null || seen.has(cur)) continue;
    visited += 1;
    if (visited > maxNodes) return { keys: [], truncated: true };
    seen.add(cur);
    if (Arr.isArray(cur)) {
      for (const item of cur) stack.push(item);
      continue;
    }
    for (const key of Object.getOwnPropertyNames(cur)) {
      checkKey(key, found);
      const desc = Object.getOwnPropertyDescriptor(cur, key);
      if (desc !== undefined && "value" in desc) stack.push(desc.value);
    }
  }
  return { keys: sortStrings(Arr.fromIterable(found)), truncated: false };
};

const pushDupSource = (
  violations: Array<ConfigParityFinding>,
  sourcePath: string
): void => {
  violations.push({
    code: "duplicate-source-path",
    symbolId: "<source>",
    sourcePath,
    message: `Duplicate source path entry: ${sourcePath}`,
  });
};

const pushOversizedSource = (
  violations: Array<ConfigParityFinding>,
  sourcePath: string,
  cap: number
): void => {
  violations.push({
    code: "oversized-source",
    symbolId: "<source>",
    sourcePath,
    message: `Source exceeds ${String(cap)} characters: ${sourcePath}`,
  });
};

const pushEmptyTable = (
  violations: Array<ConfigParityFinding>
): void => {
  violations.push({
    code: "empty-parity-table",
    symbolId: "<table-empty>",
    message: "parityTable must declare at least one logical symbol",
  });
};

const pushWireExpectedErr = (
  violations: Array<ConfigParityFinding>,
  symbolId: string
): void => {
  violations.push({
    code: "invalid-input",
    symbolId,
    message: "Wire enums do not support expected or ordered",
  });
};

const pushDupBinding = (
  violations: Array<ConfigParityFinding>,
  symbolId: string,
  b: ConfigParityBinding,
  bKey: string
): void => {
  violations.push({
    code: "duplicate-binding",
    symbolId,
    bindingKey: bKey,
    extractor: b.extractor,
    sourcePath: b.sourcePath,
    selector: b.selector,
    message: `Duplicate binding in symbol ${symbolId}: ${bKey}`,
  });
};

const pushInsufficientBindings = (
  violations: Array<ConfigParityFinding>,
  symbolId: string
): void => {
  violations.push({
    code: "insufficient-bindings",
    symbolId,
    message: `Symbol ${symbolId} must have at least 2 distinct cross-language bindings`,
  });
};

const pushCompareViolation = (
  violations: Array<ConfigParityFinding>,
  symbolId: string,
  item: ExtractedItem,
  expected: ParityValue,
  code: "value-mismatch" | "type-mismatch",
  message: string
): void => {
  violations.push({
    code,
    symbolId,
    bindingKey: item.bindingKey,
    extractor: item.binding.extractor,
    sourcePath: item.binding.sourcePath,
    selector: item.binding.selector,
    expected,
    actual: item.value,
    message,
  });
};

export type { CompareResult };

export const evalOps = {
  bindingKeyOf,
  canonicalBindingSortKey,
  canonicalParityValue,
  createConfigParityEntries,
  extractTsArrayMemberPairs,
  extractTsEnumMemberPairs,
  extractTsObjectMemberPairs,
  extractTsUnionMemberPairs,
  extractUniqueBindings,
  finishVerdict,
  getCompanionQuery,
  groupSortedSymbols,
  pushBindingResults,
  pushCompareViolation,
  pushDupBinding,
  pushDupSource,
  pushEmptyTable,
  pushInsufficientBindings,
  pushOversizedSource,
  pushWireExpectedErr,
  refuseWithSeamId,
  sortSources,
  walkForForbiddenKeys,
  wireDiagnostic,
  wireValues,
};
