import type { parse } from "@babel/parser";
import * as Arr from "effect/Array";
import * as Result from "effect/Result";
import * as S from "effect/Schema";

import {
  cmpOps as Cmp,
  type CompareResult,
} from "./config-parity-seam/compare.ts";
import {
  evalOps as Ev,
  type ExtractedItem,
} from "./config-parity-seam/eval-helpers.ts";
import {
  jsonOps,
  type PathSegment,
} from "./config-parity-seam/json-extract.ts";
import { leanOps } from "./config-parity-seam/lean-extract.ts";
import {
  type ExtractionError,
  lexOps,
} from "./config-parity-seam/lex-common.ts";
import { rustOps } from "./config-parity-seam/rust-extract.ts";
import * as Sch from "./config-parity-seam/schema.ts";
import { tsOps } from "./config-parity-seam/ts-extract.ts";
import { isWireConst, wireFailure } from "./config-parity-seam/ts-values.ts";
import { canonOps } from "./config-parity-seam/value-canon.ts";
import { canonicalJson } from "./receipt.ts";
import { type Sha256Digest as H, kit } from "./text.ts";

const { extFail } = lexOps;

export {
  CONFIG_PARITY_SCHEMA_VERSION,
  ConfigParityBinding,
  ConfigParityBindingResult,
  ConfigParityExtractorKind,
  ConfigParityFinding,
  ConfigParityIdent,
  ConfigParityInlineSource,
  ConfigParityInput,
  ConfigParityRepoPath,
  ConfigParitySelector,
  type ConfigParitySource,
  ConfigParitySymbol,
  ConfigParityTotals,
  ConfigParityViolationCode,
  MAX_CONFIG_PARITY_BINDINGS_PER_SYMBOL,
  MAX_CONFIG_PARITY_ENUM_VARIANTS,
  MAX_CONFIG_PARITY_EXPRESSION_LENGTH,
  MAX_CONFIG_PARITY_JSONPATH_LENGTH,
  MAX_CONFIG_PARITY_SOURCE_CHARS,
  MAX_CONFIG_PARITY_SOURCE_PATH_LENGTH,
  MAX_CONFIG_PARITY_SOURCES,
  MAX_CONFIG_PARITY_STRING_LENGTH,
  MAX_CONFIG_PARITY_SYMBOL_LENGTH,
  MAX_CONFIG_PARITY_SYMBOLS,
  MAX_CONFIG_PARITY_TABLE_ENTRIES,
  MAX_CONFIG_PARITY_VALUE_DEPTH,
  ParityBoolValue,
  ParityBoundedString,
  ParityDecimalString,
  ParityDecimalValue,
  ParityEnumValue,
  ParityEnumVariant,
  ParityIntString,
  ParityIntValue,
  ParityScalarValue,
  ParityStringValue,
  ParityTableEntry,
  ParityTableValue,
  ParityValue,
  ParityValueKind,
} from "./config-parity-seam/schema.ts";
export {
  computeConfigParitySourcesDigest,
  configParitySourcePaths,
  refuseConfigParitySeam,
} from "./config-parity-seam/value-canon.ts";

const {
  ConfigParityIdent,
  FORBIDDEN_KEYS,
  MAX_CONFIG_PARITY_ENUM_VARIANTS,
  MAX_CONFIG_PARITY_SOURCE_CHARS,
  MAX_CONFIG_PARITY_VALUE_DEPTH,
  MAX_FORBIDDEN_KEY_SCAN_NODES,
} = Sch;
const { sCode } = Sch.schOps;
const { wireDiagnostic, wireValues } = Cmp;
const canonicalSelectorIdentity = (
  extractor: Sch.ConfigParityExtractorKind,
  selector: string
): string =>
  Cmp.canonicalSelectorIdentity(extractor, selector, handleJsonSelectorKey);

export const ConfigParityVerdict = Sch.ConfigParityVerdictBase.check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0)
      ? undefined
      : "accepted iff zero violations"
  )
);
export type ConfigParityVerdict = typeof ConfigParityVerdict.Type;

const findForbiddenKeys = (root: unknown) =>
  Ev.walkForForbiddenKeys(
    root,
    MAX_FORBIDDEN_KEY_SCAN_NODES,
    FORBIDDEN_KEYS.size,
    (key, found) => {
      if (FORBIDDEN_KEYS.has(key)) found.add(key);
    }
  );

const SCHEMA_IDENT_PART = /^[A-Za-z_][A-Za-z0-9_]*$/u;
const formatSchemaPath = (path: ReadonlyArray<PropertyKey>): string =>
  Arr.join(
    Arr.map(path, (seg, idx) => {
      if (typeof seg === "number") return "[*]";
      const key = String(seg);
      if (typeof seg === "string" && SCHEMA_IDENT_PART.test(key))
        return idx === 0 ? key : `.${key}`;
      return `[${canonicalJson(key)}]`;
    }),
    ""
  );

export const decodeConfigParityInput = (raw: unknown) =>
  canonOps.decodeConfigParityInputWith(
    raw,
    findForbiddenKeys,
    formatSchemaPath
  );

const canonicalSymbol = (sym: Sch.ConfigParitySymbol) => ({
  symbolId: sym.symbolId,
  ...(sym.wireEnum === undefined ? {} : { wireEnum: sym.wireEnum }),
  ...(sym.expected === undefined
    ? {}
    : {
        expected: Ev.canonicalParityValue(sym.expected, sym.ordered === true),
      }),
  ...(sym.ordered === undefined ? {} : { ordered: sym.ordered }),
  bindings: kit.sortBy(sym.bindings, Ev.canonicalBindingSortKey),
});

export const computeConfigParityInputDigest = (
  input: Sch.ConfigParityInput
): H => canonOps.computeConfigParityInputDigestWith(input, canonicalSymbol);

const stringEnum = (
  resolvedDeclId: string,
  named: boolean,
  members: ReadonlyArray<readonly [string | undefined, string | undefined]>
): Result.Result<Sch.ExtractedBinding, ExtractionError> => {
  const variants: Array<Sch.ParityEnumVariant> = [];
  const names = new Set<string>();
  const values = new Set<string>();
  for (const [key, value] of members) {
    const name = named ? key : value;
    if (!S.is(ConfigParityIdent)(name) || !S.is(ConfigParityIdent)(value))
      return wireFailure(
        `Expected a bounded literal string at index ${String(variants.length)}`
      );
    if (names.has(name) || values.has(value))
      return wireFailure(
        `Duplicate wire enum name or value at index ${String(variants.length)}`
      );
    names.add(name);
    values.add(value);
    variants.push({ name, value: { kind: "string", value } });
  }
  if (
    !Arr.isReadonlyArrayNonEmpty(variants) ||
    variants.length > MAX_CONFIG_PARITY_ENUM_VARIANTS
  )
    return wireFailure("Invalid wire enum size");
  return Result.succeed({
    resolvedDeclId,
    named,
    value: { kind: "enum", variants },
  });
};

const tsWireEnum = (
  program: ReturnType<typeof parse>["program"],
  selector: string
): Result.Result<Sch.ExtractedBinding, ExtractionError> => {
  const [head, next] = program.body;
  const query = Ev.getCompanionQuery(program, selector);
  const companion =
    head?.type === "ImportDeclaration" &&
    program.body.length === 3 &&
    query?.type === "TSTypeQuery" &&
    !query.typeArguments &&
    query.exprName.type === "TSQualifiedName" &&
    query.exprName.left.type === "Identifier" &&
    query.exprName.left.name === selector &&
    query.exprName.right.name === "Type";
  const imported = head?.type === "ImportDeclaration" ? head : undefined;
  const statement = imported === undefined ? head : next;
  if (
    (program.body.length !== (imported === undefined ? 1 : 2) && !companion) ||
    statement?.type !== "ExportNamedDeclaration" ||
    Arr.some(program.directives, (d) => d.value.value !== "use strict")
  )
    return wireFailure(
      "Expected one direct wire enum export and no other statements"
    );
  const decl = statement.declaration;
  if (decl === null || decl === undefined)
    return wireFailure("Re-exported wire enum");
  if ("declare" in decl && decl.declare)
    return wireFailure("Ambient wire enum");
  const offset = String(decl.start);
  if (
    imported === undefined &&
    decl.type === "TSEnumDeclaration" &&
    decl.id.name === selector &&
    !decl.const
  )
    return stringEnum(
      offset,
      true,
      Ev.extractTsEnumMemberPairs(decl.body.members)
    );
  if (
    imported === undefined &&
    decl.type === "TSTypeAliasDeclaration" &&
    decl.id.name === selector &&
    !decl.typeParameters
  )
    return stringEnum(
      offset,
      false,
      Ev.extractTsUnionMemberPairs(decl.typeAnnotation)
    );
  if (
    decl.type !== "VariableDeclaration" ||
    decl.kind !== "const" ||
    decl.declarations.length !== 1
  )
    return wireFailure("Expected a string enum, literal union or single const");
  const binding = decl.declarations[0];
  if (
    binding?.id.type !== "Identifier" ||
    binding.id.name !== selector ||
    binding.id.typeAnnotation
  )
    return wireFailure("Expected an unannotated wire enum binding");
  const call = binding.init;
  if (
    imported === undefined &&
    call?.type === "TSAsExpression" &&
    isWireConst(call.typeAnnotation) &&
    call.expression.type === "ObjectExpression"
  )
    return stringEnum(
      offset,
      true,
      Ev.extractTsObjectMemberPairs(call.expression.properties)
    );
  const spec = imported?.specifiers[0];
  if (
    imported?.source.value !== "effect/Schema" ||
    imported.importKind !== "value" ||
    imported.specifiers.length !== 1 ||
    spec?.type !== "ImportNamespaceSpecifier" ||
    ("importKind" in spec && spec.importKind !== "value") ||
    (imported.attributes?.length ?? 0) !== 0
  )
    return wireFailure("Expected an effect/Schema namespace value import");
  if (
    call?.type !== "CallExpression" ||
    call.typeArguments ||
    call.callee.type !== "MemberExpression" ||
    call.callee.computed ||
    call.callee.object.type !== "Identifier" ||
    call.callee.object.name !== spec.local.name ||
    call.callee.property.type !== "Identifier" ||
    call.arguments.length !== 1
  )
    return wireFailure("Expected a direct one-argument Effect literal schema");
  const arg = call.arguments[0];
  const method = call.callee.property.name;
  if (method === "Literal" && arg?.type === "StringLiteral")
    return stringEnum(offset, false, [[undefined, arg.value]]);
  const array =
    arg?.type === "TSAsExpression" && isWireConst(arg.typeAnnotation)
      ? arg.expression
      : arg;
  if (method === "Literals" && array?.type === "ArrayExpression")
    return stringEnum(
      offset,
      false,
      Ev.extractTsArrayMemberPairs(array.elements)
    );
  return wireFailure("Expected Literal(string) or Literals([...])");
};

const isRustBlockOpen = (c: number, src: string, i: number) => {
  if (i >= 0) {
    if (c === 0x2f && sCode(src, i + 1) === 0x2a) {
      return true;
    }
  }
  return false;
};

const handleJsonSelectorKey = (
  key: string,
  ch: string | undefined,
  segs: Array<PathSegment>,
  i: number
): Result.Result<
  { readonly nextI: number; readonly bracket: boolean },
  ExtractionError
> => {
  for (let step = 0; step < 1; step += 1) {
    if (ch !== "[") {
      if (FORBIDDEN_KEYS.has(key))
        return extFail(
          "invalid-selector",
          `Forbidden prototype key in selector: ${key}`
        );
      segs.push({ kind: "key", key });
      i += key.length;
      continue;
    }
    if (ch === "[") {
      return Result.succeed({ nextI: i, bracket: true });
    }
  }
  return Result.succeed({ nextI: i, bracket: false });
};

const checkLeanAmbiguous = (
  matches: ReadonlyArray<unknown>,
  selector: string
) => {
  if (matches.length > 1)
    return extFail(
      "ambiguous-definition",
      `Lean constant defined ${String(matches.length)} times: ${selector}`
    );
  return Result.succeed(undefined);
};

const checkRustAmbiguous = (
  matches: ReadonlyArray<unknown>,
  selector: string
) => {
  if (matches.length > 1)
    return extFail(
      "ambiguous-definition",
      `Rust const defined ${String(matches.length)} times: ${selector}`
    );
  return Result.succeed(undefined);
};

const isRustPayloadTok = (
  nextTok: { readonly kind: string; readonly text: string } | undefined
) => {
  for (let k = 0; k < 1; k += 1) {
    if (
      nextTok?.kind === "symbol" &&
      (nextTok.text === "(" || nextTok.text === "{")
    )
      return true;
  }
  return false;
};

const isUnsafeTsInt = (
  signedNum: number,
  parsedInt: { readonly success: bigint }
) => {
  for (let k = 0; k < 1; k += 1) {
    if (
      !Number.isSafeInteger(signedNum) ||
      BigInt(signedNum) !== parsedInt.success
    )
      return true;
  }
  return false;
};

const extractBindingValue = (
  extractor: Sch.ConfigParityExtractorKind,
  source: string,
  selector: string,
  ordered: boolean,
  wireEnum: boolean
): Result.Result<Sch.ExtractedBinding, ExtractionError> => {
  if (wireEnum && extractor !== "ts:export" && extractor !== "json:jsonpath")
    return wireFailure("Unsupported wire enum extractor");
  switch (extractor) {
    case "lean:Const":
      return leanOps.extractLeanConst(source, selector, ordered, {
        isNestedBlockOpen: (src, i) => {
          if (sCode(src, i) === 0x2f && sCode(src, i + 1) === 0x2d) {
            return true;
          }
          return false;
        },
        isWhereStop: (rhsStop) => {
          if (rhsStop?.kind === "ident" && rhsStop.text === "where")
            return true;
          return false;
        },
        checkAmbiguous: checkLeanAmbiguous,
      });
    case "rust:const":
      return rustOps.extractRustConst(source, selector, {
        isBlockCommentStart: isRustBlockOpen,
        checkAmbiguous: (matches) => checkRustAmbiguous(matches, selector),
      });
    case "rust:enum":
      return rustOps.extractRustEnum(source, selector, {
        isBlockCommentStart: isRustBlockOpen,
        isPayloadTok: isRustPayloadTok,
      });
    case "ts:export":
      return tsOps.extractTsExport(source, selector, ordered, wireEnum, {
        tsWireEnum,
        isNonConstDecl: (decl) => {
          if (decl["kind"] !== "const") {
            return true;
          }
          return false;
        },
        isUnsafeTsInt,
        isComputedProp: (prop) => {
          if (prop["computed"] === true) return true;
          return false;
        },
      });
    case "json:jsonpath": {
      const checkDupJsonKey = (seen: ReadonlySet<string>, key: string) => {
        if (seen.has(key))
          return extFail(
            "ambiguous-definition",
            `Duplicate key in JSON source: ${key}`
          );
        return Result.succeed(undefined);
      };
      return jsonOps.extractJsonPath(source, selector, ordered, wireEnum, {
        isDepthExceeded: (depth) => depth > MAX_CONFIG_PARITY_VALUE_DEPTH,
        checkDupJsonKey,
        handleSelectorKey: handleJsonSelectorKey,
        stringEnum,
      });
    }
  }
};

const typeMismatchResult = (
  expected: Sch.ParityValue,
  actual: Sch.ParityValue
): CompareResult => {
  return {
    ok: false,
    code: "type-mismatch",
    message: `Type mismatch: expected ${expected.kind}, got ${actual.kind}`,
  };
};

const compareHooks = {
  isIntMismatch: (
    e: Result.Result<bigint, string>,
    a: Result.Result<bigint, string>
  ): boolean => {
    if (Result.isFailure(e) || Result.isFailure(a) || e.success !== a.success) {
      return true;
    }
    return false;
  },
  computeUseOrdered: (
    ordered: boolean,
    expected: { readonly ordered?: boolean },
    actual: { readonly ordered?: boolean }
  ): boolean => {
    const useOrdered =
      ordered || expected.ordered === true || actual.ordered === true;
    return useOrdered;
  },
  typeMismatchResult,
};

const compareParityValues = (
  outerExpected: Sch.ParityValue,
  outerActual: Sch.ParityValue,
  outerOrdered: boolean
): CompareResult =>
  Cmp.compareParityValues(
    outerExpected,
    outerActual,
    outerOrdered,
    compareHooks
  );

const evaluateDecoded = (
  input: Sch.ConfigParityInput,
  externalSources?: ReadonlyArray<Sch.ConfigParitySource>
): ConfigParityVerdict => {
  const violations: Array<Sch.ConfigParityFinding> = [];
  const bRes: Array<Sch.ConfigParityBindingResult> = [];
  const inputDigest = computeConfigParityInputDigest(input);

  if (externalSources !== undefined && input.sources !== undefined) {
    return Ev.refuseWithSeamId(
      "Cannot supply inline sources together with external disk sources",
      input.seamId
    );
  }

  const sourceMap = new Map<string, string | null>();
  const seenSourcePaths = new Set<string>();
  const dupPaths = new Set<string>();
  const sourceList = Ev.sortSources(input, externalSources);

  for (const s of sourceList) {
    if (seenSourcePaths.has(s.path)) {
      dupPaths.add(s.path);
      Ev.pushDupSource(violations, s.path);
      continue;
    }
    seenSourcePaths.add(s.path);
    if (
      s.content !== null &&
      s.content.length > MAX_CONFIG_PARITY_SOURCE_CHARS
    ) {
      Ev.pushOversizedSource(
        violations,
        s.path,
        MAX_CONFIG_PARITY_SOURCE_CHARS
      );
      sourceMap.set(s.path, null);
      continue;
    }
    sourceMap.set(s.path, s.content);
  }
  for (const dupPath of dupPaths) sourceMap.delete(dupPath);

  if (input.parityTable.length === 0) {
    Ev.pushEmptyTable(violations);
  }

  const symbolGroups = Ev.groupSortedSymbols(
    input.parityTable,
    canonicalSymbol
  );
  const checkedSrcs = new Set<string>();
  let totB = 0;
  let resB = 0;

  for (const [symbolId, group] of symbolGroups) {
    const first = group[0];
    if (first === undefined) continue;
    if (group.length > 1) {
      violations.push({
        code: "duplicate-symbol",
        symbolId,
        message: `Duplicate symbolId in parityTable: ${symbolId}`,
      });
      continue;
    }
    if (
      first.wireEnum &&
      (first.expected !== undefined || first.ordered !== undefined)
    ) {
      totB += first.bindings.length;
      Ev.pushWireExpectedErr(violations, symbolId);
      continue;
    }
    const ordered =
      first.ordered === true ||
      (first.expected?.kind === "table" && first.expected.ordered === true);

    const sortedB = kit.sortBy(first.bindings, Ev.canonicalBindingSortKey);
    const seenTargets = new Set<string>();
    const seenKeys = new Set<string>();
    const uniqueBindings: Array<Sch.ConfigParityBinding> = [];
    for (const b of sortedB) {
      totB += 1;
      const bKey = Ev.bindingKeyOf(b);
      const targetKey = `${b.extractor}\0${b.sourcePath}\0${canonicalSelectorIdentity(b.extractor, b.selector)}`;
      if (seenTargets.has(targetKey) || seenKeys.has(bKey)) {
        Ev.pushDupBinding(violations, symbolId, b, bKey);
        continue;
      }
      seenTargets.add(targetKey);
      seenKeys.add(bKey);
      uniqueBindings.push(b);
    }

    if (uniqueBindings.length < 2) {
      Ev.pushInsufficientBindings(violations, symbolId);
    }

    const { extracted, resolvedCount } = Ev.extractUniqueBindings(
      symbolId,
      first,
      ordered,
      uniqueBindings,
      dupPaths,
      sourceMap,
      checkedSrcs,
      bRes,
      violations,
      extractBindingValue
    );
    resB += resolvedCount;

    const reference =
      first.expected === undefined
        ? extracted[0]?.value
        : Ev.canonicalParityValue(first.expected, ordered);
    const failed = new Set<string>();
    const namedCount = Arr.filter(extracted, (item) => item.named).length;
    const status =
      namedCount > 1 ? ("compared" as const) : ("not-compared" as const);
    const previous: Array<ExtractedItem> = [];
    for (const item of extracted) {
      const peers = first.wireEnum ? previous : [undefined];
      for (const peer of peers) {
        const expected = peer?.value ?? reference;
        if (expected === undefined) continue;
        const valuesOnly = peer !== undefined && !(peer.named && item.named);
        const cmp = compareParityValues(
          valuesOnly ? wireValues(expected) : expected,
          valuesOnly ? wireValues(item.value) : item.value,
          ordered
        );
        if (cmp.ok) continue;
        failed.add(item.bindingKey);
        if (peer !== undefined) failed.add(peer.bindingKey);
        Ev.pushCompareViolation(
          violations,
          symbolId,
          item,
          expected,
          cmp.code,
          peer === undefined
            ? cmp.message
            : `Against ${canonicalJson(peer.bindingKey)}: ${wireDiagnostic(cmp.message)}`
        );
      }
      previous.push(item);
    }
    Ev.pushBindingResults(symbolId, first, extracted, failed, status, bRes);
  }

  return Ev.finishVerdict(
    input,
    inputDigest,
    sourceList,
    symbolGroups,
    checkedSrcs,
    bRes,
    totB,
    resB,
    violations
  );
};

const entries = Ev.createConfigParityEntries(
  decodeConfigParityInput,
  evaluateDecoded
);
export const decodeConfigParityInputJson = entries.decodeJson;
export const evaluateConfigParitySeam = entries.evaluate;
export const evaluateConfigParitySeamWithSources = entries.evaluateWithSources;
export const evaluateConfigParitySeamJson = entries.evaluateJson;
