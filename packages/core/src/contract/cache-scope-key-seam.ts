import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { cacheScopeEvalOps as evalOps } from "./cache-scope-key-seam-eval.ts";
import {
  cacheScopeLexOps as lexOps,
  firstCodePoint,
  hasUnseparatedOppositeSeverity,
  isIdentChar,
  lastCodePoint,
} from "./cache-scope-key-seam-lex.ts";
import {
  CACHE_SCOPE_KEY_SCHEMA_VERSION,
  type CacheScopeDimension,
  CacheScopeDimensionsField,
  CacheScopeEntriesField,
  type CacheScopeEntry,
  CacheScopeKeyFinding,
  type CacheScopeKeySource,
  CacheScopeKeyTotals,
  type CacheScopeProfile,
  cacheScopeSchemaOps as sOps,
  CacheScopeScopesField,
  type CacheScopeSourceSpec,
  type CacheScopeTargetKind,
  extractSeamId,
  FORBIDDEN_KEYS,
  MAX_CACHE_SCOPE_SOURCE_CHARS,
  MAX_CACHE_SCOPE_SOURCE_SPECS,
  refuseCacheScopeKey,
  sortStrings,
} from "./cache-scope-key-seam-schema.ts";
import { canonicalJson } from "./receipt.ts";
import {
  isNonBlankWellFormed,
  NonBlankWellFormedString as NB,
} from "./seam-value.ts";
import { parseStrictJson } from "./strict-json.ts";
import { Sha256Digest as H, kit, strict } from "./text.ts";

export {
  AlertStateTransition,
  CACHE_SCOPE_KEY_SCHEMA_VERSION,
  CacheKeyComponent,
  CacheScopeBindingKind,
  CacheScopeDimension,
  CacheScopeDimensionRole,
  CacheScopeEncoding,
  CacheScopeEntry,
  CacheScopeEntryKind,
  CacheScopeIdent,
  CacheScopeKeyFinding,
  type CacheScopeKeySource,
  cacheScopeKeySourcePaths,
  CacheScopeKeyTotals,
  CacheScopeKeyViolationCode,
  CacheScopeProfile,
  CacheScopeRepoPath,
  CacheScopeSeverityClass,
  CacheScopeSign,
  CacheScopeSourceSpec,
  CacheScopeTargetKind,
  CacheScopeTemplate,
  computeCacheScopeKeySourcesDigest,
  MAX_CACHE_SCOPE_COMPONENTS,
  MAX_CACHE_SCOPE_DIMENSIONS,
  MAX_CACHE_SCOPE_ENTRIES,
  MAX_CACHE_SCOPE_SCOPES,
  MAX_CACHE_SCOPE_SOURCE_CHARS,
  MAX_CACHE_SCOPE_SOURCE_PATH_LENGTH,
  MAX_CACHE_SCOPE_SOURCE_SPECS,
  MAX_CACHE_SCOPE_SYMBOL_LENGTH,
  MAX_CACHE_SCOPE_TEMPLATE_LENGTH,
  MAX_CACHE_SCOPE_TRANSITIONS,
  refuseCacheScopeKey,
} from "./cache-scope-key-seam-schema.ts";

const { Struct: St, Array: A, Literal: L } = S;

export const CacheScopeKeyInput = St({
  schemaVersion: L(CACHE_SCOPE_KEY_SCHEMA_VERSION),
  seamId: NB,
  dimensions: CacheScopeDimensionsField,
  scopes: CacheScopeScopesField,
  entries: CacheScopeEntriesField,
}).check(
  S.makeFilter((inp) => {
    const issues = sOps.collectEntryLimitIssues(inp.entries);
    return issues.length === 0
      ? undefined
      : Arr.join(sortStrings(Arr.dedupe(issues)), "; ");
  })
);
export type CacheScopeKeyInput = typeof CacheScopeKeyInput.Type;

export const CacheScopeKeyVerdict = St({
  schemaVersion: L(CACHE_SCOPE_KEY_SCHEMA_VERSION),
  seamId: NB,
  accepted: S.Boolean,
  inputDigest: S.NullOr(H),
  sourcesDigest: S.NullOr(H),
  checkedDimensions: A(NB),
  checkedScopes: A(NB),
  checkedEntries: A(NB),
  totals: CacheScopeKeyTotals,
  violations: A(CacheScopeKeyFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0)
      ? undefined
      : "accepted iff zero violations"
  )
);
export type CacheScopeKeyVerdict = typeof CacheScopeKeyVerdict.Type;

const MAX_FORBIDDEN_KEY_SCAN_NODES = 100_000;

const findForbiddenKeys = (
  root: unknown
): { readonly keys: ReadonlyArray<string>; readonly truncated: boolean } => {
  const seen = new Set<object>();
  const found = new Set<string>();
  const stack: Array<unknown> = [root];
  let visited = 0;
  while (stack.length > 0) {
    if (found.size === FORBIDDEN_KEYS.size) break;
    const cur = stack.pop();
    if (typeof cur !== "object" || cur === null) continue;
    if (seen.has(cur)) continue;
    visited += 1;
    if (visited > MAX_FORBIDDEN_KEY_SCAN_NODES)
      return { keys: [], truncated: true };
    seen.add(cur);
    if (Arr.isArray(cur)) {
      for (const item of cur) stack.push(item);
      continue;
    }
    for (const key of Object.getOwnPropertyNames(cur)) {
      if (FORBIDDEN_KEYS.has(key)) found.add(key);
      const desc = Object.getOwnPropertyDescriptor(cur, key);
      if (desc !== undefined && "value" in desc) stack.push(desc.value);
    }
  }
  return { keys: sortStrings(Arr.fromIterable(found)), truncated: false };
};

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

const rawDecodeStrict = (raw: unknown) =>
  S.decodeUnknownResult(CacheScopeKeyInput)(raw, {
    ...strict,
    errors: "all",
  });

export const decodeCacheScopeKeyInput = (
  raw: unknown
): Result.Result<CacheScopeKeyInput, { readonly message: string }> => {
  const errMsg = sOps.formatForbiddenKeysError(findForbiddenKeys(raw));
  if (errMsg !== undefined) return Result.fail({ message: errMsg });
  return Result.mapError(rawDecodeStrict(raw), (err) => ({
    message: sOps.canonicalSchemaFailureMessage(err.issue, formatSchemaPath),
  }));
};

export const decodeCacheScopeKeyInputJson = (
  raw: string
): Result.Result<CacheScopeKeyInput, string> => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return Result.fail(parsed.failure.message);
  return Result.mapError(
    decodeCacheScopeKeyInput(parsed.success),
    (e) => `Invalid cache-scope-key input: ${e.message}`
  );
};

const canonicalScope = (s: CacheScopeProfile) => ({
  id: s.id,
  requiredDimensions: sortStrings(s.requiredDimensions),
});

const canonicalScopeKey = (s: CacheScopeProfile): string =>
  canonicalJson([s.id, canonicalJson(canonicalScope(s))]);

const canonicalSourceSpec = (src: CacheScopeSourceSpec) => ({
  path: src.path,
  target: src.target,
  ...(src.builderSymbol === undefined
    ? {}
    : { builderSymbol: src.builderSymbol }),
  ...(src.requiredSymbols === undefined
    ? {}
    : { requiredSymbols: sortStrings(src.requiredSymbols) }),
  ...(src.forbiddenLiterals === undefined
    ? {}
    : { forbiddenLiterals: sortStrings(src.forbiddenLiterals) }),
});

const canonicalEntry = (e: CacheScopeEntry) =>
  sOps.canonicalEntryWith(e, canonicalSourceSpec);

const canonicalEntryKey = (e: CacheScopeEntry): string =>
  canonicalJson([e.id, canonicalJson(canonicalEntry(e))]);

export const computeCacheScopeKeyInputDigest = (input: CacheScopeKeyInput): H =>
  sOps.computeInputDigestWith({
    schemaVersion: input.schemaVersion,
    seamId: input.seamId,
    dimensions: input.dimensions,
    scopes: input.scopes,
    entries: input.entries,
    canonicalScope,
    canonicalEntry,
  });

const parseTemplate = (
  template: string
):
  | {
      readonly ok: true;
      readonly placeholders: ReadonlyArray<string>;
      readonly gaps: ReadonlyArray<string>;
    }
  | { readonly ok: false; readonly reason: string } => {
  const placeholders: Array<string> = [];
  const gaps: Array<string> = [];
  let i = 0;
  let lastEnd = 0;
  let sawPlaceholder = false;
  while (i < template.length) {
    const ch = template[i];
    if (ch === "$" && template[i + 1] === "{") {
      const gap = Str.slice(lastEnd, i)(template);
      if (sawPlaceholder) gaps.push(gap);
      const closeOpt = Str.indexOf("}")(Str.slice(i + 2)(template));
      if (Option.isNone(closeOpt))
        return { ok: false, reason: "Template contains unclosed placeholder" };
      const closeIdx = i + 2 + closeOpt.value;
      const name = Str.slice(i + 2, closeIdx)(template);
      const bad = sOps.validateTemplateName(name);
      if (bad !== undefined) return { ok: false, reason: bad };
      placeholders.push(name);
      sawPlaceholder = true;
      i = closeIdx + 1;
      lastEnd = i;
      continue;
    }
    if (ch === "}")
      return { ok: false, reason: "Template contains stray closing brace" };
    i += 1;
  }
  return { ok: true, placeholders, gaps };
};

const stripComments = (
  content: string,
  target: CacheScopeTargetKind,
  stripStrings: boolean
): string => {
  const st = lexOps.createLexState(content, target, stripStrings);
  while (st.i < st.n) {
    if (st.inTemplate) {
      lexOps.stepTemplate(st);
      continue;
    }
    const ch = content[st.i];
    const next = content[st.i + 1];
    if (ch === "/" && next === "*") {
      lexOps.scanBlockComment(st);
      continue;
    }
    lexOps.stepNonBlockComment(st);
  }
  return Arr.join("")(st.out);
};

const containsSymbol = (stripped: string, symbol: string): boolean => {
  const startsIdent = isIdentChar(firstCodePoint(symbol));
  const endsIdent = isIdentChar(lastCodePoint(symbol));
  let offset = 0;
  while (offset <= stripped.length) {
    const found = Str.indexOf(symbol)(Str.slice(offset)(stripped));
    if (Option.isNone(found)) return false;
    const pos = offset + found.value;
    const end = pos + symbol.length;
    const leftOk =
      !startsIdent ||
      (!isIdentChar(lexOps.codePointBefore(stripped, pos)) &&
        !lexOps.hasTrailingUnicodeEscape(stripped, pos));
    const rightOk =
      !endsIdent ||
      (!isIdentChar(lexOps.codePointAt(stripped, end)) &&
        !Str.startsWith("\\u", end)(stripped));
    if (leftOk && rightOk) return true;
    offset = pos + 1;
  }
  return false;
};

const evaluateEntry = (
  entry: CacheScopeEntry,
  scope: CacheScopeProfile,
  dimMap: ReadonlyMap<string, CacheScopeDimension>,
  violations: Array<CacheScopeKeyFinding>,
  sourceMap?: ReadonlyMap<string, string | null>
): boolean => {
  const add = evalOps.makeEntryAdder(entry, violations);
  const requiredSet = new Set(scope.requiredDimensions);
  const { sortedComps, compByName, compByDim, shadowedDims, duplicateNames } =
    evalOps.indexEntryComponents(entry, dimMap, violations);

  const templateOmittedNames = new Set<string>();
  const templateShadowedNames = new Set<string>();

  if (entry.encoding === "delimiter" && entry.delimiter === undefined) {
    add("missing-delimiter", sOps.entryMsg.missingDelim(entry.id));
  }

  if (entry.delimiter !== undefined) {
    for (const comp of sortedComps) {
      if (
        comp.constantValue !== undefined &&
        Str.includes(entry.delimiter)(comp.constantValue)
      ) {
        add(
          "delimiter-collision-hazard",
          sOps.entryMsg.constDelim(comp.name, entry.id, entry.delimiter),
          { symbol: comp.name }
        );
      }
    }
  }

  if (entry.encoding === "raw-concat" && sortedComps.length >= 2) {
    add(
      "delimiter-collision-hazard",
      sOps.entryMsg.rawConcat(entry.id, sortedComps.length)
    );
  }

  if (entry.template !== undefined) {
    const parsedTpl = parseTemplate(entry.template);
    if (!parsedTpl.ok) {
      add("ambiguous-template", `Entry ${entry.id}: ${parsedTpl.reason}`);
    } else {
      const seenPlaceholders = new Set<string>();
      for (const ph of parsedTpl.placeholders) {
        evalOps.checkUnknownPlaceholder(entry, compByName, ph, add);
        if (seenPlaceholders.has(ph)) {
          templateShadowedNames.add(ph);
          add("shadowed-discriminator", lexOps.msg.dupPh(entry.id, ph), {
            symbol: ph,
          });
        }
        seenPlaceholders.add(ph);
      }

      if (parsedTpl.placeholders.length >= 2) {
        for (const gap of parsedTpl.gaps) {
          if (entry.encoding === "delimiter") {
            if (
              gap === "" ||
              (entry.delimiter !== undefined &&
                !Str.includes(entry.delimiter)(gap))
            ) {
              add(
                "delimiter-collision-hazard",
                sOps.entryMsg.lackDelimGap(entry.id)
              );
              break;
            }
          } else if (evalOps.checkNonDelimiterGap(entry, gap, add)) break;
        }
      }

      evalOps.checkTemplateOmitted({
        entry,
        sortedComps,
        seenPlaceholders,
        requiredSet,
        templateOmittedNames,
        violations,
      });
    }
  }

  for (const dimName of sortStrings(Arr.dedupe(scope.requiredDimensions))) {
    const bindings = compByDim.get(dimName);
    if (bindings === undefined || bindings.length === 0) {
      add(
        "missing-discriminator",
        lexOps.msg.omitDim(entry.id, dimName, entry.scopeId),
        { dimension: dimName }
      );
      continue;
    }
    const allConstant = Arr.every(bindings, (b) => b.binding === "constant");
    const anyConstant = Arr.some(bindings, (b) => b.binding === "constant");
    if (allConstant || anyConstant) {
      add(
        "hardcoded-discriminator",
        lexOps.msg.hardcodedDim(entry.id, dimName),
        {
          dimension: dimName,
        }
      );
      continue;
    }
    evalOps.checkSingleOmittedTemplate({
      entry,
      dimName,
      bindings,
      templateOmittedNames,
      add,
    });
  }

  const { validDynamicComponents, validRoles } =
    evalOps.collectValidDynamicAndRoles({
      sortedComps,
      duplicateNames,
      templateOmittedNames,
      templateShadowedNames,
      shadowedDims,
      dimMap,
    });

  if (entry.kind === "cache-key" && sortedComps.length === 0) {
    add("malformed-entry", lexOps.msg.emptyCache(entry.id));
  }

  if (entry.kind === "dedup-fingerprint") {
    const transitions = entry.stateTransitions;
    if (transitions !== undefined) {
      if (transitions.length === 0) {
        add("malformed-entry", lexOps.msg.emptyTrans(entry.id));
      } else {
        const {
          sortedTransitions,
          hasOppositeSignSeverity,
          hasDistinctExplicitSign,
          hasDistinctSeverity,
          hasNonPolaritySeverityDiff,
        } = evalOps.analyzeTransitions(entry, transitions, violations);

        if (
          (hasDistinctSeverity || hasDistinctExplicitSign) &&
          validDynamicComponents.length === 0
        ) {
          add("constant-dedup-fingerprint", sOps.entryMsg.constDedup(entry.id));
        } else {
          if (hasDistinctExplicitSign && !validRoles.has("sign")) {
            add("sign-blind-fingerprint", sOps.entryMsg.signBlind(entry.id));
          }

          if (hasNonPolaritySeverityDiff && !validRoles.has("severity")) {
            add("severity-blind-fingerprint", sOps.entryMsg.sevBlind(entry.id));
          }

          if (
            hasOppositeSignSeverity &&
            !validRoles.has("severity") &&
            (!validRoles.has("sign") ||
              hasUnseparatedOppositeSeverity(sortedTransitions))
          ) {
            add("severity-blind-fingerprint", sOps.entryMsg.oppBlind(entry.id));
          }
        }
      }
    }
  }

  let checkedSource = false;
  if (sourceMap !== undefined && entry.source !== undefined) {
    checkedSource = true;
    const spec = entry.source;
    const content = sourceMap.get(spec.path) ?? null;
    if (content === null) {
      add("unresolved-source", lexOps.msg.unresolvedSrc(spec.path, entry.id), {
        symbol: spec.path,
      });
    } else {
      const codeOnly = stripComments(content, spec.target, true);
      const codeAndStrings = stripComments(content, spec.target, false);
      if (
        spec.builderSymbol !== undefined &&
        !containsSymbol(codeOnly, spec.builderSymbol)
      ) {
        add(
          "unwired-builder-symbol",
          lexOps.msg.unwiredBuilder(spec.builderSymbol, spec.path),
          { symbol: spec.builderSymbol }
        );
      }
      evalOps.checkRequiredSymbolsInSource({
        entry,
        spec,
        codeOnly,
        containsSymbol,
        violations,
      });
      const checkedSourceDims = new Set<string>();
      for (const dimName of sortStrings(Arr.dedupe(scope.requiredDimensions))) {
        const bindings = compByDim.get(dimName);
        const first = bindings?.[0];
        if (first === undefined || first.binding !== "dynamic") continue;
        checkedSourceDims.add(dimName);
        const sym = first.sourceSymbol ?? first.name;
        if (!containsSymbol(codeOnly, sym)) {
          add(
            "source-missing-discriminator",
            sOps.entryMsg.srcMissing(dimName, sym, spec.path),
            { dimension: dimName, symbol: sym }
          );
        }
      }
      for (const comp of validDynamicComponents) {
        if (
          comp.dimension === undefined ||
          checkedSourceDims.has(comp.dimension)
        )
          continue;
        const dim = dimMap.get(comp.dimension);
        if (
          dim === undefined ||
          (dim.role !== "severity" && dim.role !== "sign")
        )
          continue;
        const sym = comp.sourceSymbol ?? comp.name;
        if (!containsSymbol(codeOnly, sym)) {
          add(
            "source-missing-discriminator",
            sOps.entryMsg.srcMissing(comp.dimension, sym, spec.path),
            { dimension: comp.dimension, symbol: sym }
          );
        }
      }
      if (spec.forbiddenLiterals !== undefined) {
        for (const lit of sortStrings(Arr.dedupe(spec.forbiddenLiterals))) {
          if (Str.includes(lit)(codeAndStrings)) {
            add(
              "source-hardcoded-discriminator",
              lexOps.msg.forbiddenLit(canonicalJson(lit), spec.path),
              { symbol: lit }
            );
          }
        }
      }
    }
  }

  return checkedSource;
};

const evaluateDecoded = (
  input: CacheScopeKeyInput,
  sources?: ReadonlyArray<CacheScopeKeySource>
): CacheScopeKeyVerdict => {
  if (sources !== undefined) {
    if (sources.length > MAX_CACHE_SCOPE_SOURCE_SPECS)
      return sOps.refuseWithSeamId(
        `Source count must not exceed ${String(MAX_CACHE_SCOPE_SOURCE_SPECS)}`,
        input.seamId
      );
    if (!kit.uniqueBy(sources, (s) => s.path))
      return sOps.refuseWithSeamId("Source paths must be unique", input.seamId);
    if (
      Arr.some(
        sources,
        (s) =>
          !isNonBlankWellFormed(s.path) ||
          (s.content !== null &&
            (!s.content.isWellFormed() ||
              s.content.length > MAX_CACHE_SCOPE_SOURCE_CHARS))
      )
    )
      return sOps.refuseWithSeamId(
        "Source paths and contents must be well-formed UTF-16 within size cap",
        input.seamId
      );
  }

  const violations: Array<CacheScopeKeyFinding> = [];
  const grouped = evalOps.groupDimensionsAndScopes({
    dimensions: input.dimensions,
    scopes: input.scopes,
    entries: input.entries,
    canonicalScopeKey,
    canonicalEntryKey,
    violations,
  });

  return evalOps.finishEvaluateDecoded({
    seamId: input.seamId,
    inputDigest: computeCacheScopeKeyInputDigest(input),
    sources,
    ...grouped,
    violations,
    evaluateEntry,
  });
};

const evaluateRaw = (
  raw: unknown,
  sources?: ReadonlyArray<CacheScopeKeySource>
): CacheScopeKeyVerdict => {
  const decoded = decodeCacheScopeKeyInput(raw);
  if (Result.isFailure(decoded))
    return sOps.refuseWithSeamId(
      `Invalid cache-scope-key input: ${decoded.failure.message}`,
      extractSeamId(raw)
    );
  return evaluateDecoded(decoded.success, sources);
};

export const evaluateCacheScopeKeySeam = (raw: unknown): CacheScopeKeyVerdict =>
  evaluateRaw(raw);

export const evaluateCacheScopeKeySeamWithSources = (input: {
  readonly input: unknown;
  readonly sources: ReadonlyArray<CacheScopeKeySource>;
}): CacheScopeKeyVerdict => evaluateRaw(input.input, input.sources);

export const evaluateCacheScopeKeySeamJson = (
  raw: string
): CacheScopeKeyVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed))
    return refuseCacheScopeKey(parsed.failure.message);
  return evaluateCacheScopeKeySeam(parsed.success);
};
