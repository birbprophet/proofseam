import * as Arr from "effect/Array";
import * as Result from "effect/Result";

import { canonicalJson } from "../receipt.ts";
import { kit } from "../text.ts";
import { cmpOps as Cmp, type CompareResult } from "./compare.ts";
import { evalOps as Ev, type ExtractedItem } from "./eval-helpers.ts";
import { extractOps } from "./extract.ts";
import {
  canonicalSymbol,
  computeConfigParityInputDigest,
  type ConfigParityVerdict,
  decodeConfigParityInput,
} from "./input.ts";
import * as Sch from "./schema.ts";

const { MAX_CONFIG_PARITY_SOURCE_CHARS } = Sch;
const { wireDiagnostic, wireValues } = Cmp;
const { canonicalSelectorIdentity, extractBindingValue } = extractOps;

const typeMismatchResult = (
  expected: Sch.ParityValue,
  actual: Sch.ParityValue
): CompareResult => {
  if (expected.kind === actual.kind)
    return { ok: false, code: "type-mismatch", message: "" };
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
