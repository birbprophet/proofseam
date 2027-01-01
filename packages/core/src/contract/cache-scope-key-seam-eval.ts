import * as Arr from "effect/Array";

import {
  cacheScopeLexOps as lexOps,
  expectedPolaritySign,
} from "./cache-scope-key-seam-lex.ts";
import {
  type AlertStateTransition,
  buildVerdict,
  type CacheKeyComponent,
  type CacheScopeDimension,
  type CacheScopeDimensionRole,
  type CacheScopeEntry,
  type CacheScopeKeyFinding,
  type CacheScopeKeySource,
  type CacheScopeKeyVerdictShape,
  type CacheScopeKeyViolationCode,
  type CacheScopeProfile,
  type CacheScopeSourceSpec,
  canonicalComponentKey,
  canonicalDimensionKey,
  canonicalTransitionKey,
  computeCacheScopeKeySourcesDigest,
  sortStrings,
} from "./cache-scope-key-seam-schema.ts";
import { kit, type Sha256Digest as H } from "./text.ts";

const indexEntryComponents = (
  entry: CacheScopeEntry,
  dimMap: ReadonlyMap<string, CacheScopeDimension>,
  violations: Array<CacheScopeKeyFinding>
): {
  readonly sortedComps: ReadonlyArray<CacheKeyComponent>;
  readonly compByName: ReadonlyMap<string, ReadonlyArray<CacheKeyComponent>>;
  readonly compByDim: ReadonlyMap<string, ReadonlyArray<CacheKeyComponent>>;
  readonly shadowedDims: ReadonlySet<string>;
  readonly duplicateNames: ReadonlySet<string>;
} => {
  const compByName = new Map<string, Array<CacheKeyComponent>>();
  const compByDim = new Map<string, Array<CacheKeyComponent>>();
  const sortedComps = kit.sortBy(entry.components, canonicalComponentKey);

  for (const comp of sortedComps) {
    const byName = compByName.get(comp.name);
    if (byName === undefined) compByName.set(comp.name, [comp]);
    else byName.push(comp);

    if (comp.binding === "constant" && comp.constantValue === undefined) {
      violations.push({
        code: "malformed-entry",
        entryId: entry.id,
        scopeId: entry.scopeId,
        symbol: comp.name,
        message: `Constant component ${comp.name} in ${entry.id} must declare constantValue`,
      });
    }
    if (comp.binding === "dynamic" && comp.constantValue !== undefined) {
      violations.push({
        code: "malformed-entry",
        entryId: entry.id,
        scopeId: entry.scopeId,
        symbol: comp.name,
        message: `Dynamic component ${comp.name} in ${entry.id} must not declare constantValue`,
      });
    }

    if (comp.dimension !== undefined) {
      if (!dimMap.has(comp.dimension)) {
        violations.push({
          code: "unknown-dimension",
          entryId: entry.id,
          scopeId: entry.scopeId,
          dimension: comp.dimension,
          symbol: comp.name,
          message: `Component ${comp.name} in ${entry.id} references undeclared dimension ${comp.dimension}`,
        });
      }
      const byDim = compByDim.get(comp.dimension);
      if (byDim === undefined) compByDim.set(comp.dimension, [comp]);
      else byDim.push(comp);
    }
  }

  const shadowedDims = new Set<string>();
  const duplicateNames = new Set<string>();
  for (const [compName, group] of compByName) {
    if (group.length > 1) {
      duplicateNames.add(compName);
      for (const comp of group) {
        if (comp.dimension !== undefined) shadowedDims.add(comp.dimension);
      }
      violations.push({
        code: "shadowed-discriminator",
        entryId: entry.id,
        scopeId: entry.scopeId,
        symbol: compName,
        message: `Entry ${entry.id} declares duplicate component name ${compName}`,
      });
    }
  }

  for (const [dimName, group] of compByDim) {
    if (group.length > 1) {
      shadowedDims.add(dimName);
      violations.push({
        code: "shadowed-discriminator",
        entryId: entry.id,
        scopeId: entry.scopeId,
        dimension: dimName,
        message: `Entry ${entry.id} binds dimension ${dimName} multiple times without distinct binding`,
      });
    }
  }

  return { sortedComps, compByName, compByDim, shadowedDims, duplicateNames };
};

const analyzeTransitions = (
  entry: CacheScopeEntry,
  transitions: ReadonlyArray<AlertStateTransition>,
  violations: Array<CacheScopeKeyFinding>
): {
  readonly sortedTransitions: ReadonlyArray<AlertStateTransition>;
  readonly hasOppositeSignSeverity: boolean;
  readonly hasDistinctExplicitSign: boolean;
  readonly hasDistinctSeverity: boolean;
  readonly hasNonPolaritySeverityDiff: boolean;
} => {
  const sortedTransitions = kit.sortBy(transitions, canonicalTransitionKey);
  const seenStates = new Set<string>();
  const duplicateStates = new Set<string>();
  for (const t of sortedTransitions) {
    if (seenStates.has(t.state)) duplicateStates.add(t.state);
    seenStates.add(t.state);
  }
  for (const state of sortStrings(Arr.fromIterable(duplicateStates))) {
    violations.push({
      code: "duplicate-transition",
      entryId: entry.id,
      scopeId: entry.scopeId,
      symbol: state,
      message: `Alert dedup entry ${entry.id} declares duplicate state transition ${state}`,
    });
  }

  for (const t of sortedTransitions) {
    const expectedSign = expectedPolaritySign(t.severity);
    if (
      t.sign !== undefined &&
      expectedSign !== undefined &&
      t.sign !== expectedSign
    ) {
      violations.push({
        code: "malformed-entry",
        entryId: entry.id,
        scopeId: entry.scopeId,
        symbol: t.state,
        message: `Alert dedup entry ${entry.id} transition ${t.state} declares contradictory severity ${t.severity} and sign ${t.sign}`,
      });
    }
  }

  const severities = Arr.dedupe(Arr.map(sortedTransitions, (t) => t.severity));
  const severitySet = new Set(severities);
  const hasOppositeSignSeverity =
    (severitySet.has("surplus") && severitySet.has("deficit")) ||
    (severitySet.has("positive") && severitySet.has("negative"));
  const explicitSigns = Arr.dedupe(
    Arr.flatMap(sortedTransitions, (t) =>
      t.sign === undefined ? [] : [t.sign]
    )
  );
  const hasMixedSignPresence =
    Arr.some(sortedTransitions, (t) => t.sign !== undefined) &&
    Arr.some(sortedTransitions, (t) => t.sign === undefined);
  const hasDistinctExplicitSign =
    explicitSigns.length >= 2 || hasMixedSignPresence;
  const hasDistinctSeverity = severities.length >= 2;
  const hasNonPolaritySeverityDiff =
    hasDistinctSeverity &&
    !(
      severities.length === 2 &&
      severities[0] !== undefined &&
      severities[1] !== undefined &&
      lexOps.isOppositeSignSeverityPair(severities[0], severities[1])
    );

  return {
    sortedTransitions,
    hasOppositeSignSeverity,
    hasDistinctExplicitSign,
    hasDistinctSeverity,
    hasNonPolaritySeverityDiff,
  };
};

const groupDimensionsAndScopes = (args: {
  readonly dimensions: ReadonlyArray<CacheScopeDimension>;
  readonly scopes: ReadonlyArray<CacheScopeProfile>;
  readonly entries: ReadonlyArray<CacheScopeEntry>;
  readonly canonicalScopeKey: (s: CacheScopeProfile) => string;
  readonly canonicalEntryKey: (e: CacheScopeEntry) => string;
  readonly violations: Array<CacheScopeKeyFinding>;
}): {
  readonly dimGroups: ReadonlyMap<string, ReadonlyArray<CacheScopeDimension>>;
  readonly dimMap: ReadonlyMap<string, CacheScopeDimension>;
  readonly scopeGroups: ReadonlyMap<string, ReadonlyArray<CacheScopeProfile>>;
  readonly scopeMap: ReadonlyMap<string, CacheScopeProfile>;
  readonly entryGroups: ReadonlyMap<string, ReadonlyArray<CacheScopeEntry>>;
} => {
  const { dimensions, scopes, entries, violations } = args;
  if (dimensions.length === 0) {
    violations.push({
      code: "empty-dimensions",
      entryId: "<none>",
      scopeId: "<none>",
      message: "At least one scope discriminator dimension is required",
    });
  }
  if (scopes.length === 0) {
    violations.push({
      code: "empty-scopes",
      entryId: "<none>",
      scopeId: "<none>",
      message: "At least one scope profile is required",
    });
  }
  if (entries.length === 0) {
    violations.push({
      code: "empty-entries",
      entryId: "<none>",
      scopeId: "<none>",
      message: "At least one cache or dedup fingerprint entry is required",
    });
  }

  const sortedDimensions = kit.sortBy(dimensions, canonicalDimensionKey);
  const dimGroups = new Map<string, Array<CacheScopeDimension>>();
  for (const d of sortedDimensions) {
    const g = dimGroups.get(d.name);
    if (g === undefined) dimGroups.set(d.name, [d]);
    else g.push(d);
  }
  const dimMap = new Map<string, CacheScopeDimension>();
  for (const [name, group] of dimGroups) {
    const first = group[0];
    if (first === undefined) continue;
    if (group.length > 1) {
      violations.push({
        code: "duplicate-dimension",
        entryId: "<dimension>",
        scopeId: "<dimension>",
        dimension: name,
        message: `Duplicate dimension declaration: ${name}`,
      });
      continue;
    }
    dimMap.set(name, first);
  }

  const sortedScopes = kit.sortBy(scopes, args.canonicalScopeKey);
  const scopeGroups = new Map<string, Array<CacheScopeProfile>>();
  for (const s of sortedScopes) {
    const g = scopeGroups.get(s.id);
    if (g === undefined) scopeGroups.set(s.id, [s]);
    else g.push(s);
  }
  const scopeMap = new Map<string, CacheScopeProfile>();
  for (const [id, group] of scopeGroups) {
    const first = group[0];
    if (first === undefined) continue;
    if (group.length > 1) {
      violations.push({
        code: "duplicate-scope",
        entryId: "<scope>",
        scopeId: id,
        message: `Duplicate scope profile declaration: ${id}`,
      });
      continue;
    }
    if (!kit.uniqueBy(first.requiredDimensions, (d) => d)) {
      violations.push({
        code: "duplicate-dimension",
        entryId: "<scope>",
        scopeId: id,
        message: `Scope profile ${id} repeats a required dimension`,
      });
    }
    for (const dimName of sortStrings(Arr.dedupe(first.requiredDimensions))) {
      if (!dimMap.has(dimName)) {
        violations.push({
          code: "unknown-dimension",
          entryId: "<scope>",
          scopeId: id,
          dimension: dimName,
          message: `Scope profile ${id} requires undeclared dimension ${dimName}`,
        });
      }
    }
    scopeMap.set(id, first);
  }

  const sortedEntries = kit.sortBy(entries, args.canonicalEntryKey);
  const entryGroups = new Map<string, Array<CacheScopeEntry>>();
  for (const e of sortedEntries) {
    const g = entryGroups.get(e.id);
    if (g === undefined) entryGroups.set(e.id, [e]);
    else g.push(e);
  }

  return { dimGroups, dimMap, scopeGroups, scopeMap, entryGroups };
};

const checkTemplateOmitted = (args: {
  readonly entry: CacheScopeEntry;
  readonly sortedComps: ReadonlyArray<CacheKeyComponent>;
  readonly seenPlaceholders: ReadonlySet<string>;
  readonly requiredSet: ReadonlySet<string>;
  readonly templateOmittedNames: Set<string>;
  readonly violations: Array<CacheScopeKeyFinding>;
}): void => {
  for (const comp of args.sortedComps) {
    if (comp.binding === "dynamic" && !args.seenPlaceholders.has(comp.name)) {
      args.templateOmittedNames.add(comp.name);
      if (comp.dimension === undefined || !args.requiredSet.has(comp.dimension))
        args.violations.push({
          code: "ambiguous-template",
          entryId: args.entry.id,
          scopeId: args.entry.scopeId,
          symbol: comp.name,
          message: `Template in ${args.entry.id} omits declared dynamic component ${comp.name}`,
        });
    }
  }
};

const collectValidDynamicAndRoles = (args: {
  readonly sortedComps: ReadonlyArray<CacheKeyComponent>;
  readonly duplicateNames: ReadonlySet<string>;
  readonly templateOmittedNames: ReadonlySet<string>;
  readonly templateShadowedNames: ReadonlySet<string>;
  readonly shadowedDims: ReadonlySet<string>;
  readonly dimMap: ReadonlyMap<string, CacheScopeDimension>;
}): {
  readonly validDynamicComponents: ReadonlyArray<CacheKeyComponent>;
  readonly validRoles: ReadonlySet<CacheScopeDimensionRole>;
} => {
  const validDynamicComponents = Arr.filter(
    args.sortedComps,
    (c) =>
      c.binding === "dynamic" &&
      !args.duplicateNames.has(c.name) &&
      !args.templateOmittedNames.has(c.name) &&
      !args.templateShadowedNames.has(c.name) &&
      (c.dimension === undefined || !args.shadowedDims.has(c.dimension))
  );
  const validRoles = new Set<CacheScopeDimensionRole>();
  for (const comp of validDynamicComponents) {
    if (comp.dimension === undefined) continue;
    const dim = args.dimMap.get(comp.dimension);
    if (dim !== undefined) validRoles.add(dim.role);
  }
  return { validDynamicComponents, validRoles };
};

const checkRequiredSymbolsInSource = (args: {
  readonly entry: CacheScopeEntry;
  readonly spec: CacheScopeSourceSpec;
  readonly codeOnly: string;
  readonly containsSymbol: (stripped: string, sym: string) => boolean;
  readonly violations: Array<CacheScopeKeyFinding>;
}): void => {
  if (args.spec.requiredSymbols === undefined) return;
  for (const sym of sortStrings(Arr.dedupe(args.spec.requiredSymbols))) {
    if (!args.containsSymbol(args.codeOnly, sym)) {
      args.violations.push({
        code: "source-missing-discriminator",
        entryId: args.entry.id,
        scopeId: args.entry.scopeId,
        symbol: sym,
        message: `Required symbol ${sym} is not referenced outside comments/strings in ${args.spec.path}`,
      });
    }
  }
};

const evaluateEntryGroups = (args: {
  readonly entryGroups: ReadonlyMap<string, ReadonlyArray<CacheScopeEntry>>;
  readonly scopeMap: ReadonlyMap<string, CacheScopeProfile>;
  readonly dimMap: ReadonlyMap<string, CacheScopeDimension>;
  readonly sourceMap: ReadonlyMap<string, string | null> | undefined;
  readonly violations: Array<CacheScopeKeyFinding>;
  readonly evaluateEntry: (
    entry: CacheScopeEntry,
    scope: CacheScopeProfile,
    dimMap: ReadonlyMap<string, CacheScopeDimension>,
    violations: Array<CacheScopeKeyFinding>,
    sourceMap?: ReadonlyMap<string, string | null>
  ) => boolean;
}): {
  readonly cacheKeys: number;
  readonly dedupFingerprints: number;
  readonly checkedSources: number;
  readonly checkedEntryIds: ReadonlyArray<string>;
} => {
  let cacheKeys = 0;
  let dedupFingerprints = 0;
  let checkedSources = 0;
  const checkedEntryIds: Array<string> = [];

  for (const [id, group] of args.entryGroups) {
    checkedEntryIds.push(id);
    const first = group[0];
    if (first === undefined) continue;
    if (group.length > 1) {
      args.violations.push({
        code: "duplicate-entry",
        entryId: id,
        scopeId: first.scopeId,
        message: `Duplicate cache or dedup entry declaration: ${id}`,
      });
      continue;
    }
    if (first.kind === "cache-key") cacheKeys += 1;
    else dedupFingerprints += 1;

    const scope = args.scopeMap.get(first.scopeId);
    if (scope === undefined) {
      args.violations.push({
        code: "unknown-scope",
        entryId: id,
        scopeId: first.scopeId,
        message: `Entry ${id} references undeclared scope profile ${first.scopeId}`,
      });
      continue;
    }

    if (
      args.evaluateEntry(
        first,
        scope,
        args.dimMap,
        args.violations,
        args.sourceMap
      )
    )
      checkedSources += 1;
  }

  return { cacheKeys, dedupFingerprints, checkedSources, checkedEntryIds };
};

const makeEntryAdder =
  (entry: CacheScopeEntry, violations: Array<CacheScopeKeyFinding>) =>
  (
    code: CacheScopeKeyViolationCode,
    message: string,
    extra?: { readonly dimension?: string; readonly symbol?: string }
  ): void => {
    violations.push({
      code,
      entryId: entry.id,
      scopeId: entry.scopeId,
      ...extra,
      message,
    });
  };

const checkNonDelimiterGap = (
  entry: CacheScopeEntry,
  gap: string,
  add: (code: CacheScopeKeyViolationCode, message: string) => void
): boolean => {
  if (
    entry.encoding !== "canonical-json" &&
    entry.encoding !== "length-prefixed" &&
    gap === ""
  ) {
    add(
      "delimiter-collision-hazard",
      `Template in ${entry.id} concatenates adjacent placeholders without a separator`
    );
    return true;
  }
  return false;
};

const checkSingleOmittedTemplate = (args: {
  readonly entry: CacheScopeEntry;
  readonly dimName: string;
  readonly bindings: ReadonlyArray<CacheKeyComponent>;
  readonly templateOmittedNames: ReadonlySet<string>;
  readonly add: (
    code: CacheScopeKeyViolationCode,
    message: string,
    extra?: { readonly dimension?: string; readonly symbol?: string }
  ) => void;
}): void => {
  const single = args.bindings[0];
  if (
    single !== undefined &&
    args.bindings.length === 1 &&
    args.templateOmittedNames.has(single.name)
  ) {
    args.add(
      "missing-discriminator",
      `Template in ${args.entry.id} omits required discriminator ${args.dimName} (component ${single.name})`,
      { dimension: args.dimName, symbol: single.name }
    );
  }
};

const finishEvaluateDecoded = (args: {
  readonly seamId: string;
  readonly inputDigest: H;
  readonly sources: ReadonlyArray<CacheScopeKeySource> | undefined;
  readonly dimGroups: ReadonlyMap<string, ReadonlyArray<CacheScopeDimension>>;
  readonly dimMap: ReadonlyMap<string, CacheScopeDimension>;
  readonly scopeGroups: ReadonlyMap<string, ReadonlyArray<CacheScopeProfile>>;
  readonly scopeMap: ReadonlyMap<string, CacheScopeProfile>;
  readonly entryGroups: ReadonlyMap<string, ReadonlyArray<CacheScopeEntry>>;
  readonly violations: Array<CacheScopeKeyFinding>;
  readonly evaluateEntry: (
    entry: CacheScopeEntry,
    scope: CacheScopeProfile,
    dimMap: ReadonlyMap<string, CacheScopeDimension>,
    violations: Array<CacheScopeKeyFinding>,
    sourceMap?: ReadonlyMap<string, string | null>
  ) => boolean;
}): CacheScopeKeyVerdictShape => {
  const sourceMap =
    args.sources === undefined
      ? undefined
      : new Map(Arr.map(args.sources, (s) => [s.path, s.content] as const));
  const { cacheKeys, dedupFingerprints, checkedSources, checkedEntryIds } =
    evaluateEntryGroups({
      entryGroups: args.entryGroups,
      scopeMap: args.scopeMap,
      dimMap: args.dimMap,
      sourceMap,
      violations: args.violations,
      evaluateEntry: args.evaluateEntry,
    });
  return buildVerdict({
    seamId: args.seamId,
    inputDigest: args.inputDigest,
    sourcesDigest:
      args.sources === undefined
        ? null
        : computeCacheScopeKeySourcesDigest(args.sources),
    checkedDimensions: Arr.fromIterable(args.dimGroups.keys()),
    checkedScopes: Arr.fromIterable(args.scopeGroups.keys()),
    checkedEntries: checkedEntryIds,
    totals: {
      dimensions: args.dimGroups.size,
      scopes: args.scopeGroups.size,
      entries: args.entryGroups.size,
      cacheKeys,
      dedupFingerprints,
      checkedSources,
    },
    violations: args.violations,
  });
};

const checkUnknownPlaceholder = (
  entry: CacheScopeEntry,
  compByName: ReadonlyMap<string, ReadonlyArray<CacheKeyComponent>>,
  ph: string,
  add: (
    code: CacheScopeKeyViolationCode,
    message: string,
    extra?: { readonly dimension?: string; readonly symbol?: string }
  ) => void
): void => {
  if (!compByName.has(ph))
    add(
      "ambiguous-template",
      `Template in ${entry.id} references unknown component \${${ph}}`,
      { symbol: ph }
    );
};

export const cacheScopeEvalOps = {
  indexEntryComponents,
  analyzeTransitions,
  groupDimensionsAndScopes,
  checkTemplateOmitted,
  collectValidDynamicAndRoles,
  checkRequiredSymbolsInSource,
  evaluateEntryGroups,
  makeEntryAdder,
  checkNonDelimiterGap,
  checkSingleOmittedTemplate,
  finishEvaluateDecoded,
  checkUnknownPlaceholder,
};
