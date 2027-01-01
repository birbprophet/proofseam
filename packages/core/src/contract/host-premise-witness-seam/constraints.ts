import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import type * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "../receipt.ts";
import { digestOf, Sha256Digest as H, kit, sha256Digest } from "../text.ts";
import { assumedExprOps } from "./assumed-expr.ts";
import {
  canonicalRationalKey,
  type ExactRational,
  sortStrings,
} from "./constants.ts";
import type {
  CompletenessPremiseDeclaration,
  HostPremiseWitnessSource,
  RefinementObservationSpec,
  RefinementTargetSpec,
} from "./schema.ts";

export type ParamVal =
  | { readonly kind: "number"; readonly value: string }
  | { readonly kind: "string"; readonly value: string }
  | { readonly kind: "boolean"; readonly value: boolean };

export type ConstraintShape =
  | { readonly kind: "eq"; readonly expected: ParamVal }
  | { readonly kind: "gte" | "gt" | "lte" | "lt"; readonly bound: string }
  | {
      readonly kind: "range";
      readonly min: string;
      readonly max: string;
      readonly minInclusive: boolean;
      readonly maxInclusive: boolean;
    }
  | { readonly kind: "one-of"; readonly values: ReadonlyArray<ParamVal> };

export interface FixtureShape {
  readonly fixtureId: string;
  readonly parameter: string;
  readonly cluster: string;
  readonly slotOrBlock: number;
  readonly snapshotHash: H;
  readonly recordedValue: ParamVal;
  readonly sourceUrl?: string;
  readonly maxAgeSlots?: number;
}

export interface HostPremiseShape {
  readonly premiseId: string;
  readonly parameter: string;
  readonly constraint: ConstraintShape;
  readonly assumedExpression: string;
  readonly witnessFixtureId?: string;
}

export interface CatalogEntryShape {
  readonly theorem: string;
  readonly premise: string;
  readonly conclusion: string;
  readonly verified: boolean;
  readonly usesSorry: boolean;
  readonly axioms: ReadonlyArray<string>;
  readonly dependsOn?: ReadonlyArray<string>;
  readonly sourcePath?: string;
}

export interface TheoremEntryShape {
  readonly theorem: string;
  readonly sourcePath?: string;
  readonly hostPremises: ReadonlyArray<HostPremiseShape>;
  readonly assumedHostConstants?: ReadonlyArray<string>;
  readonly completenessPremises: ReadonlyArray<CompletenessPremiseDeclaration>;
  readonly target?: RefinementTargetSpec;
}

export interface InputShape {
  readonly schemaVersion: string;
  readonly seamId: string;
  readonly referenceSlot?: number;
  readonly maxFixtureAgeSlots?: number;
  readonly fixtures: ReadonlyArray<FixtureShape>;
  readonly theoremCatalog: ReadonlyArray<CatalogEntryShape>;
  readonly theorems: ReadonlyArray<TheoremEntryShape>;
}

export type ConstraintEvalOutcome =
  | { readonly _tag: "satisfied" }
  | { readonly _tag: "type-mismatch"; readonly message: string }
  | { readonly _tag: "unsatisfied"; readonly message: string };

const makeConstraintOps = (
  parseExactRational: (raw: string) => ExactRational | null,
  compareRationals: (a: ExactRational, b: ExactRational) => number,
  canonicalCatalogEntry: (e: CatalogEntryShape) => S.JsonObject
) => {
  const canonicalValue = (v: ParamVal) => {
    if (v.kind === "number") {
      const r = parseExactRational(v.value);
      return {
        kind: "number" as const,
        value: r === null ? v.value : canonicalRationalKey(r),
      };
    }
    return { kind: v.kind, value: v.value };
  };

  const valueCanonicalKey = (v: ParamVal): string =>
    canonicalJson(canonicalValue(v));

  const canonicalConstraint = (c: ConstraintShape) => {
    switch (c.kind) {
      case "eq":
        return { kind: c.kind, expected: canonicalValue(c.expected) };
      case "gte":
      case "gt":
      case "lte":
      case "lt": {
        const r = parseExactRational(c.bound);
        return {
          kind: c.kind,
          bound: r === null ? c.bound : canonicalRationalKey(r),
        };
      }
      case "range": {
        const minR = parseExactRational(c.min);
        const maxR = parseExactRational(c.max);
        return {
          kind: c.kind,
          min: minR === null ? c.min : canonicalRationalKey(minR),
          max: maxR === null ? c.max : canonicalRationalKey(maxR),
          minInclusive: c.minInclusive,
          maxInclusive: c.maxInclusive,
        };
      }
      case "one-of":
        return {
          kind: c.kind,
          values: kit.sortBy(Arr.map(c.values, canonicalValue), (v) =>
            canonicalJson(v)
          ),
        };
    }
  };

  const canonicalFixture = (f: FixtureShape) => ({
    fixtureId: f.fixtureId,
    parameter: f.parameter,
    cluster: f.cluster,
    slotOrBlock: f.slotOrBlock,
    snapshotHash: f.snapshotHash,
    recordedValue: canonicalValue(f.recordedValue),
    ...(f.sourceUrl === undefined ? {} : { sourceUrl: f.sourceUrl }),
    ...(f.maxAgeSlots === undefined ? {} : { maxAgeSlots: f.maxAgeSlots }),
  });

  const canonicalFixtureKey = (f: FixtureShape): string =>
    canonicalJson([f.fixtureId, canonicalJson(canonicalFixture(f))]);

  const canonicalHostPremise = (p: HostPremiseShape) => ({
    premiseId: p.premiseId,
    parameter: p.parameter,
    constraint: canonicalConstraint(p.constraint),
    assumedExpression: p.assumedExpression,
    ...(p.witnessFixtureId === undefined
      ? {}
      : { witnessFixtureId: p.witnessFixtureId }),
  });

  const canonicalHostPremiseKey = (p: HostPremiseShape): string =>
    canonicalJson([p.premiseId, canonicalJson(canonicalHostPremise(p))]);

  const canonicalCompleteness = (p: CompletenessPremiseDeclaration) => ({
    premiseId: p.premiseId,
    predicate: p.predicate,
    topLevelInvariant: p.topLevelInvariant,
    ...(p.dischargingTheorem === undefined
      ? {}
      : { dischargingTheorem: p.dischargingTheorem }),
  });

  const canonicalCompletenessKey = (
    p: CompletenessPremiseDeclaration
  ): string =>
    canonicalJson([p.premiseId, canonicalJson(canonicalCompleteness(p))]);

  const canonicalCatalogKey = (e: CatalogEntryShape): string =>
    canonicalJson([e.theorem, canonicalJson(canonicalCatalogEntry(e))]);

  const canonicalObservation = (o: RefinementObservationSpec) => ({
    stateRole: o.stateRole,
    stateVar: o.stateVar,
    phase: o.phase,
    expression: o.expression,
  });

  const canonicalTarget = (t: RefinementTargetSpec) => ({
    expectedLoweredVar: t.expectedLoweredVar,
    abstractVar: t.abstractVar,
    ...(t.observedLhs === undefined
      ? {}
      : { observedLhs: canonicalObservation(t.observedLhs) }),
    ...(t.observedRhs === undefined
      ? {}
      : { observedRhs: canonicalObservation(t.observedRhs) }),
    conclusionSignature: t.conclusionSignature,
  });

  const canonicalTheorem = (t: TheoremEntryShape) => ({
    theorem: t.theorem,
    ...(t.sourcePath === undefined ? {} : { sourcePath: t.sourcePath }),
    hostPremises: kit.sortBy(
      Arr.map(t.hostPremises, canonicalHostPremise),
      (p) => canonicalJson([p.premiseId, canonicalJson(p)])
    ),
    ...(t.assumedHostConstants === undefined
      ? {}
      : {
          assumedHostConstants: sortStrings(Arr.dedupe(t.assumedHostConstants)),
        }),
    completenessPremises: kit.sortBy(
      Arr.map(t.completenessPremises, canonicalCompleteness),
      (p) => canonicalJson([p.premiseId, canonicalJson(p)])
    ),
    ...(t.target === undefined ? {} : { target: canonicalTarget(t.target) }),
  });

  const canonicalTheoremKey = (t: TheoremEntryShape): string =>
    canonicalJson([t.theorem, canonicalJson(canonicalTheorem(t))]);

  const computeInputDigest = (input: InputShape): H =>
    digestOf("host-premise-witness-input/1", [
      canonicalJson({
        schemaVersion: input.schemaVersion,
        seamId: input.seamId,
        ...(input.referenceSlot === undefined
          ? {}
          : { referenceSlot: input.referenceSlot }),
        ...(input.maxFixtureAgeSlots === undefined
          ? {}
          : { maxFixtureAgeSlots: input.maxFixtureAgeSlots }),
        fixtures: kit.sortBy(Arr.map(input.fixtures, canonicalFixture), (f) =>
          canonicalJson([f.fixtureId, canonicalJson(f)])
        ),
        theoremCatalog: kit.sortBy(
          Arr.map(input.theoremCatalog, canonicalCatalogEntry),
          (c) =>
            canonicalJson([
              typeof c["theorem"] === "string" ? c["theorem"] : "",
              canonicalJson(c),
            ])
        ),
        theorems: kit.sortBy(Arr.map(input.theorems, canonicalTheorem), (t) =>
          canonicalJson([t.theorem, canonicalJson(t)])
        ),
      }),
    ]);

  const hostValuesEqual = (a: ParamVal, b: ParamVal): boolean => {
    if (a.kind !== b.kind) return false;
    if (a.kind === "number" && b.kind === "number") {
      const ar = parseExactRational(a.value);
      const br = parseExactRational(b.value);
      return ar !== null && br !== null && compareRationals(ar, br) === 0;
    }
    return a.value === b.value;
  };

  const evaluateConstraint = (
    constraint: ConstraintShape,
    recorded: ParamVal
  ): ConstraintEvalOutcome => {
    switch (constraint.kind) {
      case "eq":
        if (recorded.kind !== constraint.expected.kind)
          return {
            _tag: "type-mismatch",
            message: `Fixture kind ${recorded.kind} does not match expected kind ${constraint.expected.kind}`,
          };
        return hostValuesEqual(recorded, constraint.expected)
          ? { _tag: "satisfied" }
          : {
              _tag: "unsatisfied",
              message: `Recorded value ${String(recorded.value)} does not equal expected ${String(constraint.expected.value)}`,
            };
      case "gte":
      case "gt":
      case "lte":
      case "lt": {
        if (recorded.kind !== "number")
          return {
            _tag: "type-mismatch",
            message: `Numeric constraint ${constraint.kind} requires numeric fixture value, got ${recorded.kind}`,
          };
        const val = parseExactRational(recorded.value);
        const bound = parseExactRational(constraint.bound);
        if (val === null || bound === null)
          return {
            _tag: "unsatisfied",
            message: "Unable to parse exact rational value",
          };
        const cmp = compareRationals(val, bound);
        let ok = false;
        if (constraint.kind === "gte") ok = cmp >= 0;
        else if (constraint.kind === "gt") ok = cmp > 0;
        else if (constraint.kind === "lte") ok = cmp <= 0;
        else ok = cmp < 0;
        return ok
          ? { _tag: "satisfied" }
          : {
              _tag: "unsatisfied",
              message: `Recorded value ${recorded.value} fails constraint ${constraint.kind} ${constraint.bound}`,
            };
      }
      case "range": {
        if (recorded.kind !== "number")
          return {
            _tag: "type-mismatch",
            message: `Range constraint requires numeric fixture value, got ${recorded.kind}`,
          };
        const val = parseExactRational(recorded.value);
        const minR = parseExactRational(constraint.min);
        const maxR = parseExactRational(constraint.max);
        if (val === null || minR === null || maxR === null)
          return {
            _tag: "unsatisfied",
            message: "Unable to parse exact rational range value",
          };
        const cmpMin = compareRationals(val, minR);
        const cmpMax = compareRationals(val, maxR);
        const okMin = constraint.minInclusive ? cmpMin >= 0 : cmpMin > 0;
        const okMax = constraint.maxInclusive ? cmpMax <= 0 : cmpMax < 0;
        return okMin && okMax
          ? { _tag: "satisfied" }
          : {
              _tag: "unsatisfied",
              message: `Recorded value ${recorded.value} falls outside range ${constraint.minInclusive ? "[" : "("}${constraint.min}, ${constraint.max}${constraint.maxInclusive ? "]" : ")"}`,
            };
      }
      case "one-of": {
        const hasKind = Arr.some(
          constraint.values,
          (candidate) => candidate.kind === recorded.kind
        );
        if (!hasKind)
          return {
            _tag: "type-mismatch",
            message: `Fixture kind ${recorded.kind} does not match any allowed one-of value kind`,
          };
        return Arr.some(constraint.values, (candidate) =>
          hostValuesEqual(candidate, recorded)
        )
          ? { _tag: "satisfied" }
          : {
              _tag: "unsatisfied",
              message: `Recorded value ${String(recorded.value)} is not in allowed one-of set`,
            };
      }
    }
  };

  const checkAssumedExpressionMatchesConstraint =
    assumedExprOps.makeAssumedExprChecker(
      parseExactRational,
      compareRationals,
      hostValuesEqual,
      valueCanonicalKey
    );

  const sortInput = (input: InputShape) => ({
    sortedFixtures: kit.sortBy(input.fixtures, canonicalFixtureKey),
    sortedCatalog: kit.sortBy(input.theoremCatalog, canonicalCatalogKey),
    sortedTheorems: kit.sortBy(input.theorems, canonicalTheoremKey),
  });
  const sortHp = (t: TheoremEntryShape) =>
    kit.sortBy(t.hostPremises, canonicalHostPremiseKey);
  const sortCp = (t: TheoremEntryShape) =>
    kit.sortBy(t.completenessPremises, canonicalCompletenessKey);

  return {
    canonicalCatalogKey,
    canonicalCompletenessKey,
    canonicalFixtureKey,
    canonicalHostPremiseKey,
    canonicalTheoremKey,
    checkAssumedExpressionMatchesConstraint,
    computeInputDigest,
    evaluateConstraint,
    sortCp,
    sortHp,
    sortInput,
    valueCanonicalKey,
  };
};

export const constraintOps = { makeConstraintOps };

const digestSourceContent = (content: string): H => {
  if (content.isWellFormed()) return sha256Digest(content);
  const units: Array<number> = [];
  for (let idx = 0; idx < content.length; idx += 1) {
    units.push(Option.getOrElse(Str.charCodeAt(idx)(content), () => -1));
  }
  return digestOf("host-premise-witness-malformed-utf16/1", units);
};

export const computeHostPremiseWitnessSourcesDigest = (
  sources: ReadonlyArray<HostPremiseWitnessSource>
): H =>
  digestOf(
    "host-premise-witness-sources/1",
    Arr.map(
      kit.sortBy(sources, (s) =>
        canonicalJson([
          s.path,
          s.content === null ? null : digestSourceContent(s.content),
        ])
      ),
      (s) => [
        s.path,
        s.content === null ? null : digestSourceContent(s.content),
      ]
    )
  );

export const hostPremiseWitnessSourcePaths = (
  input: InputShape
): ReadonlyArray<string> =>
  sortStrings(
    Arr.dedupe([
      ...Arr.flatMap(input.theorems, (t) =>
        t.sourcePath === undefined ? [] : [t.sourcePath]
      ),
      ...Arr.flatMap(input.theoremCatalog, (c) =>
        c.sourcePath === undefined ? [] : [c.sourcePath]
      ),
    ])
  );
