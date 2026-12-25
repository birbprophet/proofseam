import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { canonicalJson } from "./receipt.ts";
import { parseStrictJson } from "./strict-json.ts";
import {
  digestOf,
  Sha256Digest as H,
  kit,
  WellFormedString as NE,
  strict,
} from "./text.ts";

export const COVERAGE_DROP_SCHEMA_VERSION = "coverage-drop/1" as const;

const { Struct: St, Array: A, Literal: L, Literals: Lit, optionalKey: Opt } = S;
const { Boolean: B, Record: R } = S;

const GLOB = /[*?[\]{}!#]/u;
const isRepoFile = (p: string): boolean =>
  !Str.startsWith("/")(p) &&
  !Str.includes("\\")(p) &&
  !Str.includes("\0")(p) &&
  !/^[A-Za-z]:/u.test(p) &&
  !GLOB.test(p) &&
  Arr.every(
    Str.split("/")(p),
    (part) => part !== "" && part !== "." && part !== ".."
  );
const RepoFile = NE.check(
  S.makeFilter(
    (p: string) => isRepoFile(p) || "path must be a normalized repo file"
  )
);

const nonBlank = (label: string) =>
  NE.check(
    S.makeFilter(
      (text: string) => Str.trim(text) !== "" || `${label} must not be blank`
    )
  );

export const MutationBreak = St({
  file: RepoFile,
  find: S.NonEmptyString,
  replace: S.String,
  expectCompileError: Opt(B),
  killedBy: Opt(nonBlank("killedBy")),
}).check(
  S.makeFilter((b) => b.find !== b.replace || "mutation break changes nothing")
);
export type MutationBreak = typeof MutationBreak.Type;

const Json = S.Json;
const MutationSuite = S.StructWithRest(
  St({
    covers: S.NonEmptyArray(RepoFile),
    breaks: S.NonEmptyArray(MutationBreak),
    tests: Opt(S.NonEmptyArray(NE)),
  }),
  [R(S.String, Json)]
);
const ModelSpec = S.StructWithRest(St({ covers: S.NonEmptyArray(RepoFile) }), [
  R(S.String, Json),
]);
export const CoverageManifest = St({
  critical: Opt(A(NE)),
  arithmetic: Opt(A(NE)),
  specs: Opt(R(RepoFile, ModelSpec)),
  kani: Opt(R(RepoFile, ModelSpec)),
  proofs: Opt(R(RepoFile, MutationSuite)),
  mbt: Opt(R(RepoFile, MutationSuite)),
  security: Opt(R(RepoFile, MutationSuite)),
});
export type CoverageManifest = typeof CoverageManifest.Type;

export const SymbolCoverage = St({
  name: NE,
  digest: H,
  suites: A(RepoFile),
  breaks: A(St({ find: S.NonEmptyString, replace: S.String })),
});
export type SymbolCoverage = typeof SymbolCoverage.Type;

export const CoverageFileSide = St({
  digest: H,
  exports: A(SymbolCoverage),
}).check(
  S.makeFilter(
    (side) =>
      kit.uniqueBy(side.exports, (e) => e.name) ||
      "exported symbols must be unique"
  )
);
export type CoverageFileSide = typeof CoverageFileSide.Type;

export const CoverageFile = St({
  path: RepoFile,
  base: S.NullOr(CoverageFileSide),
  head: S.NullOr(CoverageFileSide),
});
export type CoverageFile = typeof CoverageFile.Type;

const Reason = nonBlank("reason");
export const CoverageDisclosure = S.TaggedUnion({
  mutationBreak: {
    file: RepoFile,
    find: S.NonEmptyString,
    replace: S.String,
    reason: Reason,
  },
  requiredTest: { suite: RepoFile, test: NE, reason: Reason },
});
export type CoverageDisclosure = typeof CoverageDisclosure.Type;

export const CoverageDropGateInput = St({
  schemaVersion: L(COVERAGE_DROP_SCHEMA_VERSION),
  baseManifest: CoverageManifest,
  headManifest: CoverageManifest,
  files: A(CoverageFile),
  disclosures: Opt(A(CoverageDisclosure)),
}).check(
  S.makeFilter(
    (i) =>
      kit.uniqueBy(i.files, (f) => f.path) || "coverage files must be unique"
  )
);
export type CoverageDropGateInput = typeof CoverageDropGateInput.Type;

export const CoverageDropViolationCode = Lit([
  "invalid-input",
  "vacuous-base-coverage",
  "vacuous-head-coverage",
  "unresolved-file",
  "unresolved-symbols",
  "unsubstantiated-symbol-coverage",
  "suite-coverage-dropped",
  "model-coverage-dropped",
  "mutation-coverage-dropped",
  "symbol-suite-coverage-dropped",
  "symbol-mutation-coverage-dropped",
  "mutation-break-deleted",
  "mutation-break-weakened",
  "required-test-dropped",
  "stale-disclosure",
]);
export type CoverageDropViolationCode = typeof CoverageDropViolationCode.Type;

export const CoverageDropFinding = St({
  code: CoverageDropViolationCode,
  target: NE,
  detail: Opt(NE),
  message: NE,
});
export type CoverageDropFinding = typeof CoverageDropFinding.Type;

export const CoverageDropVerdict = St({
  schemaVersion: L(COVERAGE_DROP_SCHEMA_VERSION),
  accepted: B,
  checkedFiles: A(NE),
  touchedFiles: A(NE),
  filesWithoutSymbols: A(NE),
  violations: A(CoverageDropFinding),
  verdictDigest: H,
}).check(
  S.makeFilter((v) =>
    v.accepted === (v.violations.length === 0)
      ? undefined
      : "accepted iff zero violations"
  )
);
export type CoverageDropVerdict = typeof CoverageDropVerdict.Type;

const findingKey = (f: CoverageDropFinding): string =>
  canonicalJson([f.code, f.target, f.detail ?? "", f.message]);
const sorted = (xs: Iterable<string>): ReadonlyArray<string> =>
  Arr.sort(Arr.dedupe([...xs]), Order.String);

const buildVerdict = (input: {
  readonly checkedFiles: ReadonlyArray<string>;
  readonly touchedFiles: ReadonlyArray<string>;
  readonly filesWithoutSymbols: ReadonlyArray<string>;
  readonly violations: ReadonlyArray<CoverageDropFinding>;
}): CoverageDropVerdict => {
  const violations = kit.sortBy(input.violations, findingKey);
  const accepted = violations.length === 0;
  return {
    schemaVersion: COVERAGE_DROP_SCHEMA_VERSION,
    accepted,
    checkedFiles: input.checkedFiles,
    touchedFiles: input.touchedFiles,
    filesWithoutSymbols: input.filesWithoutSymbols,
    violations,
    verdictDigest: digestOf("coverage-drop-verdict/1", [
      COVERAGE_DROP_SCHEMA_VERSION,
      accepted,
      [...input.checkedFiles],
      [...input.touchedFiles],
      [...input.filesWithoutSymbols],
      Arr.map(violations, (f) => [f.code, f.target, f.detail ?? "", f.message]),
    ]),
  };
};
const refuse = (message: string): CoverageDropVerdict =>
  buildVerdict({
    checkedFiles: [],
    touchedFiles: [],
    filesWithoutSymbols: [],
    violations: [{ code: "invalid-input", target: "<input>", message }],
  });

interface FileCoverage {
  readonly suites: Set<string>;
  readonly models: Set<string>;
  readonly breaks: Array<MutationBreak>;
}
const suitesOf = (m: CoverageManifest) =>
  Arr.flatMap([m.mbt, m.security, m.proofs], (group) =>
    Rec.toEntries(group ?? {})
  );
const requiredTests = (m: CoverageManifest) => {
  const out = new Map<string, Set<string>>();
  for (const [suite, entry] of suitesOf(m))
    out.set(
      suite,
      new Set([...(out.get(suite) ?? []), ...(entry.tests ?? [])])
    );
  return out;
};
const modelsOf = (m: CoverageManifest) =>
  Arr.flatMap([m.specs, m.kani], (group) => Rec.toEntries(group ?? {}));

const indexCoverage = (
  manifest: CoverageManifest,
  isLive: (path: string) => boolean
): ReadonlyMap<string, FileCoverage> => {
  const out = new Map<string, FileCoverage>();
  const at = (file: string): FileCoverage => {
    const hit = out.get(file);
    if (hit !== undefined) return hit;
    const made = { suites: new Set<string>(), models: new Set<string>() };
    const coverage: FileCoverage = { ...made, breaks: [] };
    out.set(file, coverage);
    return coverage;
  };
  for (const [suite, entry] of suitesOf(manifest)) {
    if (!isLive(suite)) continue;
    for (const file of entry.covers) at(file).suites.add(suite);
    for (const b of entry.breaks) at(b.file).breaks.push(b);
  }
  for (const [spec, entry] of modelsOf(manifest))
    if (isLive(spec))
      for (const file of entry.covers) at(file).models.add(spec);
  for (const file of out.keys()) if (!isLive(file)) out.delete(file);
  return out;
};

const editKey = (b: { readonly find: string; readonly replace: string }) =>
  canonicalJson([b.find, b.replace]);
const takeFirst = <T>(pool: Array<T>, test: (x: T) => boolean): boolean => {
  const i = Arr.findFirstIndex(pool, test);
  if (i._tag === "None") return false;
  pool.splice(i.value, 1);
  return true;
};
const recordKey = (b: MutationBreak) =>
  canonicalJson([b.find, b.replace, b.expectCompileError ?? null]);

const EMPTY: FileCoverage = {
  suites: new Set(),
  models: new Set(),
  breaks: [],
};

export const evaluateCoverageDrop = (
  raw: CoverageDropGateInput
): CoverageDropVerdict => {
  const decoded = S.decodeResult(CoverageDropGateInput)(raw, strict);
  if (Result.isFailure(decoded)) return refuse(decoded.failure.message);
  const input = decoded.success;
  const violations: Array<CoverageDropFinding> = [];
  const files = new Map(Arr.map(input.files, (f) => [f.path, f] as const));
  const baseCoverage = indexCoverage(input.baseManifest, () => true);
  const headCoverage = indexCoverage(
    input.headManifest,
    (path) => (files.get(path)?.head ?? null) !== null
  );
  if (baseCoverage.size === 0)
    violations.push({
      code: "vacuous-base-coverage",
      target: "<base-manifest>",
      message: "Base manifest covers no file, so no coverage can be compared",
    });

  const entriesOf = (m: CoverageManifest) => [
    ...Arr.map(suitesOf(m), ([path]) => path),
    ...Arr.map(modelsOf(m), ([path]) => path),
  ];
  const headFiles = indexCoverage(input.headManifest, () => true);
  if (headFiles.size === 0)
    violations.push({
      code: "vacuous-head-coverage",
      target: "<head-manifest>",
      message: "Head manifest covers no file, so every guarantee was removed",
    });
  for (const path of sorted([
    ...baseCoverage.keys(),
    ...headFiles.keys(),
    ...entriesOf(input.baseManifest),
    ...entriesOf(input.headManifest),
  ]))
    if (!files.has(path))
      violations.push({
        code: "unresolved-file",
        target: path,
        message: `No base/head snapshot was supplied for ${path}`,
      });
  for (const path of sorted([
    ...headFiles.keys(),
    ...entriesOf(input.headManifest),
  ]))
    if (files.get(path)?.head === null)
      violations.push({
        code: "unresolved-file",
        target: path,
        message: `Head manifest lists or targets ${path}, which does not exist in head`,
      });

  const checkSymbolClaims = (
    path: string,
    side: "base" | "head",
    symbols: ReadonlyArray<SymbolCoverage>,
    coverage: FileCoverage
  ) => {
    const recorded = new Set(Arr.map(coverage.breaks, editKey));
    for (const symbol of symbols) {
      const suite = Arr.findFirst(
        symbol.suites,
        (s) => !coverage.suites.has(s)
      );
      const edit = Arr.findFirst(
        symbol.breaks,
        (b) => !recorded.has(editKey(b))
      );
      let claim: string | undefined;
      if (suite._tag === "Some") claim = `suite ${suite.value}`;
      else if (edit._tag === "Some")
        claim = `break ${canonicalJson(edit.value.find)}`;
      if (claim !== undefined)
        violations.push({
          code: "unsubstantiated-symbol-coverage",
          target: path,
          detail: symbol.name,
          message: `${side} coverage of ${symbol.name} claims ${claim}, which the ${side} manifest does not record`,
        });
    }
  };

  const isTouched = (path: string): boolean => {
    const file = files.get(path);
    return file?.base?.digest !== file?.head?.digest;
  };
  const checkSymbols = (
    path: string,
    base: ReadonlyArray<SymbolCoverage>,
    head: ReadonlyArray<SymbolCoverage>,
    was: FileCoverage,
    now: FileCoverage
  ) => {
    checkSymbolClaims(path, "base", base, was);
    checkSymbolClaims(path, "head", head, now);
    const after = new Map(Arr.map(head, (x) => [x.name, x] as const));
    for (const symbol of base) {
      const kept = after.get(symbol.name);
      if (kept !== undefined && kept.digest !== symbol.digest) continue;
      if (kept === undefined && isTouched(path)) continue;
      if (symbol.suites.length > 0 && (kept?.suites.length ?? 0) === 0)
        violations.push({
          code: "symbol-suite-coverage-dropped",
          target: path,
          detail: symbol.name,
          message: `Untouched export ${symbol.name} in ${path} lost its last covering suite`,
        });
      if (symbol.breaks.length > 0 && (kept?.breaks.length ?? 0) === 0)
        violations.push({
          code: "symbol-mutation-coverage-dropped",
          target: path,
          detail: symbol.name,
          message: `Untouched export ${symbol.name} in ${path} lost its last mutation break`,
        });
    }
  };

  const disclosures = [...(input.disclosures ?? [])];
  const checkRecords = (
    path: string,
    was: ReadonlyArray<MutationBreak>,
    now: ReadonlyArray<MutationBreak>
  ) => {
    const pool = [...now];
    const missing = Arr.filter(
      was,
      (b) => !takeFirst(pool, (x) => recordKey(x) === recordKey(b))
    );
    for (const b of missing) {
      const disclosed = takeFirst(
        disclosures,
        (d) =>
          d._tag === "mutationBreak" &&
          d.file === path &&
          editKey(d) === editKey(b)
      );
      if (disclosed) continue;
      const weakened = Arr.some(pool, (x) => x.find === b.find);
      violations.push({
        code: weakened ? "mutation-break-weakened" : "mutation-break-deleted",
        target: path,
        detail: canonicalJson([b.find, b.replace]),
        message: `Mutation break on ${path} was ${weakened ? "altered" : "deleted"} without disclosure`,
      });
    }
  };

  const checked: Array<string> = [];
  const touched: Array<string> = [];
  const unlisted: Array<string> = [];
  for (const path of sorted(baseCoverage.keys())) {
    const file = files.get(path);
    if (file === undefined) continue;
    const { base, head } = file;
    if (base === null) {
      violations.push({
        code: "unresolved-file",
        target: path,
        message: `Base manifest covers ${path}, which has no base snapshot`,
      });
      continue;
    }
    const was = baseCoverage.get(path) ?? EMPTY;
    const now = headCoverage.get(path) ?? EMPTY;
    if (base.exports.length === 0 && (head?.exports.length ?? 0) === 0)
      unlisted.push(path);
    checkRecords(path, was.breaks, now.breaks);
    if (head === null || isTouched(path)) {
      touched.push(path);
      if (head === null) continue;
      checkSymbols(path, base.exports, head.exports, was, now);
      const emptied =
        (was.suites.size > 0 && now.suites.size === 0) ||
        (was.models.size > 0 && now.models.size === 0) ||
        (was.breaks.length > 0 && now.breaks.length === 0);
      if (emptied && base.exports.length === 0)
        violations.push({
          code: "unresolved-symbols",
          target: path,
          message: `Edited ${path} lost its last coverage, and its base snapshot lists no exports to show which code was unchanged`,
        });
      continue;
    }
    checked.push(path);
    const dropped = (
      code: CoverageDropViolationCode,
      what: string,
      before: number
    ) =>
      violations.push({
        code,
        target: path,
        message: `Untouched ${path} dropped from ${String(before)} ${what} to zero`,
      });
    if (was.suites.size > 0 && now.suites.size === 0)
      dropped("suite-coverage-dropped", "covering suites", was.suites.size);
    if (was.models.size > 0 && now.models.size === 0)
      dropped("model-coverage-dropped", "covering models", was.models.size);
    if (was.breaks.length > 0 && now.breaks.length === 0)
      dropped(
        "mutation-coverage-dropped",
        "mutation breaks",
        was.breaks.length
      );

    checkSymbols(path, base.exports, head.exports, was, now);
    const identities = (xs: ReadonlyArray<SymbolCoverage>) =>
      canonicalJson([...sorted(Arr.map(xs, (x) => `${x.digest} ${x.name}`))]);
    if (identities(base.exports) !== identities(head.exports))
      violations.push({
        code: "unresolved-symbols",
        target: path,
        message: `Untouched ${path} lists different exported symbols in base and head`,
      });
  }

  const headTests = requiredTests(input.headManifest);
  for (const [suite, tests] of requiredTests(input.baseManifest)) {
    const kept = headTests.get(suite);
    if (kept === undefined) continue;
    for (const test of tests) {
      if (kept.has(test)) continue;
      const disclosed = takeFirst(
        disclosures,
        (d) => d._tag === "requiredTest" && d.suite === suite && d.test === test
      );
      if (!disclosed)
        violations.push({
          code: "required-test-dropped",
          target: suite,
          detail: test,
          message: `Suite ${suite} no longer requires test ${canonicalJson(test)}`,
        });
    }
  }
  for (const d of disclosures)
    violations.push({
      code: "stale-disclosure",
      target: d._tag === "mutationBreak" ? d.file : d.suite,
      detail:
        d._tag === "mutationBreak"
          ? canonicalJson([d.find, d.replace])
          : d.test,
      message: "Disclosure matches no dropped mutation break or required test",
    });
  return buildVerdict({
    checkedFiles: checked,
    touchedFiles: touched,
    filesWithoutSymbols: unlisted,
    violations,
  });
};

export const evaluateCoverageDropJson = (raw: string): CoverageDropVerdict => {
  const parsed = parseStrictJson(raw);
  if (Result.isFailure(parsed)) return refuse(parsed.failure.message);
  const decoded = S.decodeUnknownResult(CoverageDropGateInput)(
    parsed.success,
    strict
  );
  return Result.isFailure(decoded)
    ? refuse(`Invalid coverage-drop gate input: ${decoded.failure.message}`)
    : evaluateCoverageDrop(decoded.success);
};
