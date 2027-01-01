import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import {
  type FaultStrengthFinding,
  type FaultStrengthKind,
  type FaultStrengthProfile,
  type FaultStrengthViolationCode,
  type FaultStrengthWaiver,
  hasInvisibleOrControl,
  type IndexedFault,
  isRepoFile,
  type PlantedFaultShape,
  sortedStrings,
} from "./fault-strength-diff-schema.ts";
import {
  type AnalyzedExpr,
  faultTokenOps,
  hasTopLevelBarrier,
  negateAnalyzed,
  SPAN_DELIMITERS,
} from "./fault-strength-diff-tokens.ts";
import { canonicalJson } from "./receipt.ts";
import { kit } from "./text.ts";

interface ManifestSuitesShape {
  readonly proofs?: Record<
    string,
    { readonly breaks: ReadonlyArray<PlantedFaultShape> }
  >;
  readonly mbt?: Record<
    string,
    { readonly breaks: ReadonlyArray<PlantedFaultShape> }
  >;
  readonly security?: Record<
    string,
    { readonly breaks: ReadonlyArray<PlantedFaultShape> }
  >;
}

const extractSuites = (args: {
  readonly manifest: ManifestSuitesShape;
  readonly side: "base" | "head";
  readonly findings: Array<FaultStrengthFinding>;
  readonly validateFaultEntry: (
    suite: string,
    side: "base" | "head",
    b: PlantedFaultShape
  ) => FaultStrengthFinding | undefined;
  readonly classifyPlantedFaultStrength: (
    fault: Pick<PlantedFaultShape, "find" | "replace" | "expectCompileError">
  ) => FaultStrengthProfile;
}): ReadonlyMap<string, ReadonlyArray<IndexedFault>> => {
  const {
    manifest,
    side,
    findings,
    validateFaultEntry,
    classifyPlantedFaultStrength,
  } = args;
  const suites = new Map<string, ReadonlyArray<IndexedFault>>();
  const groups = [
    ["mbt", manifest.mbt],
    ["security", manifest.security],
    ["proofs", manifest.proofs],
  ] as const;
  for (const [, group] of groups) {
    if (group === undefined) continue;
    for (const suite of sortedStrings(Rec.keys(group))) {
      const entry = group[suite];
      if (entry === undefined) continue;
      if (!isRepoFile(suite)) {
        findings.push({
          suite: suite || "<suite>",
          file: "<suite>",
          baseFind: null,
          baseReplace: null,
          headFind: null,
          headReplace: null,
          strengthDelta: 0,
          code: "malformed-fault",
          message: `Malformed ${side} suite path: ${canonicalJson(suite)}`,
        });
        continue;
      }
      if (suites.has(suite)) {
        findings.push({
          suite,
          file: "<suite>",
          baseFind: null,
          baseReplace: null,
          headFind: null,
          headReplace: null,
          strengthDelta: 0,
          code: "duplicate-fault",
          message: `Suite ${suite} is declared in multiple ${side} groups`,
        });
        continue;
      }
      if (entry.breaks.length === 0) {
        findings.push({
          suite,
          file: "<suite>",
          baseFind: null,
          baseReplace: null,
          headFind: null,
          headReplace: null,
          strengthDelta: 0,
          code: "malformed-fault",
          message: `Suite ${suite} in ${side} declares zero planted faults`,
        });
      }
      const indexed: Array<IndexedFault> = [];
      for (const b of entry.breaks) {
        const bad = validateFaultEntry(suite, side, b);
        if (bad !== undefined) findings.push(bad);
        let cached: FaultStrengthProfile | undefined;
        indexed.push({
          suite,
          fault: b,
          get profile() {
            cached ??= classifyPlantedFaultStrength(b);
            return cached;
          },
        });
      }
      suites.set(suite, indexed);
    }
  }
  return suites;
};

const groupByFile = (
  faults: ReadonlyArray<IndexedFault>
): Map<string, Array<IndexedFault>> => {
  const byFile = new Map<string, Array<IndexedFault>>();
  for (const f of faults) {
    const list = byFile.get(f.fault.file) ?? [];
    list.push(f);
    byFile.set(f.fault.file, list);
  }
  return byFile;
};

const pairFileFaults = (args: {
  readonly baseRaw: ReadonlyArray<IndexedFault>;
  readonly headRaw: ReadonlyArray<IndexedFault>;
  readonly exactKey: (b: PlantedFaultShape) => string;
}): {
  readonly baseList: ReadonlyArray<IndexedFault>;
  readonly headList: ReadonlyArray<IndexedFault>;
  readonly baseMatched: ReadonlySet<number>;
  readonly paired: ReadonlyMap<number, number>;
} => {
  const baseList = kit.sortBy(args.baseRaw, (x) => args.exactKey(x.fault));
  const headList = kit.sortBy(args.headRaw, (x) => args.exactKey(x.fault));

  const headUsed = new Set<number>();
  const baseMatched = new Set<number>();
  const headByExact = new Map<string, Array<number>>();
  for (let hi = 0; hi < headList.length; hi += 1) {
    const h = headList[hi];
    if (h === undefined) continue;
    const hk = args.exactKey(h.fault);
    const bucket = headByExact.get(hk);
    if (bucket === undefined) headByExact.set(hk, [hi]);
    else bucket.push(hi);
  }

  for (let bi = 0; bi < baseList.length; bi += 1) {
    const b = baseList[bi];
    if (b === undefined) continue;
    const bucket = headByExact.get(args.exactKey(b.fault));
    const hi = bucket?.shift();
    if (hi !== undefined) {
      baseMatched.add(bi);
      headUsed.add(hi);
    }
  }

  const paired = new Map<number, number>();
  if (baseMatched.size === baseList.length)
    return { baseList, headList, baseMatched, paired };

  interface PairCandidate {
    readonly bi: number;
    readonly hi: number;
    readonly sim: number;
  }
  const candidates: Array<PairCandidate> = [];
  for (let bi = 0; bi < baseList.length; bi += 1) {
    if (baseMatched.has(bi)) continue;
    const b = baseList[bi];
    if (b === undefined) continue;
    for (let hi = 0; hi < headList.length; hi += 1) {
      if (headUsed.has(hi)) continue;
      const h = headList[hi];
      if (h === undefined) continue;
      const sim = faultTokenOps.pairSimilarity(b, h);
      if (sim > 0) candidates.push({ bi, hi, sim });
    }
  }

  const orderedCandidates = Arr.sort(
    candidates,
    Order.make<PairCandidate>((x, y) => {
      if (x.sim !== y.sim) return x.sim > y.sim ? -1 : 1;
      if (x.bi !== y.bi) return x.bi < y.bi ? -1 : 1;
      if (x.hi !== y.hi) return x.hi < y.hi ? -1 : 1;
      return 0;
    })
  );

  for (const c of orderedCandidates) {
    if (baseMatched.has(c.bi) || headUsed.has(c.hi)) continue;
    baseMatched.add(c.bi);
    headUsed.add(c.hi);
    paired.set(c.bi, c.hi);
  }

  return { baseList, headList, baseMatched, paired };
};

const pushUnmatchedBaseFindings = (args: {
  readonly suite: string;
  readonly file: string;
  readonly baseList: ReadonlyArray<IndexedFault>;
  readonly headList: ReadonlyArray<IndexedFault>;
  readonly baseMatched: ReadonlySet<number>;
  readonly tryConsumeWaiver: (pin: {
    readonly suite: string;
    readonly file: string;
    readonly baseFind: string;
    readonly baseReplace: string;
    readonly baseExpectCompileError: boolean;
    readonly headFind: string | null;
    readonly headReplace: string | null;
    readonly headExpectCompileError: boolean | null;
  }) => boolean;
  readonly findings: Array<FaultStrengthFinding>;
}): void => {
  const {
    suite,
    file,
    baseList,
    headList,
    baseMatched,
    tryConsumeWaiver,
    findings,
  } = args;
  for (let bi = 0; bi < baseList.length; bi += 1) {
    if (baseMatched.has(bi)) continue;
    const b = baseList[bi];
    if (b === undefined) continue;
    const waived = tryConsumeWaiver({
      suite,
      file,
      baseFind: b.fault.find,
      baseReplace: b.fault.replace,
      baseExpectCompileError: b.fault.expectCompileError ?? false,
      headFind: null,
      headReplace: null,
      headExpectCompileError: null,
    });
    if (waived) continue;
    const collapsedInto = Arr.findFirst(
      headList,
      (h) => faultTokenOps.pairSimilarity(b, h) > 0
    );
    if (collapsedInto._tag === "Some") {
      findings.push({
        suite,
        file,
        baseFind: b.fault.find,
        baseReplace: b.fault.replace,
        headFind: collapsedInto.value.fault.find,
        headReplace: collapsedInto.value.fault.replace,
        strengthDelta: -b.profile.score,
        code: "fault-collapsed",
        message: `Baseline planted fault in ${file} was collapsed without signed-off waiver`,
      });
    } else {
      findings.push({
        suite,
        file,
        baseFind: b.fault.find,
        baseReplace: b.fault.replace,
        headFind: null,
        headReplace: null,
        strengthDelta: -b.profile.score,
        code: "fault-removed",
        message: `Baseline planted fault in ${file} was removed without signed-off waiver`,
      });
    }
  }
};

const analyzeSpanDelimited = (
  tokens: ReadonlyArray<string>,
  depth: number,
  analyzeExpr: (t: ReadonlyArray<string>, d: number) => AnalyzedExpr
): AnalyzedExpr => {
  let nestedTaut = false;
  let p = 0;
  let b = 0;
  let c = 0;
  let start = 0;
  for (let i = 0; i <= tokens.length; i += 1) {
    const tok = tokens[i] ?? "";
    if (i < tokens.length) {
      if (tok === "(") p += 1;
      else if (tok === ")") p -= 1;
      else if (tok === "[") b += 1;
      else if (tok === "]") b -= 1;
      else if (tok === "{") c += 1;
      else if (tok === "}") c -= 1;
    }
    if (
      i === tokens.length ||
      (p === 0 && b === 0 && c === 0 && SPAN_DELIMITERS.has(tok))
    ) {
      if (i > start) {
        const sub = analyzeExpr(tokens.slice(start, i), depth + 1);
        if (sub.taut) nestedTaut = true;
      }
      start = i + 1;
    }
  }
  const norm = Arr.join(tokens, " ");
  return {
    norm,
    negated: false,
    baseNorm: norm,
    constant: undefined,
    taut: nestedTaut,
  };
};

const analyzeExprTail = (
  tokens: ReadonlyArray<string>,
  depth: number,
  analyzeExpr: (t: ReadonlyArray<string>, d: number) => AnalyzedExpr
): AnalyzedExpr => {
  if (tokens[0] === "!") {
    let bangCount = 0;
    while (bangCount < tokens.length && tokens[bangCount] === "!")
      bangCount += 1;
    const rest = tokens.slice(bangCount);
    if (rest.length > 0 && !hasTopLevelBarrier(rest)) {
      const inner = analyzeExpr(rest, depth + 1);
      const odd = bangCount % 2 === 1;
      return odd ? negateAnalyzed(inner) : inner;
    }
  }

  if (tokens.length === 1 && (tokens[0] === "true" || tokens[0] === "false")) {
    const val = tokens[0] === "true";
    return {
      norm: tokens[0],
      negated: false,
      baseNorm: tokens[0],
      constant: val,
      taut: false,
    };
  }

  let nestedTaut = false;
  for (let i = 0; i < tokens.length; i += 1) {
    const open = tokens[i];
    if (open !== "(" && open !== "[") continue;
    const close = open === "(" ? ")" : "]";
    let d = 1;
    let j = i + 1;
    while (j < tokens.length && d > 0) {
      if (tokens[j] === open) d += 1;
      else if (tokens[j] === close) d -= 1;
      j += 1;
    }
    if (d === 0 && j - 1 > i + 1) {
      const inner = tokens.slice(i + 1, j - 1);
      for (const arg of faultTokenOps.splitTopLevel(inner, ",")) {
        if (analyzeExpr(arg, depth + 1).taut) nestedTaut = true;
      }
      i = j - 1;
    }
  }

  const norm = Arr.join(tokens, " ");
  return {
    norm,
    negated: false,
    baseNorm: norm,
    constant: undefined,
    taut: nestedTaut,
  };
};

const classifyNonBoundary = (args: {
  readonly find: string;
  readonly findTokens: ReadonlyArray<string>;
  readonly replaceTokens: ReadonlyArray<string>;
  readonly removed: ReadonlyArray<string>;
  readonly added: ReadonlyArray<string>;
}): { readonly kind: FaultStrengthKind; readonly tier: number } => {
  const { find, findTokens, replaceTokens, removed, added } = args;
  const conditional = faultTokenOps.hasConditionalStructure(find, findTokens);
  if (
    faultTokenOps.isSingleOperatorOrConjunctMutation(
      findTokens,
      replaceTokens,
      removed,
      added
    )
  )
    return { kind: "single-conjunct-or-guard", tier: 6 };
  if (faultTokenOps.isTargetedLiteralSwap(removed, added))
    return { kind: "targeted-literal", tier: 5 };
  if (conditional) return { kind: "targeted-conditional", tier: 5 };
  return { kind: "targeted-expression", tier: 4 };
};

const sortWaivers = (
  waivers: ReadonlyArray<FaultStrengthWaiver>
): ReadonlyArray<FaultStrengthWaiver> =>
  kit.sortBy(waivers, (w) =>
    canonicalJson([
      w.suite,
      w.file,
      w.baseFind,
      w.baseReplace,
      w.baseExpectCompileError ?? false,
      w.headFind,
      w.headReplace,
      w.headFind === null ? null : (w.headExpectCompileError ?? false),
      w.reason,
      w.signedOffBy,
      w.faultPinDigest,
    ])
  );

const checkWaiverBasicFields = (
  w: FaultStrengthWaiver,
  fail: (code: FaultStrengthViolationCode, message: string) => void
): boolean => {
  if (!isRepoFile(w.suite) || !isRepoFile(w.file)) {
    fail(
      "invalid-waiver",
      "Waiver suite and file must be exact normalized repo paths without wildcards"
    );
    return false;
  }
  if (Str.trim(w.baseFind) === "") {
    fail("invalid-waiver", "Waiver baseFind must be non-blank");
    return false;
  }
  if ((w.headFind === null) !== (w.headReplace === null)) {
    fail(
      "invalid-waiver",
      "Waiver headFind and headReplace must either both be null (removal) or both be strings (modification)"
    );
    return false;
  }
  return true;
};

const checkWaiverModFields = (
  w: FaultStrengthWaiver,
  fail: (code: FaultStrengthViolationCode, message: string) => void
): boolean => {
  if (w.headFind !== null && w.headExpectCompileError === null) {
    fail(
      "invalid-waiver",
      "Modification waiver must not set headExpectCompileError to null"
    );
    return false;
  }
  if (w.headFind !== null && Str.trim(w.headFind) === "") {
    fail("invalid-waiver", "Waiver headFind must be non-blank when set");
    return false;
  }
  if (hasInvisibleOrControl(w.reason) || hasInvisibleOrControl(w.signedOffBy)) {
    fail(
      "invalid-waiver",
      "Waiver reason and signedOffBy must not contain control or invisible formatting characters"
    );
    return false;
  }
  return true;
};

const pushRemovedSuiteFaults = (args: {
  readonly suite: string;
  readonly baseFaults: ReadonlyArray<IndexedFault>;
  readonly tryConsumeWaiver: (pin: {
    readonly suite: string;
    readonly file: string;
    readonly baseFind: string;
    readonly baseReplace: string;
    readonly baseExpectCompileError: boolean;
    readonly headFind: string | null;
    readonly headReplace: string | null;
    readonly headExpectCompileError: boolean | null;
  }) => boolean;
  readonly findings: Array<FaultStrengthFinding>;
}): number => {
  let unwaivedInSuite = 0;
  for (const b of args.baseFaults) {
    const waived = args.tryConsumeWaiver({
      suite: args.suite,
      file: b.fault.file,
      baseFind: b.fault.find,
      baseReplace: b.fault.replace,
      baseExpectCompileError: b.fault.expectCompileError ?? false,
      headFind: null,
      headReplace: null,
      headExpectCompileError: null,
    });
    if (!waived) {
      unwaivedInSuite += 1;
      args.findings.push({
        suite: args.suite,
        file: b.fault.file || "<file>",
        baseFind: b.fault.find,
        baseReplace: b.fault.replace,
        headFind: null,
        headReplace: null,
        strengthDelta: -b.profile.score,
        code: "fault-removed",
        message: `Baseline planted fault in removed suite ${args.suite} was deleted without signed-off waiver`,
      });
    }
  }
  return unwaivedInSuite;
};

const pushPairedDiffFinding = (args: {
  readonly suite: string;
  readonly file: string;
  readonly b: IndexedFault;
  readonly h: IndexedFault;
  readonly weakened: boolean;
  readonly selWeakened: boolean;
  readonly findChanged: boolean;
  readonly tryConsumeWaiver: (pin: {
    readonly suite: string;
    readonly file: string;
    readonly baseFind: string;
    readonly baseReplace: string;
    readonly baseExpectCompileError: boolean;
    readonly headFind: string | null;
    readonly headReplace: string | null;
    readonly headExpectCompileError: boolean | null;
  }) => boolean;
  readonly findings: Array<FaultStrengthFinding>;
}): void => {
  const {
    suite,
    file,
    b,
    h,
    weakened,
    selWeakened,
    findChanged,
    tryConsumeWaiver,
    findings,
  } = args;
  const waived =
    tryConsumeWaiver({
      suite,
      file,
      baseFind: b.fault.find,
      baseReplace: b.fault.replace,
      baseExpectCompileError: b.fault.expectCompileError ?? false,
      headFind: h.fault.find,
      headReplace: h.fault.replace,
      headExpectCompileError: h.fault.expectCompileError ?? false,
    }) ||
    (findChanged &&
      tryConsumeWaiver({
        suite,
        file,
        baseFind: b.fault.find,
        baseReplace: b.fault.replace,
        baseExpectCompileError: b.fault.expectCompileError ?? false,
        headFind: null,
        headReplace: null,
        headExpectCompileError: null,
      }));
  if (waived) return;
  const strengthDelta = h.profile.score - b.profile.score;
  if (weakened) {
    findings.push({
      suite,
      file,
      baseFind: b.fault.find,
      baseReplace: b.fault.replace,
      headFind: h.fault.find,
      headReplace: h.fault.replace,
      strengthDelta:
        strengthDelta < 0
          ? strengthDelta
          : -Math.max(1, b.profile.score - h.profile.score),
      code: "fault-weakened",
      message: `Planted fault weakened from ${b.profile.kind} (tier ${String(b.profile.tier)}) to ${h.profile.kind} (tier ${String(h.profile.tier)}) without signed-off waiver`,
    });
  } else if (selWeakened) {
    const selDelta = h.profile.selectivity - b.profile.selectivity;
    findings.push({
      suite,
      file,
      baseFind: b.fault.find,
      baseReplace: b.fault.replace,
      headFind: h.fault.find,
      headReplace: h.fault.replace,
      strengthDelta: selDelta < 0 ? selDelta : -1,
      code: "find-selectivity-weakened",
      message: `Planted fault find selectivity weakened (${String(b.profile.selectivity)} -> ${String(h.profile.selectivity)}) without signed-off waiver`,
    });
  } else {
    findings.push({
      suite,
      file,
      baseFind: b.fault.find,
      baseReplace: b.fault.replace,
      headFind: h.fault.find,
      headReplace: h.fault.replace,
      strengthDelta: -b.profile.score,
      code: "fault-removed",
      message: `Baseline planted fault target find in ${file} was replaced with a different find expression without signed-off waiver`,
    });
  }
};

export const faultEvalOps = {
  extractSuites,
  groupByFile,
  pairFileFaults,
  pushUnmatchedBaseFindings,
  analyzeSpanDelimited,
  analyzeExprTail,
  classifyNonBoundary,
  sortWaivers,
  checkWaiverBasicFields,
  checkWaiverModFields,
  pushRemovedSuiteFaults,
  pushPairedDiffFinding,
};
