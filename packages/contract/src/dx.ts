import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as S from "effect/Schema";

import { digestOf, strictlySortedStrings } from "./internal.ts";
import { Sha256Digest } from "./merkle.ts";
import { WellFormedString as NE } from "./text.ts";

export const ProofseamDiagnosticCode = S.Literals([
  "PROOFSEAM_FORBIDDEN_SYNTAX",
  "PROOFSEAM_UNEXPECTED_AXIOM",
  "PROOFSEAM_NONDETERMINISM",
  "PROOFSEAM_UNSAFE_CODE",
  "PROOFSEAM_BASELINE_REGRESSION",
]);
export type ProofseamDiagnosticCode = typeof ProofseamDiagnosticCode.Type;
export const RepairRecipe = S.Struct({
  code: ProofseamDiagnosticCode,
  category: S.Literals(["verifier", "boundary", "baseline"]),
  title: NE,
  summary: NE,
  before: NE,
  after: NE,
});
export type RepairRecipe = typeof RepairRecipe.Type;
export interface DiagnosticFinding {
  readonly code: ProofseamDiagnosticCode;
  readonly severity: "error" | "warning";
  readonly file: string;
  readonly line?: number;
  readonly message: string;
}

const RECIPES: ReadonlyArray<RepairRecipe> = [
  {
    code: "PROOFSEAM_FORBIDDEN_SYNTAX",
    category: "verifier",
    title: "Forbidden Lean syntax",
    summary: "Remove sorry/admit/skipKernelTC.",
    before: "theorem ok := by sorry",
    after: "theorem ok := trivial",
  },
  {
    code: "PROOFSEAM_UNEXPECTED_AXIOM",
    category: "verifier",
    title: "Unexpected axiom",
    summary: "Replace axiom with a proved theorem.",
    before: "axiom ok : P",
    after: "theorem ok : P := by omega",
  },
  {
    code: "PROOFSEAM_NONDETERMINISM",
    category: "boundary",
    title: "Nondeterministic global",
    summary: "Use Effect Clock or Random.",
    before: "Date.now()",
    after: "yield* Clock.currentTimeMillis",
  },
  {
    code: "PROOFSEAM_UNSAFE_CODE",
    category: "boundary",
    title: "Unsafe/dynamic code",
    summary: "Remove eval or new Function.",
    before: "new Function('x', 'return x')",
    after: "(x: number) => x",
  },
  {
    code: "PROOFSEAM_BASELINE_REGRESSION",
    category: "baseline",
    title: "Baseline regression",
    summary: "Fix finding; baselines never regress.",
    before: "New finding in sealed file",
    after: "Resolve finding in sealed file",
  },
];

export const DIAGNOSTIC_REGISTRY: ReadonlyMap<
  ProofseamDiagnosticCode,
  RepairRecipe
> = new Map(Arr.map(RECIPES, (rec) => [rec.code, rec] as const));
export const explainDiagnostic = (code: string): Option.Option<RepairRecipe> =>
  S.is(ProofseamDiagnosticCode)(code)
    ? Option.fromNullishOr(DIAGNOSTIC_REGISTRY.get(code))
    : Option.none();
export const formatExplain = (x: RepairRecipe): string =>
  `${x.code} [${x.category}] - ${x.title}\n${x.summary}\nBefore: ${x.before}\nAfter:  ${x.after}`;

const Entry = S.Struct({ file: NE, codes: S.Array(ProofseamDiagnosticCode) });
type BaselineEntry = typeof Entry.Type;
const dOf = (es: ReadonlyArray<BaselineEntry>) =>
  digestOf("baseline/1", [Arr.map(es, (e) => [e.file, e.codes])]);

export const BaselineManifest = S.Struct({
  schemaVersion: S.Literal("proofseam-baseline/1"),
  entries: S.Array(Entry),
  digest: Sha256Digest,
}).check(
  S.makeFilter(
    (m) =>
      (strictlySortedStrings(Arr.map(m.entries, (e) => e.file)) &&
        !Arr.some(
          m.entries,
          (e) => e.codes.length === 0 || !strictlySortedStrings(e.codes)
        ) &&
        m.digest === dOf(m.entries)) ||
      "bad baseline"
  )
);
export type BaselineManifest = typeof BaselineManifest.Type;

export const makeBaselineManifest = (entries: ReadonlyArray<BaselineEntry>) => {
  const byF = new Map<string, Set<ProofseamDiagnosticCode>>();
  for (const e of entries)
    if (e.codes.length > 0)
      byF.set(e.file, new Set([...(byF.get(e.file) ?? []), ...e.codes]));
  const norm = Arr.sort(
    Arr.map([...byF.entries()], ([file, cs]) => ({
      file,
      codes: Arr.sort([...cs], Order.String),
    })),
    Order.mapInput(Order.String, (e: BaselineEntry) => e.file)
  );
  return S.decodeResult(BaselineManifest)({
    schemaVersion: "proofseam-baseline/1" as const,
    entries: norm,
    digest: dOf(norm),
  });
};

export const ratchetBaseline = (i: {
  readonly baseline: BaselineManifest;
  readonly findings: ReadonlyArray<DiagnosticFinding>;
}) => {
  const baseMap = new Map(
    Arr.map(i.baseline.entries, (e) => [e.file, new Set(e.codes)] as const)
  );
  const foundMap = new Map<string, Set<ProofseamDiagnosticCode>>();
  const regressions: Array<DiagnosticFinding> = [];
  const addedSet = new Set<string>();
  for (const f of i.findings) {
    foundMap.set(f.file, new Set([...(foundMap.get(f.file) ?? []), f.code]));
    const allowed = baseMap.get(f.file);
    if (!allowed) addedSet.add(f.file);
    if (!allowed?.has(f.code)) regressions.push(f);
  }
  const [resolved, remaining] = [
    [] as Array<string>,
    [] as Array<BaselineEntry>,
  ];
  for (const e of i.baseline.entries) {
    const kept = Arr.filter(
      e.codes,
      (c) => foundMap.get(e.file)?.has(c) ?? false
    );
    if (kept.length === 0) resolved.push(e.file);
    else remaining.push({ file: e.file, codes: kept });
  }
  return {
    ok: regressions.length === 0,
    regressions,
    addedUnsealed: Arr.sort([...addedSet], Order.String),
    resolved,
    next: makeBaselineManifest(remaining),
  };
};
