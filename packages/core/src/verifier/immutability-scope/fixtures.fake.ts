import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";

export const TOOLCHAIN = "leanprover/lean4:v4.36.0";
export const BUDGETS = [1_000, 1_500, 2_200, 5_000] as const;
export const REUSE = [
  "",
  `; reused-oleans=2(${C.sha256Digest("a")}); reused-loc=unmeasured`,
  `; reused-oleans=2(${C.sha256Digest("b")}); reused-loc=unmeasured`,
] as const;
export const FORBIDS = [
  [],
  ["Seam.a"],
  ["Seam.b"],
  ["Seam.a", "Seam.b"],
] as const;
const PREMISES = Arr.map(["0 < n", "n < 9"], (statement, i) => ({
  binder: `h${String(i)}`,
  statement,
  digest: C.sha256Digest(statement),
}));
export const PREMISE_SETS = [undefined, [], [0], [1], [0, 1], [1, 0]] as const;
export const IMPORTS = [
  "full",
  "omitted",
  "altered",
  "forged",
  "redefined",
] as const;
export const MODULES = ["Main", "Dep", "Dep.Base", "Other"] as const;

const REUSED = "reused-oleans=2";
const LOC = "reused-loc=unmeasured";
const DIGEST = C.sha256Digest("a");

export const SEGMENTS = {
  whole: `${REUSED}(${DIGEST}); ${LOC}`,
  zeroModules: `reused-oleans=0(${DIGEST}); ${LOC}`,
  noDigest: `${REUSED}; ${LOC}`,
  shortDigest: `${REUSED}(sha256:ab); ${LOC}`,
  trailing: `${REUSED}(${DIGEST})x; ${LOC}`,
  noLoc: `${REUSED}(${DIGEST})`,
  measured: `${REUSED}(${DIGEST}); reused-loc=0`,
  locOnly: LOC,
  reversed: `${LOC}; ${REUSED}(${DIGEST})`,
  twice: `${REUSED}(${DIGEST}); ${LOC}; ${REUSED}(${DIGEST}); ${LOC}`,
  forbidsClaimed: "forbidden-decls=Seam.a",
} as const;

export const SEGMENT_KEYS = [
  "whole",
  "zeroModules",
  "noDigest",
  "shortDigest",
  "trailing",
  "noLoc",
  "measured",
  "locOnly",
  "reversed",
  "twice",
  "forbidsClaimed",
] as const satisfies ReadonlyArray<keyof typeof SEGMENTS>;

export interface Side {
  readonly budget: number;
  readonly reuse: number;
  readonly mixed: boolean;
  readonly forbid: number;
  readonly premises: number;
  readonly imports: (typeof IMPORTS)[number];
}

export const sortUnique = (xs: ReadonlyArray<string>) =>
  Arr.dedupe(Arr.sort(xs, Order.String));

export const codesOf = (verdict: V.StatementImmutabilityVerdict) =>
  sortUnique(Arr.map(verdict.violations, (v) => v.code));

const evidenceOf = (input: {
  readonly premises: ReadonlyArray<C.SurvivingPremise> | undefined;
  readonly reuse: string;
}) =>
  Arr.join(
    [
      "lean4 kernel: axiom-free proof",
      ...(input.premises === undefined
        ? []
        : [C.premisesEvidence(input.premises)]),
      `mem=systemd; sandbox=bwrap${input.reuse}`,
    ],
    "; "
  );

const premisesOf = (side: Pick<Side, "premises">) => {
  const picked = PREMISE_SETS[side.premises];
  return picked === undefined
    ? undefined
    : Arr.flatMap(picked, (i) => Arr.take(Arr.drop(PREMISES, i), 1));
};

const receiptOf = (
  label: string,
  side: Side,
  moduleName = "Main"
): C.VerificationReceipt => {
  const premises = premisesOf(side);
  const forbids = FORBIDS[side.forbid] ?? [];
  const claim = (name: string, reuse: number): C.SurfaceClaim => ({
    name,
    status: "proven",
    evidence: evidenceOf({ premises, reuse: REUSE[reuse] ?? "" }),
    ...(premises === undefined ? {} : { premises }),
  });
  const claims = [
    claim(`${moduleName}.own`, side.reuse),
    claim("Dep.used", side.mixed ? (side.reuse + 1) % 3 : side.reuse),
  ];
  const hypothesisCount = premises?.length ?? 0;
  return {
    moduleName,
    specHash: C.sha256Digest(label),
    backend: "lean4",
    toolchain: TOOLCHAIN,
    tcbLoc: 10,
    deBruijnBudgetLoc: side.budget,
    policy: C.makeVerificationPolicy({
      ...C.DEFAULT_VERIFICATION_POLICY,
      maxTcbLoc: side.budget,
    }),
    theoremCount: 2,
    claims,
    ...(hypothesisCount === 0
      ? {}
      : {
          vacuity: Arr.map(claims, ({ name }) => ({
            name,
            status: "unwitnessed" as const,
            hypothesisCount,
          })),
        }),
    mode: "strict",
    ...(forbids.length === 0 ? {} : { forbiddenDecls: forbids }),
  };
};

const theoremOf = (
  name: string,
  module: string,
  rawType: string
): V.InspectedTheoremStatement => ({
  name,
  module,
  levelParams: [],
  elaboratedType: rawType,
  rawType,
  statementHash: V.computeStatementHash({ name, levelParams: [], rawType }),
  transitiveClosureHash: C.sha256Digest(`${name} ${rawType}`),
  axioms: [],
  directReferences: [],
  closureNames: [],
});

const reportOf = (label: string, side: Side): V.StatementInspectReport => {
  const body = {
    moduleName: "Main",
    specHash: C.sha256Digest(label),
    toolchain: TOOLCHAIN,
    theorems: [theoremOf("Main.own", "Main", "C(True,[])")],
    closure: [
      {
        name: "Dep.limit",
        module: "Dep",
        kind: "def",
        levelParams: [],
        elaboratedType: "Nat",
        rawType: "C(Nat,[])",
        elaboratedValue: "limit",
        rawValue: side.imports === "redefined" ? "N9" : "N5",
        axioms: [],
        references: [],
      } as const,
    ],
  };
  const imported = {
    ...theoremOf(
      "Dep.used",
      "Dep",
      side.imports === "altered" ? "C(False,[])" : "C(True,[])"
    ),
    directReferences: ["Dep.limit"],
    closureNames: ["Dep.limit"],
  };
  const importedTheorems =
    side.imports === "omitted" ? {} : { importedTheorems: [imported] as const };
  return {
    ...body,
    ...importedTheorems,
    schemaVersion: V.STATEMENT_INSPECT_SCHEMA_VERSION,
    backend: "lean4",
    zeroCache: true,
    cacheBypassed: true,
    cacheHits: 0,
    sandbox: "bwrap",
    memGuard: "systemd",
    reportDigest: V.computeStatementReportDigest(
      side.imports === "forged"
        ? { ...body, importedTheorems: [{ ...imported, module: "Main" }] }
        : { ...body, ...importedTheorems }
    ),
  };
};

const blankReport = (
  label: string,
  limit?: string
): V.StatementInspectReport => {
  const body = {
    moduleName: "Main",
    specHash: C.sha256Digest(label),
    toolchain: TOOLCHAIN,
    theorems: [],
    closure:
      limit === undefined
        ? []
        : [
            {
              name: "Main.gift",
              module: "Main",
              kind: "axiom",
              levelParams: [],
              elaboratedType: limit,
              rawType: `C(${limit},[])`,
              elaboratedValue: null,
              rawValue: null,
              axioms: ["Main.gift"],
              references: [],
            } as const,
          ],
  };
  return {
    ...body,
    schemaVersion: V.STATEMENT_INSPECT_SCHEMA_VERSION,
    backend: "lean4",
    zeroCache: true,
    cacheBypassed: true,
    cacheHits: 0,
    sandbox: "bwrap",
    memGuard: "systemd",
    reportDigest: V.computeStatementReportDigest(body),
  };
};

const expectedCodes = (base: Side, head: Side) => {
  const codes: Array<V.StatementImmutabilityViolationCode> = [];
  if (head.budget > base.budget) codes.push("budget-raised");
  if (head.mixed || base.mixed || head.reuse !== base.reuse)
    codes.push("dependency-altered");
  const kept: ReadonlyArray<string> = FORBIDS[head.forbid] ?? [];
  if (Arr.some(FORBIDS[base.forbid] ?? [], (name) => !kept.includes(name)))
    codes.push("forbid-dropped");
  const [before, after] = [premisesOf(base), premisesOf(head)];
  if (
    before !== undefined &&
    (after === undefined ||
      Arr.some(after, (p) => !Arr.some(before, (q) => q.digest === p.digest)))
  )
    codes.push("premise-altered");
  if (base.imports === "forged" || head.imports === "forged")
    codes.push("invalid-receipt");
  if (base.imports === "omitted")
    codes.push("unmatched-receipt", "statement-altered");
  else if (head.imports === "omitted")
    codes.push("theorem-deleted", "statement-altered");
  else if ((base.imports === "altered") !== (head.imports === "altered"))
    codes.push("statement-altered");
  else if ((base.imports === "redefined") !== (head.imports === "redefined"))
    codes.push("closure-altered", "statement-altered");
  return sortUnique(codes);
};

export const immutabilityScopeOps = {
  receiptOf,
  reportOf,
  blankReport,
  expectedCodes,
};
