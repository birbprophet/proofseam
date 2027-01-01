import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";

const TOOLCHAIN = "leanprover/lean4:v4.36.0";
export const GIFT = "Main.gift";
export const CHANGES = [
  "none",
  "altered",
  "redefined",
  "assumed",
  "retyped",
  "downgraded",
] as const;
export type Change = (typeof CHANGES)[number];
type Mode = "reports" | "signatures" | "hashes" | "none";

const definition = (value: string): V.StatementClosureEntry => ({
  name: "Main.P",
  module: "Main",
  kind: "def",
  levelParams: [],
  elaboratedType: "Prop",
  rawType: "S(0)",
  elaboratedValue: value,
  rawValue: `C(${value},[])`,
  axioms: [],
  references: [],
});

export const rowOf = (input: {
  readonly name: string;
  readonly rawType: string;
  readonly axioms: ReadonlyArray<string>;
  readonly definitions: ReadonlyArray<V.StatementClosureEntry>;
}): V.InspectedTheoremStatement => {
  const { name, rawType, axioms, definitions } = input;
  const names = Arr.map(definitions, (d) => d.name);
  return {
    name,
    module: "Main",
    levelParams: [],
    elaboratedType: rawType,
    rawType,
    statementHash: V.computeStatementHash({ name, levelParams: [], rawType }),
    transitiveClosureHash: V.computeTransitiveClosureHash({
      toolchain: TOOLCHAIN,
      name,
      levelParams: [],
      rawType,
      axioms,
      definitions,
    }),
    axioms,
    directReferences: names,
    closureNames: names,
  };
};

export const sideOf = (input: {
  readonly moduleName: string;
  readonly change: Change;
  readonly mode: Mode;
  readonly head: boolean;
}) => {
  const { moduleName, mode, head } = input;
  const change = head ? input.change : "none";
  const specHash = C.sha256Digest(
    head && input.change !== "none" ? "head" : "base"
  );
  const closure = [definition(change === "redefined" ? "False" : "True")];
  const usesGift = input.change === "retyped";
  const target = rowOf({
    name: "target",
    rawType: change === "altered" ? "C(True,[])" : "C(Main.P,[])",
    axioms: [
      ...(change === "assumed" ? ["Main.extra", "Main.more"] : []),
      ...(usesGift ? [GIFT] : []),
      "propext",
    ],
    definitions: change === "altered" ? [] : closure,
  });
  const other = rowOf({
    name: "other",
    rawType: "C(True,[])",
    axioms: [],
    definitions: [],
  });
  const theorems = [other, target];
  const gift = rowOf({
    name: GIFT,
    rawType: change === "retyped" ? "C(False,[])" : "C(True,[])",
    axioms: [GIFT],
    definitions: [],
  });
  const receipt: C.VerificationReceipt = {
    moduleName,
    specHash,
    backend: "lean4",
    toolchain: TOOLCHAIN,
    tcbLoc: 2,
    deBruijnBudgetLoc: 2_200,
    policy: C.DEFAULT_VERIFICATION_POLICY,
    theoremCount: 2,
    claims: Arr.map(theorems, (thm) => ({
      name: thm.name,
      status:
        thm.name === "target" && change === "downgraded"
          ? ("assumed" as const)
          : ("proven" as const),
      evidence: Arr.join(
        [
          thm.axioms.length === 0
            ? "lean4 kernel: axiom-free proof"
            : `lean4 kernel proof; axioms: ${Arr.join(thm.axioms, ",")}`,
          ...(mode === "none" ? [] : [`stmt=${thm.statementHash}`]),
          "mem=systemd",
          "sandbox=bwrap",
        ],
        "; "
      ),
    })),
    mode: "strict",
  };
  const body = {
    moduleName,
    specHash,
    toolchain: TOOLCHAIN,
    theorems,
    ...(usesGift ? { expectedAxioms: Arr.of(gift) } : {}),
    closure,
  };
  const report: V.StatementInspectReport = {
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
  const signatures = Arr.map(theorems, (thm) => ({
    name: thm.name,
    statementHash: thm.statementHash,
    statement: thm.rawType,
    allowedAxioms: thm.axioms,
  }));
  return { receipt, report, signatures };
};

export const compare = (input: {
  readonly mode: Mode;
  readonly pairs: ReadonlyArray<{
    readonly moduleName: string;
    readonly change: Change;
  }>;
}) => {
  const { mode, pairs } = input;
  const side = (head: boolean) =>
    Arr.map(pairs, (pair) => sideOf({ ...pair, mode, head }));
  const [base, head] = [side(false), side(true)];
  const statements = (sides: typeof base) => {
    if (mode === "reports") return Arr.map(sides, (s) => s.report);
    return mode === "signatures"
      ? Arr.flatMap(sides, (s) => s.signatures)
      : undefined;
  };
  const [was, now] = [statements(base), statements(head)];
  return V.compareStatementImmutability({
    baseReceipt: Arr.map(base, (s) => s.receipt),
    headReceipt: Arr.map(head, (s) => s.receipt),
    ...(was === undefined || now === undefined
      ? {}
      : { baseStatements: was, headStatements: now }),
  });
};

export const coherent = (verdict: V.StatementImmutabilityVerdict) => {
  const subjects = Arr.flatMap(verdict.violations, (v) =>
    v.theoremName === undefined
      ? []
      : [`${v.code} ${v.moduleName}::${v.theoremName}`]
  );
  assert.strictEqual(new Set(subjects).size, subjects.length);
  const refused = new Set(
    Arr.flatMap(verdict.violations, (v) =>
      v.theoremName === undefined ? [] : [`${v.moduleName}::${v.theoremName}`]
    )
  );
  const listed = [
    ...verdict.preservedTheorems,
    ...verdict.strengthenedTheorems,
    ...verdict.addedTheorems,
  ];
  assert.strictEqual(new Set(listed).size, listed.length);
  for (const name of listed) assert.isFalse(refused.has(name), name);
};

const targetCodes = (change: Change, mode: Mode): ReadonlyArray<string> => {
  if (change === "none") return [];
  if (mode === "none") {
    const extra = {
      assumed: ["axiom-added"],
      downgraded: ["status-downgraded"],
    };
    return Arr.sort(
      [
        ...(change === "assumed" || change === "downgraded"
          ? extra[change]
          : []),
        "statement-altered",
      ],
      Order.String
    );
  }
  if (change === "redefined")
    return mode === "reports" ? ["closure-altered"] : [];
  return {
    altered: ["statement-altered"],
    assumed: ["axiom-added"],
    retyped: [],
    downgraded: ["status-downgraded"],
  }[change];
};

export const immutabilityReportOps = { targetCodes };
