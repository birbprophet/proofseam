import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Order from "effect/Order";

import type { Tape } from "../../tape-replay.fake.ts";

export const TOOLCHAIN = "leanprover/lean4:v4.36.0";
export const GIFT = "Main.gift";
export const STATES = [
  "honest",
  "retyped",
  "relevelled",
  "reprinted",
  "redefined",
  "absent",
  "unlisted",
  "unused",
] as const;
type State = (typeof STATES)[number];

const sortUnique = (xs: ReadonlyArray<string>) =>
  Arr.dedupe(Arr.sort(xs, Order.String));
export const codesOf = (verdict: V.StatementImmutabilityVerdict) =>
  sortUnique(
    Arr.map(verdict.violations, (v) => `${v.code} ${v.theoremName ?? ""}`)
  );

export const definition = (value: string): V.StatementClosureEntry => ({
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

const rowOf = (input: {
  readonly name: string;
  readonly rawType: string;
  readonly levelParams?: ReadonlyArray<string>;
  readonly elaboratedType?: string;
  readonly axioms: ReadonlyArray<string>;
  readonly definitions: ReadonlyArray<V.StatementClosureEntry>;
}): V.InspectedTheoremStatement => {
  const { name, rawType, axioms, definitions } = input;
  const levelParams = input.levelParams ?? [];
  const names = Arr.map(definitions, (d) => d.name);
  return {
    name,
    module: "Main",
    levelParams,
    elaboratedType: input.elaboratedType ?? rawType,
    rawType,
    statementHash: V.computeStatementHash({ name, levelParams, rawType }),
    transitiveClosureHash: V.computeTransitiveClosureHash({
      toolchain: TOOLCHAIN,
      name,
      levelParams,
      rawType,
      axioms,
      definitions,
    }),
    axioms,
    directReferences: names,
    closureNames: names,
  };
};

export const reportOf = (input: {
  readonly label: string;
  readonly theorem: V.InspectedTheoremStatement;
  readonly axioms: ReadonlyArray<V.InspectedTheoremStatement>;
  readonly closure: ReadonlyArray<V.StatementClosureEntry>;
}): V.StatementInspectReport => {
  const body = {
    moduleName: "Main",
    specHash: C.sha256Digest(input.label),
    toolchain: TOOLCHAIN,
    theorems: [input.theorem],
    ...(Arr.isReadonlyArrayNonEmpty(input.axioms)
      ? { expectedAxioms: input.axioms }
      : {}),
    closure: input.closure,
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

const sideOf = (label: string, state: State, claimed: boolean) => {
  const used = state === "unused" ? ["propext"] : [GIFT, "propext"];
  const closure = [definition(state === "redefined" ? "False" : "True")];
  const axiom = rowOf({
    name: GIFT,
    rawType: state === "retyped" ? "C(False,[])" : "C(Main.P,[])",
    levelParams: state === "relevelled" ? ["u"] : [],
    elaboratedType: state === "reprinted" ? "Main.Q" : "Main.P",
    axioms: [GIFT],
    definitions: closure,
  });
  const theorem = rowOf({
    name: "Main.ok",
    rawType: "C(True,[])",
    axioms: used,
    definitions: [],
  });
  const receipt: C.VerificationReceipt = {
    moduleName: "Main",
    specHash: C.sha256Digest(label),
    backend: "lean4",
    toolchain: TOOLCHAIN,
    tcbLoc: 2,
    deBruijnBudgetLoc: 2_200,
    policy: C.DEFAULT_VERIFICATION_POLICY,
    theoremCount: 1,
    claims: [
      ...(claimed
        ? [
            {
              name: GIFT,
              status: "assumed",
              evidence: "expected axiom",
            } as const,
          ]
        : []),
      {
        name: "Main.ok",
        status: "assumed",
        evidence: `lean4 kernel proof; axioms: ${Arr.join(used, ",")}; stmt=${theorem.statementHash}; mem=systemd; sandbox=bwrap`,
      },
    ],
    mode: "strict",
  };
  const other = rowOf({
    name: "Main.other",
    rawType: "C(True,[])",
    axioms: ["Main.other"],
    definitions: [],
  });
  return {
    receipt,
    signatures: [
      {
        name: "Main.ok",
        statementHash: theorem.statementHash,
        statement: "True",
        allowedAxioms: used,
      },
    ],
    report: reportOf({
      label,
      theorem,
      axioms: state === "absent" ? [] : [state === "unlisted" ? other : axiom],
      closure,
    }),
  };
};

export const axiomRowsOps = { sideOf };

const typed = (state: State) => state !== "absent" && state !== "unlisted";
const plain = (state: State) => (state === "unused" ? "honest" : state);

export const expectedCodes = (input: {
  readonly before: State;
  readonly after: State;
  readonly claimed: boolean;
  readonly changed: boolean;
  readonly allowed: boolean;
  readonly mode: "reports" | "signatures" | "none";
}) => {
  const { before, after, claimed, changed, allowed, mode } = input;
  const assumed = (state: State) => claimed || state !== "unused";
  const added =
    before === "unused" && after !== "unused" && !allowed
      ? ["axiom-added Main.ok"]
      : [];
  if (!assumed(before) || !assumed(after)) return added;
  const altered = [...added, `statement-altered ${GIFT}`].sort();
  if (mode !== "reports" || !typed(before) || !typed(after))
    return changed ? altered : added;
  const [was, now] = [plain(before), plain(after)];
  if (was === now) return added;
  return Arr.every([was, now], (s) => s === "honest" || s === "redefined")
    ? [...added, `closure-altered ${GIFT}`].sort()
    : altered;
};

export const FORGERIES = [
  "none",
  "statementHash",
  "closureHash",
  "closureNames",
  "danglingReference",
  "duplicate",
  "namesTheorem",
  "digestOmitsAxioms",
  "digestOfOtherAxiom",
  "digestOfOtherModule",
] as const;

export const ROWS = {
  stated: "stated",
  noAxioms: "stated",
  missing: "spoofing",
  duplicate: "spoofing",
  namesTheorem: "spoofing",
  kernelName: "spoofing",
  foreignModule: "spoofing",
  notItself: "spoofing",
  malformed: "spoofing",
  beforeTheorem: "spoofing",
  afterDefinition: "spoofing",
  unexpected: "unexpected-axiom",
  forbidden: "unexpected-axiom",
  unresolved: "spoofing",
} as const;

export const refClosureHash = (input: {
  readonly toolchain: string;
  readonly name: string;
  readonly levelParams: ReadonlyArray<string>;
  readonly rawType: string;
  readonly axioms: ReadonlyArray<string>;
  readonly definitions: ReadonlyArray<V.StatementClosureEntry>;
}): C.Sha256Digest =>
  C.sha256Digest(
    C.canonicalJson({
      schema: "statement-inspect-closure/1",
      toolchain: input.toolchain,
      theorem: {
        name: input.name,
        levelParams: [...input.levelParams],
        rawType: input.rawType,
        axioms: sortUnique(input.axioms),
      },
      definitions: Arr.map(
        Arr.sortWith(input.definitions, (d) => d.name, Order.String),
        (d) => ({
          name: d.name,
          module: d.module,
          kind: d.kind,
          levelParams: [...d.levelParams],
          rawType: d.rawType,
          rawValue: d.rawValue,
          axioms: sortUnique(d.axioms),
          references: sortUnique(d.references),
        })
      ),
    })
  );

export const genSharedDag = (t: Tape) => {
  const defCount = t.int(1, 10);
  const thmCount = t.int(2, 6);
  const flip = () => t.int(0, 1) === 1;
  const names = Arr.map(Arr.range(0, defCount - 1), (i) =>
    i === 0 ? 'Mod."q"\\d' : `Mod.d${String(i)}`
  );
  const defs: Array<V.StatementClosureEntry> = Arr.map(names, (name, i) => {
    const refs =
      i + 1 < defCount
        ? Arr.map(
            Arr.filter(Arr.range(i + 1, defCount - 1), () => flip()),
            (j) => names[j] ?? ""
          )
        : [];
    let axs: Array<string> = [];
    const axPick = t.int(0, 2);
    if (axPick === 0) axs = ["propext", "Classical.choice", "propext"];
    else if (axPick === 1) axs = ["Quot.sound"];
    return {
      name,
      module: "Mod",
      kind: flip() ? "def" : "abbrev",
      levelParams: flip() ? ["u", "v"] : [],
      elaboratedType: "Prop",
      rawType: `F(S(${String(i)}),S(0))`,
      elaboratedValue: flip() ? "val" : null,
      rawValue: flip() ? `C(X${String(i)},[])` : null,
      axioms: axs,
      references: refs,
    };
  });
  const sharedRoot = names[0];
  const thms = Arr.map(Arr.range(0, thmCount - 1), (i) => ({
    name: `Mod.t${String(i)}`,
    module: "Mod",
    levelParams: flip() ? ["u"] : [],
    elaboratedType: "Prop",
    rawType: `C(T${String(i)},[])`,
    axioms: flip() ? ["Quot.sound", "propext"] : [],
    directReferences:
      i < 2 || defCount === 1
        ? [sharedRoot]
        : [names[t.int(0, defCount - 1)] ?? sharedRoot],
  }));
  return { defs, thms };
};

export const ROW_KEYS = [
  "stated",
  "noAxioms",
  "missing",
  "duplicate",
  "namesTheorem",
  "kernelName",
  "foreignModule",
  "notItself",
  "malformed",
  "beforeTheorem",
  "afterDefinition",
  "unexpected",
  "forbidden",
  "unresolved",
] as const satisfies ReadonlyArray<keyof typeof ROWS>;
