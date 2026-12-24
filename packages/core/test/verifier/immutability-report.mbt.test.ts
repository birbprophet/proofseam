import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Str from "effect/String";

const TIMEOUT = 60_000;
const TOOLCHAIN = "leanprover/lean4:v4.36.0";
const GIFT = "Main.gift";
const CHANGES = [
  "none",
  "altered",
  "redefined",
  "assumed",
  "retyped",
  "downgraded",
] as const;
type Change = (typeof CHANGES)[number];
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

const rowOf = (input: {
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

const sideOf = (input: {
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

const compare = (input: {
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

const coherent = (verdict: V.StatementImmutabilityVerdict) => {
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
  for (const name of [
    ...verdict.preservedTheorems,
    ...verdict.strengthenedTheorems,
  ])
    assert.isFalse(refused.has(name), name);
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

it.effect(
  "reports each changed theorem once per violation class and never as preserved",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          change: CHANGES,
          sibling: CHANGES,
          mode: ["reports", "hashes", "none"] as const,
        },
        prop: ({ change, sibling, mode }) =>
          Effect.sync(() => {
            const result = compare({
              mode,
              pairs: [
                { moduleName: "Main", change },
                { moduleName: "Main.Next", change: sibling },
              ],
            });
            coherent(result);
            const expected = Arr.map(
              [
                ["Main", change],
                ["Main.Next", sibling],
              ] as const,
              ([moduleName, c]) => {
                const codes = targetCodes(c, mode);
                const blind = mode === "none" && c !== "none";
                return {
                  moduleName,
                  codes,
                  kept: [
                    ...(blind ? [] : [`${moduleName}::other`]),
                    ...(codes.length > 0 || c === "retyped"
                      ? []
                      : [`${moduleName}::target`]),
                  ],
                };
              }
            );
            const detail = JSON.stringify({ change, sibling, mode, result });
            for (const { moduleName, codes } of expected)
              assert.deepStrictEqual(
                Arr.flatMap(result.violations, (v) =>
                  v.moduleName === moduleName && v.theoremName === "target"
                    ? [v.code]
                    : []
                ),
                [...codes],
                detail
              );
            assert.deepStrictEqual(
              [...result.preservedTheorems],
              Arr.sort(
                Arr.flatMap(expected, (e) => e.kept),
                Order.String
              ),
              detail
            );
            assert.strictEqual(
              result.accepted,
              Arr.every([change, sibling], (c) =>
                mode === "hashes"
                  ? c === "none" || c === "redefined"
                  : c === "none"
              ),
              detail
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "keeps every distinct cause in a merged finding and states the precise one",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          change: ["altered", "assumed"] as const,
          mode: ["reports", "signatures"] as const,
        },
        prop: ({ change, mode }) =>
          Effect.sync(() => {
            const result = compare({
              mode,
              pairs: [{ moduleName: "Main", change }],
            });
            coherent(result);
            const [finding, ...rest] = result.violations;
            assert.strictEqual(rest.length, 0, JSON.stringify(result));
            const parts = Str.split("; ")(finding?.message ?? "");
            assert.strictEqual(new Set(parts).size, parts.length);
            if (change === "altered") {
              assert.strictEqual(parts.length, 2);
              assert.notInclude(finding?.message, "without verifiable");
            } else {
              assert.strictEqual(parts.length, 4);
              for (const axiom of ["Main.extra", "Main.more"])
                assert.include(finding?.message, axiom);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "keeps module findings apart and drops a theorem with an invalid statement record or a refused improvement",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          fault: ["dropped-names", "duplicate-signature", "upgrade"] as const,
          upgraded: [false, true] as const,
        },
        prop: ({ fault, upgraded }) =>
          Effect.sync(() => {
            const base = sideOf({
              moduleName: "Main",
              change: "none",
              mode: "hashes",
              head: false,
            });
            const weaker: C.VerificationReceipt = {
              ...base.receipt,
              claims: Arr.map(base.receipt.claims, (c) => ({
                ...c,
                status: "assumed" as const,
              })),
            };
            const wasReceipt = upgraded ? weaker : base.receipt;
            const [first] = base.signatures;
            assert.isDefined(first);
            const result = V.compareStatementImmutability({
              baseReceipt:
                fault === "dropped-names"
                  ? { ...wasReceipt, forbiddenDecls: ["Main.a", "Main.b"] }
                  : wasReceipt,
              headReceipt:
                fault === "upgrade"
                  ? {
                      ...base.receipt,
                      claims: Arr.map(base.receipt.claims, (c) =>
                        c.name === "other"
                          ? {
                              ...c,
                              evidence: `${c.evidence}; closure=${C.sha256Digest("x")}; bogus`,
                            }
                          : c
                      ),
                    }
                  : base.receipt,
              ...(fault === "duplicate-signature"
                ? {
                    baseStatements: base.signatures,
                    headStatements: [...base.signatures, first],
                  }
                : {}),
            });
            coherent(result);
            const kept =
              fault === "dropped-names"
                ? ["Main::other", "Main::target"]
                : ["Main::target"];
            const detail = JSON.stringify({ fault, result });
            assert.deepStrictEqual([...result.preservedTheorems], kept, detail);
            assert.deepStrictEqual(
              [...result.strengthenedTheorems],
              upgraded ? kept : [],
              detail
            );
            assert.strictEqual(
              result.violations.length,
              fault === "dropped-names" ? 2 : 1,
              detail
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
