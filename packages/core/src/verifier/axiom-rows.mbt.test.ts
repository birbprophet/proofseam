import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import type * as S from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";

const TIMEOUT = 60_000;
const TOOLCHAIN = "leanprover/lean4:v4.36.0";
const GIFT = "Main.gift";
const STATES = [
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
const codesOf = (verdict: V.StatementImmutabilityVerdict) =>
  sortUnique(
    Arr.map(verdict.violations, (v) => `${v.code} ${v.theoremName ?? ""}`)
  );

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

const reportOf = (input: {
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

const typed = (state: State) => state !== "absent" && state !== "unlisted";
const plain = (state: State) => (state === "unused" ? "honest" : state);

const expectedCodes = (input: {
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

it.effect(
  "reads a type for every axiom that a theorem uses and refuses missing, misplaced, or inconsistent axiom rows",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { fault: ROW_KEYS },
        prop: ({ fault }) =>
          Effect.sync(() => {
            const row = (
              tag: string,
              name: string,
              patch: Readonly<Record<string, S.Json>> = {}
            ) =>
              `n:${tag}:${JSON.stringify({
                name,
                module: "Dep",
                levelParams: [],
                elaboratedType: "Main.P",
                rawType: "C(Main.P,[])",
                axioms: [name],
                directReferences: ["Main.P"],
                ...patch,
              })}`;
            const theorem = row("THM", "Main.ok", {
              module: "Main",
              axioms: fault === "noAxioms" ? ["propext"] : [GIFT, "propext"],
            });
            const gift = row("AXM", GIFT);
            const def = `n:DEF:${JSON.stringify(definition("True"))}`;
            const rows = {
              stated: [theorem, gift, def],
              noAxioms: [theorem, def],
              missing: [theorem, def],
              duplicate: [theorem, gift, gift, def],
              namesTheorem: [
                theorem,
                gift,
                row("AXM", "Main.ok", { axioms: ["Main.ok"] }),
                def,
              ],
              kernelName: [theorem, gift, row("AXM", "propext"), def],
              foreignModule: [
                theorem,
                row("AXM", GIFT, { module: "Other" }),
                def,
              ],
              notItself: [theorem, row("AXM", GIFT, { axioms: [] }), def],
              malformed: [theorem, row("AXM", GIFT, { rawType: 1 }), def],
              beforeTheorem: [gift, theorem, def],
              afterDefinition: [theorem, def, gift],
              unexpected: [theorem, gift, row("AXM", "Main.stray"), def],
              forbidden: [
                theorem,
                row("AXM", GIFT, { axioms: [GIFT, "sorryAx"] }),
                def,
              ],
              unresolved: [
                theorem,
                row("AXM", GIFT, { directReferences: ["Main.gone"] }),
                def,
              ],
            }[fault];
            const parsed = V.parseStatementInspectorOutput({
              output: `${Arr.join(
                ["n:START:v", "n:MOD:Dep", "n:MOD:Main", ...rows, "n:END"],
                "\n"
              )}\n`,
              nonce: "n",
              expectedVersion: "v",
              toolchain: TOOLCHAIN,
              moduleName: "Main",
              specHash: C.sha256Digest("spec"),
              closureModules: ["Dep", "Main"],
              stdAllowedPrefixes: [],
              expectedAxioms: [GIFT, "Main.ok"],
              includeImports: true,
              sandbox: "bwrap",
              memGuard: "systemd",
            });
            const label = JSON.stringify({ fault, parsed });
            assert.strictEqual(
              Result.isSuccess(parsed) ? "stated" : parsed.failure.code,
              ROWS[fault],
              label
            );
            if (Result.isSuccess(parsed)) {
              const report = parsed.success;
              assert.strictEqual(
                "expectedAxioms" in report,
                fault === "stated",
                label
              );
              assert.deepStrictEqual(
                Arr.map(report.theorems, (t) => t.name),
                ["Main.ok"],
                label
              );
              assert.strictEqual("importedTheorems" in report, false, label);
              const { reportDigest, ...body } = report;
              assert.strictEqual(
                reportDigest,
                V.computeStatementReportDigest(body),
                label
              );
              if (fault === "stated") {
                assert.deepStrictEqual(
                  Arr.map(report.expectedAxioms ?? [], (a) => [
                    a.name,
                    a.module,
                    ...a.closureNames,
                  ]),
                  [[GIFT, "Dep", "Main.P"]],
                  label
                );
              }
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const FORGERIES = [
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

it.effect(
  "refuses axiom entries that contradict their hashes, repeat a name, or escape the report digest",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { forgery: FORGERIES, side: ["base", "head"] as const },
        prop: ({ forgery, side }) =>
          Effect.sync(() => {
            const { receipt, report } = sideOf("base", "honest", true);
            const [theorem] = report.theorems;
            const [axiom] = report.expectedAxioms ?? [];
            assert.isDefined(theorem);
            assert.isDefined(axiom);
            const forged = C.sha256Digest("forged");
            const axioms = {
              none: [axiom],
              statementHash: [{ ...axiom, statementHash: forged }],
              closureHash: [{ ...axiom, transitiveClosureHash: forged }],
              closureNames: [{ ...axiom, closureNames: [] }],
              danglingReference: [
                { ...axiom, directReferences: ["Main.P", "Main.missing"] },
              ],
              duplicate: [axiom, axiom],
              namesTheorem: [axiom, theorem],
              digestOmitsAxioms: [axiom],
              digestOfOtherAxiom: [axiom],
              digestOfOtherModule: [axiom],
            }[forgery];
            const altered = reportOf({
              label: "base",
              theorem,
              axioms,
              closure: report.closure,
            });
            const { expectedAxioms: _, ...untyped } = altered;
            const digested = {
              digestOmitsAxioms: untyped,
              digestOfOtherAxiom: {
                ...untyped,
                expectedAxioms: [{ ...axiom, transitiveClosureHash: forged }],
              },
              digestOfOtherModule: {
                ...untyped,
                expectedAxioms: [{ ...axiom, module: "Dep" }],
              },
            };
            const statements =
              forgery === "digestOmitsAxioms" ||
              forgery === "digestOfOtherAxiom" ||
              forgery === "digestOfOtherModule"
                ? {
                    ...altered,
                    reportDigest: V.computeStatementReportDigest(
                      digested[forgery]
                    ),
                  }
                : altered;
            const result = V.compareStatementImmutability({
              baseReceipt: receipt,
              headReceipt: receipt,
              baseStatements: side === "base" ? statements : report,
              headStatements: side === "head" ? statements : report,
            });
            const expected = {
              none: [],
              statementHash: ["invalid-receipt", "statement-altered"],
              closureHash: ["invalid-receipt"],
              closureNames: ["closure-altered", "invalid-receipt"],
              danglingReference: ["invalid-receipt"],
              duplicate: ["invalid-receipt"],
              namesTheorem: ["invalid-receipt"],
              digestOmitsAxioms: ["invalid-receipt"],
              digestOfOtherAxiom: ["invalid-receipt"],
              digestOfOtherModule: ["invalid-receipt"],
            }[forgery];
            const named = forgery === "namesTheorem" ? "Main.ok" : GIFT;
            const subject = Str.startsWith("digest")(forgery) ? "" : named;
            assert.deepStrictEqual(
              codesOf(result),
              Arr.map(expected, (code) => `${code} ${subject}`),
              JSON.stringify({ forgery, side, result })
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const ROWS = {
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
const ROW_KEYS = [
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

it.effect(
  "requires one unchanged type and closure for every assumed axiom, claimed or not and allowlisted or not, once sources change",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          before: STATES,
          after: STATES,
          claimed: [false, true] as const,
          changed: [false, true] as const,
          allowed: [false, true] as const,
          mode: ["reports", "signatures", "none"] as const,
        },
        prop: (axes) =>
          Effect.sync(() => {
            const { before, after, claimed, changed, allowed, mode } = axes;
            const base = sideOf("base", before, claimed);
            const head = sideOf(changed ? "head" : "base", after, claimed);
            const result = V.compareStatementImmutability({
              baseReceipt: base.receipt,
              headReceipt: head.receipt,
              ...{
                reports: {
                  baseStatements: base.report,
                  headStatements: head.report,
                },
                signatures: {
                  baseStatements: base.signatures,
                  headStatements: head.signatures,
                },
                none: {},
              }[mode],
              ...(allowed
                ? {
                    allowedStandardAxioms: [...C.STANDARD_KERNEL_AXIOMS, GIFT],
                  }
                : {}),
            });
            assert.deepStrictEqual(
              codesOf(result),
              expectedCodes(axes),
              JSON.stringify({ axes, result })
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "matches canonical transitive closure hashes across random shared DAGs",
  () =>
    Effect.gen(function* () {
      const refClosureHash = (input: {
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
      const res = yield* checkTape({
        runs: 60,
        gen: (t) => {
          const defCount = t.int(1, 10);
          const thmCount = t.int(2, 6);
          const flip = () => t.int(0, 1) === 1;
          const names = Arr.map(Arr.range(0, defCount - 1), (i) =>
            i === 0 ? 'Mod."q"\\d' : `Mod.d${String(i)}`
          );
          const defs: Array<V.StatementClosureEntry> = Arr.map(
            names,
            (name, i) => {
              const refs =
                i + 1 < defCount
                  ? Arr.map(
                      Arr.filter(Arr.range(i + 1, defCount - 1), () => flip()),
                      (j) => names[j] ?? ""
                    )
                  : [];
              let axs: Array<string> = [];
              const axPick = t.int(0, 2);
              if (axPick === 0)
                axs = ["propext", "Classical.choice", "propext"];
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
            }
          );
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
        },
        prop: ({ defs, thms }) =>
          Effect.sync(() => {
            const nonce = "EQV";
            const lines = [
              `${nonce}:START:4.36.0`,
              `${nonce}:MOD:Mod`,
              ...Arr.map(thms, (th) => `${nonce}:THM:${C.canonicalJson(th)}`),
              ...Arr.map(defs, (d) => `${nonce}:DEF:${C.canonicalJson(d)}`),
              `${nonce}:END`,
            ];
            const parsed = V.parseStatementInspectorOutput({
              output: `${Arr.join(lines, "\n")}\n`,
              nonce,
              expectedVersion: "4.36.0",
              toolchain: TOOLCHAIN,
              moduleName: "Mod",
              specHash: C.sha256Digest("spec"),
              closureModules: ["Mod"],
              stdAllowedPrefixes: [],
              sandbox: "none",
              memGuard: "none",
            });
            assert(Result.isSuccess(parsed));
            const byName = new Map(
              Arr.map(parsed.success.closure, (d) => [d.name, d] as const)
            );
            for (const thm of parsed.success.theorems) {
              const subDefs = Arr.map(thm.closureNames, (n) => {
                const found = byName.get(n);
                assert.isDefined(found);
                return found;
              });
              const expected = refClosureHash({
                toolchain: TOOLCHAIN,
                name: thm.name,
                levelParams: thm.levelParams,
                rawType: thm.rawType,
                axioms: thm.axioms,
                definitions: subDefs,
              });
              assert.strictEqual(thm.transitiveClosureHash, expected);
              assert.strictEqual(
                V.computeTransitiveClosureHash({
                  toolchain: TOOLCHAIN,
                  name: thm.name,
                  levelParams: thm.levelParams,
                  rawType: thm.rawType,
                  axioms: thm.axioms,
                  definitions: subDefs,
                }),
                expected
              );
            }
            assert.strictEqual(
              parsed.success.reportDigest,
              V.computeStatementReportDigest(parsed.success)
            );
            const d0 = defs[0];
            if (d0 !== undefined) {
              const h1 = V.computeTransitiveClosureHash({
                toolchain: TOOLCHAIN,
                name: "Mod.t0",
                levelParams: [],
                rawType: "S(0)",
                axioms: [],
                definitions: [d0],
              });
              const h2 = V.computeTransitiveClosureHash({
                toolchain: TOOLCHAIN,
                name: "Mod.t0",
                levelParams: [],
                rawType: "S(0)",
                axioms: [],
                definitions: [{ ...d0, rawType: `${d0.rawType}!` }],
              });
              assert.notStrictEqual(h1, h2);
            }
          }),
      });
      assert.strictEqual(res._tag, "Passed", JSON.stringify(res));
    }),
  TIMEOUT
);
