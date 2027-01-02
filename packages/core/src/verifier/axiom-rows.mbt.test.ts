import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import type * as S from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import {
  axiomRowsOps,
  codesOf,
  definition,
  expectedCodes,
  FORGERIES,
  genSharedDag,
  GIFT,
  refClosureHash,
  reportOf,
  ROW_KEYS,
  ROWS,
  STATES,
  TOOLCHAIN,
} from "./axiom-rows/fixtures.fake.ts";

const { sideOf } = axiomRowsOps;

it.effect(
  "reads a type for every axiom that a theorem uses and refuses missing, misplaced, or inconsistent axiom rows",
  () =>
    Effect.gen(function* () {
      const completedParsed = new Set<string>();
      const completedStated = new Set<string>();
      const completedRefused = new Set<string>();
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
              completedParsed.add(fault);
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
                completedStated.add(fault);
              }
            } else {
              completedRefused.add(fault);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...completedParsed], ["stated", "noAxioms"]);
      assert.sameMembers([...completedStated], ["stated"]);
      assert.sameMembers(
        [...completedRefused],
        Arr.filter(ROW_KEYS, (key) => ROWS[key] !== "stated")
      );
    }),
  { timeout: 60_000 }
);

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
  { timeout: 60_000 }
);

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
  { timeout: 60_000 }
);

it.effect(
  "matches canonical transitive closure hashes across random shared DAGs",
  () =>
    Effect.gen(function* () {
      let completedRuns = 0;
      let expectedTheorems = 0;
      let completedTheorems = 0;
      let completedMutatedDefs = 0;
      const res = yield* checkTape({
        runs: 60,
        gen: genSharedDag,
        prop: ({ defs, thms }) =>
          Effect.sync(() => {
            expectedTheorems += thms.length;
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
              completedTheorems += 1;
            }
            assert.strictEqual(
              parsed.success.reportDigest,
              V.computeStatementReportDigest(parsed.success)
            );
            const d0 = defs[0];
            assert.isDefined(d0);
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
            completedMutatedDefs += 1;
            completedRuns += 1;
          }),
      });
      assert.strictEqual(res._tag, "Passed", JSON.stringify(res));
      assert.strictEqual(completedRuns, 60);
      assert.strictEqual(completedMutatedDefs, 60);
      assert.isAtLeast(expectedTheorems, 120);
      assert.strictEqual(completedTheorems, expectedTheorems);
    }),
  { timeout: 60_000 }
);
