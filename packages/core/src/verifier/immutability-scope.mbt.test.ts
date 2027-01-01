import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import {
  BUDGETS,
  codesOf,
  FORBIDS,
  immutabilityScopeOps,
  IMPORTS,
  MODULES,
  PREMISE_SETS,
  REUSE,
  SEGMENT_KEYS,
  SEGMENTS,
  sortUnique,
  TOOLCHAIN,
  type Side,
} from "./immutability-scope/fixtures.fake.ts";

const { blankReport, expectedCodes, receiptOf, reportOf } =
  immutabilityScopeOps;

it.effect(
  "refuses every malformed dependency record and forbidden names claimed as evidence on either side",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { segment: SEGMENT_KEYS, side: ["base", "head"] as const },
        prop: ({ segment, side }) =>
          Effect.sync(() => {
            const receipt = (text: string): C.VerificationReceipt => ({
              moduleName: "Main",
              specHash: C.sha256Digest("spec"),
              backend: "lean4",
              toolchain: TOOLCHAIN,
              tcbLoc: 1,
              deBruijnBudgetLoc: 2_200,
              policy: C.DEFAULT_VERIFICATION_POLICY,
              theoremCount: 1,
              claims: [
                {
                  name: "Main.own",
                  status: "proven",
                  evidence: `lean4 kernel: axiom-free proof; mem=systemd; sandbox=bwrap; ${text}`,
                },
              ],
            });
            const wellFormed = segment === "whole";
            const altered = receipt(SEGMENTS[segment]);
            const other = receipt(SEGMENTS.whole);
            const result = V.compareStatementImmutability(
              side === "base"
                ? { baseReceipt: altered, headReceipt: other }
                : { baseReceipt: other, headReceipt: altered }
            );
            assert.strictEqual(result.accepted, wellFormed, segment);
            if (!wellFormed)
              assert.include(
                codesOf(result),
                side === "base" ? "invalid-receipt" : "forbidden-gap",
                segment
              );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  { timeout: 30_000 }
);

it.effect(
  "holds an added module to the largest base budget and to recorded olean sets",
  () =>
    Effect.gen(function* () {
      const quiet = {
        mixed: false,
        forbid: 0,
        premises: 0,
        imports: "full",
      } as const;
      const verdict = yield* exhaustive({
        axes: {
          first: BUDGETS,
          second: BUDGETS,
          added: BUDGETS,
          baseReuse: [0, 1, 2] as const,
          addedReuse: [0, 1, 2] as const,
          mixed: [false, true] as const,
        },
        prop: ({ first, second, added, baseReuse, addedReuse, mixed }) =>
          Effect.sync(() => {
            const kept = [
              receiptOf("a", { ...quiet, budget: first, reuse: 0 }, "A"),
              receiptOf(
                "b",
                { ...quiet, budget: second, reuse: baseReuse },
                "B"
              ),
            ];
            const extra = receiptOf(
              "c",
              { ...quiet, budget: added, reuse: addedReuse, mixed },
              "C"
            );
            const result = V.compareStatementImmutability({
              baseReceipt: kept,
              headReceipt: [...kept, extra],
            });
            assert.deepStrictEqual(
              codesOf(result),
              sortUnique([
                ...(added > Math.max(first, second) ? ["budget-raised"] : []),
                ...(mixed || (addedReuse !== 0 && addedReuse !== baseReuse)
                  ? ["dependency-altered"]
                  : []),
              ]),
              JSON.stringify(result)
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  { timeout: 30_000 }
);

it.effect(
  "states imported theorems apart from the module's own and refuses rows from any other module",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0x243_007,
        runs: 1_500,
        gen: (t) => ({
          includeImports: t.int(0, 3) > 0,
          modules: Arr.map(Arr.take(["a", "b", "c"], t.int(0, 3)), () =>
            t.int(0, 9) === 0 ? "Other" : (t.pick(MODULES) ?? "Main")
          ),
        }),
        prop: ({ includeImports, modules }) =>
          Effect.sync(() => {
            const rows = Arr.map(
              modules,
              (module, i) =>
                `n:THM:${JSON.stringify({
                  name: `T.t${String(i)}`,
                  module,
                  levelParams: [],
                  elaboratedType: "True",
                  rawType: "C(True,[])",
                  axioms: [],
                  directReferences: [],
                })}`
            );
            const parsed = V.parseStatementInspectorOutput({
              output: `${Arr.join(
                [
                  "n:START:v",
                  "n:MOD:Dep.Base",
                  "n:MOD:Dep",
                  "n:MOD:Main",
                  ...rows,
                  "n:END",
                ],
                "\n"
              )}\n`,
              nonce: "n",
              expectedVersion: "v",
              toolchain: TOOLCHAIN,
              moduleName: "Main",
              specHash: C.sha256Digest("spec"),
              closureModules: ["Dep.Base", "Dep", "Main"],
              stdAllowedPrefixes: [],
              includeImports,
              sandbox: "bwrap",
              memGuard: "systemd",
            });
            const label = JSON.stringify({ includeImports, modules, parsed });
            const foreign = Arr.some(
              modules,
              (m) => m === "Other" || (m !== "Main" && !includeImports)
            );
            const [code = "stated"] = [
              ...(foreign ? ["spoofing"] : []),
              ...(modules.length === 0 ? ["missing-theorem"] : []),
            ];
            seen.add(code);
            if (Result.isFailure(parsed)) {
              assert.strictEqual(parsed.failure.code, code, label);
              return;
            }
            assert.strictEqual(code, "stated", label);
            const report = parsed.success;
            const split = (own: boolean) =>
              Arr.filter(
                Arr.map(modules, (m, i) => `${m} T.t${String(i)}`),
                (name) => Str.startsWith("Main ")(name) === own
              );
            const names = (
              theorems: ReadonlyArray<V.InspectedTheoremStatement> | undefined
            ) => Arr.map(theorems ?? [], (t) => `${t.module} ${t.name}`);
            assert.deepStrictEqual(names(report.theorems), split(true), label);
            assert.deepStrictEqual(
              names(report.importedTheorems),
              split(false),
              label
            );
            assert.strictEqual(
              "importedTheorems" in report,
              split(false).length > 0,
              label
            );
            const { importedTheorems: _, ...own } = report;
            assert.strictEqual(
              report.reportDigest === V.computeStatementReportDigest(own),
              split(false).length === 0,
              label
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], ["stated", "spoofing", "missing-theorem"]);
    }),
  { timeout: 30_000 }
);

it.effect(
  "reports exactly the raised budgets, altered dependencies, dropped forbids, gained premises, and uncovered imports",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0x243_002,
        runs: 4_000,
        gen: (t) => {
          const calm = t.int(0, 2) > 0;
          const side = (): Side => ({
            budget: t.pick(BUDGETS) ?? 2_200,
            reuse: t.int(0, REUSE.length - 1),
            mixed: t.int(0, 7) === 0,
            forbid: t.int(0, FORBIDS.length - 1),
            premises: t.int(0, PREMISE_SETS.length - 1),
            imports: t.int(0, 1) === 0 ? "full" : (t.pick(IMPORTS) ?? "full"),
          });
          const [base, other] = [side(), side()];
          const change = t.pick([
            "budget",
            "reuse",
            "mixed",
            "forbid",
            "premises",
            "imports",
          ] as const);
          return {
            base,
            head:
              calm && change !== undefined
                ? { ...base, [change]: other[change] }
                : other,
          };
        },
        prop: ({ base, head }) =>
          Effect.sync(() => {
            const result = V.compareStatementImmutability({
              baseReceipt: receiptOf("base", base),
              headReceipt: receiptOf("head", head),
              baseStatements: reportOf("base", base),
              headStatements: reportOf("head", head),
            });
            const expected = expectedCodes(base, head);
            const label = JSON.stringify({ base, head, result });
            assert.deepStrictEqual(codesOf(result), expected, label);
            assert.strictEqual(result.accepted, expected.length === 0, label);
            seen.add(expected.length === 0 ? "accepted" : "");
            if (expected.includes("closure-altered")) seen.add("redefined");
            if (expected.length === 1) seen.add(expected[0] ?? "");
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      for (const code of [
        "accepted",
        "budget-raised",
        "dependency-altered",
        "forbid-dropped",
        "premise-altered",
        "statement-altered",
        "invalid-receipt",
        "redefined",
      ])
        assert.isTrue(seen.has(code), code);
    }),
  { timeout: 30_000 }
);

it.effect(
  "refuses every changed spec hash and every report without theorems when the base claims no theorem, and never lets it trust more",
  () =>
    Effect.gen(function* () {
      const gift: C.SurfaceClaim = {
        name: "Main.gift",
        status: "assumed",
        evidence: "expected axiom",
      };
      const verdict = yield* exhaustive({
        axes: {
          axiom: [false, true] as const,
          reuse: [0, 1, 2] as const,
          budget: BUDGETS,
          before: [0, 1, 2, 3] as const,
          after: [0, 1, 2, 3] as const,
          changed: [false, true] as const,
          reports: ["none", "blank", "retyped", "stating"] as const,
        },
        prop: ({ axiom, reuse, budget, before, after, changed, reports }) =>
          Effect.sync(() => {
            const assumed = axiom ? [gift] : [];
            const side = {
              reuse,
              budget: 2_200,
              mixed: false,
              forbid: after,
              premises: 2,
              imports: "full",
            } as const;
            const headLabel = changed ? "head" : "base";
            const head = receiptOf(headLabel, side);
            const statements = {
              none: {},
              blank: {
                baseStatements: blankReport("base"),
                headStatements: reportOf(headLabel, side),
              },
              retyped: {
                baseStatements: blankReport("base", "True"),
                headStatements: blankReport(headLabel, "False"),
              },
              stating: {
                baseStatements: reportOf("base", side),
                headStatements: reportOf(headLabel, side),
              },
            }[reports];
            const result = V.compareStatementImmutability({
              baseReceipt: {
                ...receiptOf("base", { ...side, budget, forbid: before }),
                vacuity: [],
                theoremCount: 0,
                claims: assumed,
              },
              headReceipt: { ...head, claims: [...assumed, ...head.claims] },
              ...statements,
            });
            assert.deepStrictEqual(
              codesOf(result),
              sortUnique([
                ...(budget < 2_200 ? ["budget-raised"] : []),
                ...(reuse === 0 ? [] : ["dependency-altered"]),
                ...(Arr.every(FORBIDS[before], (name) =>
                  Arr.some(FORBIDS[after], (kept) => kept === name)
                )
                  ? []
                  : ["forbid-dropped"]),
                ...(changed ? ["statement-altered"] : []),
                ...{
                  none: [],
                  blank: ["invalid-receipt"],
                  retyped: ["invalid-receipt", "unmatched-receipt"],
                  stating: ["unmatched-receipt"],
                }[reports],
              ]),
              JSON.stringify(result)
            );
            assert.strictEqual(
              Arr.some(
                result.violations,
                (v) =>
                  v.code === "statement-altered" && v.theoremName === undefined
              ),
              changed,
              JSON.stringify(result)
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  { timeout: 30_000 }
);
