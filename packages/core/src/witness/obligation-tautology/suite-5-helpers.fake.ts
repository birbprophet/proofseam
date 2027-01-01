import * as fs from "node:fs";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import { asJsNode, jsChildEntries, type JsNode } from "../ast-walker.ts";
import { collectDiagnostics } from "../dx.ts";
import { parseSourceSync } from "../js-parse.ts";
import * as W from "../obligation-tautology.ts";
import { assertBudgetCrashRecovery } from "./budget-crash-checks.fake.ts";
import { HELPER_CASES_A } from "./helper-cases-a.fake.ts";
import { HELPER_CASES_B } from "./helper-cases-b.fake.ts";
import { HELPER_CASES_C } from "./helper-cases-c.fake.ts";
import { HELPER_CASES_D } from "./helper-cases-d.fake.ts";
import {
  CIRCULAR,
  IMPORTS,
  it,
  prop,
  UNRESOLVED,
  VACUOUS,
} from "./shared.fake.ts";

const HELPER_CASES = [
  ...HELPER_CASES_A,
  ...HELPER_CASES_B,
  ...HELPER_CASES_C,
  ...HELPER_CASES_D,
];

const toCode = (kind: W.ObligationFindingKind): string => {
  if (kind === "circular-alias") return CIRCULAR;
  if (kind === "unresolved") return UNRESOLVED;
  return VACUOUS;
};

it.effect(
  "resolves sound MBT helper patterns while still catching vacuous and unresolved obligations",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { index: Arr.makeBy(HELPER_CASES.length, (i) => i) },
        prop: ({ index }) =>
          Effect.sync(() => {
            const [name, source, expected] = Arr.getUnsafe(
              HELPER_CASES,
              Number(index)
            );
            const filename = `${name}.mbt.test.ts`;
            const analyze = (copiesEagerly: boolean) =>
              W.detectTautologicalObligations({
                filename,
                source,
                copiesEagerly,
              });
            assert.deepStrictEqual(analyze(false), analyze(true), name);
            const actual = Arr.map(
              collectDiagnostics({ filename, source }),
              (f) => f.code
            );
            assert.deepStrictEqual(actual, expected, name);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);

const BACK_EDGE_CASES = HELPER_CASES.slice(-16);

it.effect(
  "enforces loop back-edge and balanced mutation soundness identically under shared and eager state copies",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          index: Arr.makeBy(BACK_EDGE_CASES.length, (i) => i),
          eager: [0, 1],
        },
        prop: ({ eager, index }) =>
          Effect.sync(() => {
            const [name, source, expected] = Arr.getUnsafe(
              BACK_EDGE_CASES,
              Number(index)
            );
            const actual = Arr.map(
              W.detectTautologicalObligations({
                filename: `${name}.mbt.test.ts`,
                source,
                copiesEagerly: Number(eager) === 1,
              }),
              (f) => toCode(f.kind)
            );
            assert.deepStrictEqual<ReadonlyArray<string>>(
              actual,
              expected,
              `${name} (eager=${String(eager)})`
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);

it.effect(
  "analyzes its own source below 25 million steps and fails closed without a budget",
  () =>
    Effect.gen(function* () {
      const filename = path.join(
        import.meta.dirname,
        "..",
        "obligation-tautology.ts"
      );
      const source = new TextDecoder("utf-8", { fatal: true }).decode(
        fs.readFileSync(filename)
      );
      const verdict = yield* exhaustive({
        axes: { workLimit: [0, 24_999_999] },
        prop: ({ workLimit }) =>
          Effect.sync(() => {
            const findings = W.detectTautologicalObligations({
              filename,
              source,
              workLimit,
            });
            if (workLimit === 0) {
              assert.strictEqual(findings.length, 1);
              assert.strictEqual(findings[0]?.kind, "unresolved");
              assert.strictEqual(findings[0]?.offset, 0);
              assert.strictEqual(findings[0]?.budget?.workLimit, 0);
              assert.isAbove(findings[0]?.budget?.steps ?? 0, 0);
            } else assert.deepStrictEqual(findings, []);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  600_000
);

it.effect(
  "distinguishes work-limit budget exhaustion with active site offsets from parse errors and analyzer crashes",
  () =>
    Effect.gen(function* () {
      const expectedMessage = (steps: number, limit: number) =>
        `Unresolved proof obligation: work-limit budget exhausted (${steps} steps used, limit ${limit}). Split the file or simplify the obligation so analysis finishes within budget.`;
      const buildBudgetProgram = (depth: number, padLines: number) => {
        const padding = Str.repeat(padLines)("\n");
        const helper = Arr.join(
          Arr.reverse(
            Arr.makeBy(
              depth,
              (i) => `const f${i} = (x) => { f${i + 1}(x); f${i + 1}(x); };`
            )
          ),
          "\n"
        );
        return `${IMPORTS}${padding}const f${depth} = (x) => x;\n${helper}\n${prop("f0(target);")}`;
      };
      const lineOfOffset = (source: string, offset: number): number =>
        Str.split("\n")(Str.slice(0, offset)(source)).length;

      const verdict = yield* exhaustive({
        axes: {
          depth: [4, 5],
          padLines: [0, 3, 7],
          workLimit: [250, 450],
          eager: [0, 1],
        },
        prop: ({ depth, eager, padLines, workLimit }) =>
          Effect.sync(() => {
            const filename = "budget.mbt.test.ts";
            const baseSource = buildBudgetProgram(depth, 0);
            const source = buildBudgetProgram(depth, padLines);

            const baseExhausted = W.detectTautologicalObligations({
              filename,
              source: baseSource,
              workLimit,
              copiesEagerly: eager === 1,
            });
            const exhausted = W.detectTautologicalObligations({
              filename,
              source,
              workLimit,
              copiesEagerly: eager === 1,
            });
            assert.strictEqual(exhausted.length, 1, source);
            const finding = exhausted[0];
            assert.isDefined(finding);
            assert.strictEqual(finding.kind, "unresolved");
            assert.isAbove(finding.offset, 0, source);
            assert.strictEqual(
              finding.offset,
              (baseExhausted[0]?.offset ?? 0) + padLines,
              source
            );
            assert.match(Str.slice(finding.offset)(source), /^f\d+\(/u);
            assert.isDefined(finding.budget);
            assert.strictEqual(finding.budget.workLimit, workLimit);
            const byDepth = workLimit === 250 ? [252, 251] : [451, 453];
            const expectedSteps = byDepth[depth - 4];
            assert.isDefined(expectedSteps);
            assert.strictEqual(finding.budget.steps, expectedSteps);

            if (padLines === 0 && depth === 4 && workLimit === 250) {
              const minimal =
                'import * as fc from "fast-check";\n' +
                Str.slice(IMPORTS.length)(source);
              const options = {
                source: minimal,
                workLimit,
                copiesEagerly: eager === 1,
              };
              const budget = { steps: 251, workLimit };
              assert.deepStrictEqual(
                W.detectTautologicalObligations({ filename, ...options }),
                [{ kind: "unresolved", offset: 156, budget }]
              );
              const parsed = parseSourceSync({ filename, source: minimal });
              let failed = false;
              const instrument = (node: JsNode) => {
                const start = node["start"];
                if (node["type"] === "CallExpression" && start === 156)
                  Object.defineProperty(node, "start", {
                    get: () => {
                      if (Str.includes("charge")(new Error().stack ?? "")) {
                        failed = true;
                        throw new Error("synthetic location failure");
                      }
                      return start;
                    },
                  });
                for (const child of jsChildEntries(node))
                  instrument(child.node);
              };
              instrument(asJsNode({ ...parsed.program }));
              assert.deepStrictEqual(
                W.analyzeObligations({
                  parsed,
                  ...options,
                }),
                [{ kind: "unresolved", offset: 0, budget }]
              );
              assert.isTrue(failed);
            }
            const expectedLine = lineOfOffset(source, finding.offset);
            assert.isAbove(expectedLine, 1);
            const diags = collectDiagnostics({
              filename,
              source,
              obligationWorkLimit: workLimit,
            });
            assert.strictEqual(diags.length, 1);
            assert.strictEqual(diags[0]?.code, UNRESOLVED);
            assert.strictEqual(diags[0]?.line, expectedLine);
            assert.strictEqual(diags[0]?.severity, "error");
            const manifest = C.makeBaselineManifest([
              { file: filename, codes: [UNRESOLVED, VACUOUS] },
            ]);
            assert.isTrue(Result.isSuccess(manifest));
            if (Result.isFailure(manifest)) throw manifest.failure;
            const baseline = manifest.success;
            const ratchet = C.ratchetBaseline({ baseline, findings: diags });
            assert.isFalse(ratchet.ok);
            assert.deepStrictEqual(ratchet.regressions, diags);
            assert.deepStrictEqual(ratchet.next, manifest);
            assert.isFalse(Arr.some(diags, C.isBaselinable));
            assert.isTrue(C.isBaselinable(UNRESOLVED));
            assert.strictEqual(
              diags[0]?.message,
              expectedMessage(expectedSteps, workLimit)
            );
            assert.include(diags[0]?.message ?? "", "work-limit budget");
            assert.include(
              diags[0]?.message ?? "",
              String(finding.budget.steps)
            );
            assert.include(diags[0]?.message ?? "", String(workLimit));

            const resolved = W.detectTautologicalObligations({
              filename,
              source,
              workLimit: 2_000_000,
              copiesEagerly: eager === 1,
            });
            assert.deepStrictEqual(
              Arr.map(resolved, (f) => ({ kind: f.kind, budget: f.budget })),
              [{ kind: "vacuous-property", budget: undefined }]
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

      assertBudgetCrashRecovery({ buildBudgetProgram, expectedMessage });
    }),
  60_000
);
