import { assert } from "@effect/vitest";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { casesOf, it } from "../split-suite.fake.ts";
import * as LeanServices from "./lean-services.fake.ts";
import { project, settled, withFixture } from "./olean-harness.fake.ts";

const TIMEOUT = 120_000;
const GIFTS = ["Main.gift", "Main.T.elim", "Dep._gift"] as const;
const SHAPES = ["direct", "defined"] as const;
const PROOFS = {
  plain: "Function.const _ True.intro",
  tactic: "by have h := ",
} as const;

interface Program {
  readonly gift: (typeof GIFTS)[number];
  readonly shape: (typeof SHAPES)[number];
  readonly type: "True" | "False";
  readonly proof: keyof typeof PROOFS;
}

const filesOf = ({
  gift,
  shape,
  type,
  proof,
}: Program): Record<string, string> => {
  const declared =
    shape === "direct"
      ? `axiom ${gift} : ${type}\n`
      : `def Gift.P : Prop := ${type}\naxiom ${gift} : Gift.P\n`;
  const body =
    proof === "plain"
      ? `${PROOFS.plain} ${gift}`
      : `${PROOFS.tactic}${gift}; exact Function.const _ True.intro h`;
  const main = `inductive Main.T where\n  | only\n`;
  const theorem = `theorem Main.ok : True := ${body}\n`;
  return gift === "Dep._gift"
    ? { Dep: declared, Main: `import Dep\n${main}${theorem}` }
    : { Main: `${main}${declared}${theorem}` };
};

const withoutTypes = (
  shown: V.StatementInspectReport
): V.StatementInspectReport => {
  const { expectedAxioms: _, ...report } = shown;
  return { ...report, reportDigest: V.computeStatementReportDigest(report) };
};

const codes = (verdict: V.StatementImmutabilityVerdict) =>
  Arr.dedupe(
    Arr.sort(
      Arr.map(
        verdict.violations,
        (v) => `${v.code} ${v.theoremName ?? v.moduleName}`
      ),
      Order.String
    )
  );
const KEPT_GIFTS = casesOf(GIFTS);
const KEPT_SHAPES = casesOf(SHAPES);

it.live(
  "reports only the expected axioms that a requested theorem depends on",
  () =>
    withFixture({
      deps: [],
      run: (root, cache) =>
        Effect.gen(function* () {
          const filteredDir = project({
            root,
            name: "filtered",
            files: {
              Main: "axiom Main.used : True\naxiom Main.unused : True\ntheorem Main.ok : True := Main.used\ntheorem Main.other : True := Main.unused\n",
            },
          });
          const askedKeys = ["ok", "other"] as const;
          const reports = new Map(
            yield* Effect.forEach(
              askedKeys,
              (asked) =>
                Effect.map(
                  settled(
                    V.inspectStatements({
                      config: {
                        projectDir: filteredDir,
                        workspaceDir: root,
                        driverCache: cache,
                        expectedAxioms: ["Main.used", "Main.unused"],
                      },
                      request: {
                        moduleName: "Main",
                        sourcePath: "projects/filtered/Main.lean",
                        theorems: [`Main.${asked}`],
                      },
                    }).pipe(Effect.provide(LeanServices.layer), Effect.result)
                  ),
                  (filtered) => [asked, filtered] as const
                ),
              { concurrency: 2 }
            )
          );
          const verdict = yield* exhaustive({
            axes: { asked: askedKeys },
            prop: ({ asked }) =>
              Effect.sync(() => {
                const used = asked === "ok" ? "Main.used" : "Main.unused";
                const filtered = reports.get(asked);
                assert.isDefined(filtered, asked);
                assert.isTrue(
                  Result.isSuccess(filtered),
                  JSON.stringify(filtered)
                );
                if (Result.isFailure(filtered)) return;
                assert.deepStrictEqual(
                  Arr.map(filtered.success.expectedAxioms ?? [], (a) => a.name),
                  [used]
                );
                assert.include(
                  V.formatStatementInspectReport(filtered.success),
                  `\naxiom ${used}\n`
                );
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        }),
    }),
  TIMEOUT
);

it.live(
  "refuses a changed expected-axiom type or definition behind it in real Lean and accepts a changed proof",
  () =>
    withFixture({
      deps: [],
      run: (root, cache) =>
        Effect.gen(function* () {
          const measure = (program: Program) =>
            Effect.gen(function* () {
              const dir = project({
                root,
                name: Str.replaceAll(
                  ".",
                  "_"
                )(Arr.join(Rec.values({ ...program }), "-")),
                files: filesOf(program),
              });
              const config = {
                projectDir: dir,
                workspaceDir: dir,
                driverCache: cache,
                expectedAxioms: [program.gift],
              };
              const [audited, shown] = yield* Effect.all(
                [
                  settled(
                    Effect.flatMap(V.VerifierBackend, (backend) =>
                      backend.verifyModule({
                        moduleName: "Main",
                        specHash: "unpinned",
                        sourcePath: "Main.lean",
                      })
                    ).pipe(
                      Effect.provide(
                        V.makeLean4VerifierLayer(config).pipe(
                          Layer.provide(LeanServices.layer)
                        )
                      ),
                      Effect.result
                    )
                  ),
                  settled(
                    V.inspectStatements({
                      config,
                      request: {
                        moduleName: "Main",
                        sourcePath: "Main.lean",
                        includeImports: true,
                      },
                    }).pipe(Effect.provide(LeanServices.layer), Effect.result)
                  ),
                ],
                { concurrency: 2 }
              );
              const receipt = yield* Effect.fromResult(audited);
              assert(Result.isSuccess(shown), JSON.stringify(shown));
              const report = shown.success;
              const label = JSON.stringify({ program, receipt });
              const own = Arr.findFirst(
                receipt.claims,
                (c) => c.name === "Main.ok"
              );
              assert.isTrue(
                own._tag === "Some" &&
                  own.value.status === "assumed" &&
                  Str.includes(`axioms: ${program.gift};`)(own.value.evidence),
                label
              );
              assert.strictEqual(
                Arr.some(receipt.claims, (c) => c.name === program.gift),
                program.gift === "Main.gift",
                label
              );
              assert.deepStrictEqual(
                Arr.map(report.expectedAxioms ?? [], (a) => [
                  a.module,
                  a.name,
                  a.elaboratedType,
                  a.rawType,
                  ...a.axioms,
                ]),
                [
                  [
                    program.gift === "Dep._gift" ? "Dep" : "Main",
                    program.gift,
                    ...(program.shape === "direct"
                      ? [program.type, `C(${program.type},[])`]
                      : ["Gift.P", "C(Gift.P,[])"]),
                    program.gift,
                  ],
                ],
                label
              );
              return { receipt, report };
            });

          const pairs = Arr.flatMap(KEPT_GIFTS, (gift) =>
            Arr.map(KEPT_SHAPES, (shape) => ({ gift, shape }))
          );
          const measured = new Map<
            string,
            {
              readonly base: Effect.Success<ReturnType<typeof measure>>;
              readonly reproved: Effect.Success<ReturnType<typeof measure>>;
              readonly strengthened: Effect.Success<ReturnType<typeof measure>>;
            }
          >(
            yield* Effect.forEach(
              pairs,
              ({ gift, shape }) =>
                Effect.gen(function* () {
                  const program = {
                    gift,
                    shape,
                    type: "True",
                    proof: "plain",
                  } as const;
                  const tri = yield* Effect.all(
                    {
                      base: measure(program),
                      reproved: measure({ ...program, proof: "tactic" }),
                      strengthened: measure({ ...program, type: "False" }),
                    },
                    {
                      concurrency:
                        process.env["FORMAL_MUTANT_PLAN"] !== undefined ? 1 : 3,
                    }
                  );
                  return [`${gift} ${shape}`, tri] as const;
                }),
              { concurrency: 2 }
            )
          );
          const verdict = yield* exhaustive({
            axes: { gift: KEPT_GIFTS, shape: KEPT_SHAPES },
            prop: ({ gift, shape }) =>
              Effect.sync(() => {
                const label = `${gift} ${shape}`;
                const tri = measured.get(label);
                assert.isDefined(tri, label);
                const { base, reproved, strengthened } = tri;
                const compare = (
                  before: typeof base,
                  after: typeof base,
                  legacy = false
                ) =>
                  V.compareStatementImmutability({
                    baseReceipt: before.receipt,
                    headReceipt: after.receipt,
                    baseStatements: legacy
                      ? withoutTypes(before.report)
                      : before.report,
                    headStatements: after.report,
                  });
                assert.notStrictEqual(
                  base.receipt.specHash,
                  reproved.receipt.specHash,
                  label
                );
                assert.deepStrictEqual(
                  codes(compare(base, reproved)),
                  [],
                  label
                );
                assert.deepStrictEqual(
                  codes(compare(base, strengthened)),
                  [
                    `${shape === "direct" ? "statement" : "closure"}-altered ${gift}`,
                  ],
                  label
                );
                assert.deepStrictEqual(
                  codes(compare(base, reproved, true)),
                  [`statement-altered ${gift}`],
                  label
                );
                assert.deepStrictEqual(
                  codes(compare(base, base, true)),
                  [],
                  label
                );
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        }),
    }),
  TIMEOUT
);
