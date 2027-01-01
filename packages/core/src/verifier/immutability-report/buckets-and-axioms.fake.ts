import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import { type Change, coherent, GIFT, rowOf, sideOf } from "./fixtures.fake.ts";

const FAULTS = [
  "none",
  "report-twice",
  "receipt-twice",
  "claim-twice",
  "other-spec",
  "one-sided",
] as const;
const ADDITIONS = ["none", "sound", "axiom", "unproven", "module"] as const;
const claimOf = (kind: "sound" | "axiom" | "unproven"): C.SurfaceClaim => ({
  name: "extra",
  status: kind === "unproven" ? "assumed" : "proven",
  evidence: `${kind === "axiom" ? "lean4 kernel proof; axioms: Main.extra" : "lean4 kernel: axiom-free proof"}; mem=systemd; sandbox=bwrap`,
});

export const runAtMostOneBucketAndAmbiguousInput = () =>
  Effect.gen(function* () {
    const sides = ["base", "head"] as const;
    const flags = [false, true] as const;
    const isStated = (fault: (typeof FAULTS)[number]) =>
      fault === "report-twice" ||
      fault === "other-spec" ||
      fault === "one-sided";
    const caseKey = (c: {
      readonly fault: (typeof FAULTS)[number];
      readonly side: (typeof sides)[number];
      readonly contradictory: boolean;
      readonly upgraded: boolean;
      readonly addition: (typeof ADDITIONS)[number];
    }) =>
      `${c.fault}:${c.side}:${String(c.contradictory)}:${String(c.upgraded)}:${c.addition}`;
    const cases = Arr.flatMap(FAULTS, (fault) => {
      const additions = isStated(fault) ? (["none"] as const) : ADDITIONS;
      return Arr.flatMap(sides, (side) =>
        Arr.flatMap(flags, (contradictory) =>
          Arr.flatMap(flags, (upgraded) =>
            Arr.map(additions, (addition) => ({
              fault,
              side,
              contradictory,
              upgraded,
              addition,
            }))
          )
        )
      );
    });
    const expectedAll = Arr.flatMap(
      [
        "none",
        "receipt-twice",
        "claim-twice",
        "report-twice",
        "other-spec",
        "one-sided",
      ],
      (fault) =>
        Arr.flatMap(["base", "head"], (side) =>
          Arr.flatMap([false, true], (contradictory) =>
            Arr.flatMap([false, true], (upgraded) =>
              Arr.map(
                Arr.contains(["none", "receipt-twice", "claim-twice"], fault)
                  ? ["none", "sound", "axiom", "unproven", "module"]
                  : ["none"],
                (addition) =>
                  `${fault}:${side}:${String(contradictory)}:${String(upgraded)}:${addition}`
              )
            )
          )
        )
    );
    const expectedNone = Arr.filter(expectedAll, Str.endsWith(":none"));
    assert.strictEqual(expectedNone.length, 48);
    assert.strictEqual(expectedAll.length, 144);
    assert.isNotEmpty(expectedNone);
    const completed = new Set<string>();
    const verdict = yield* exhaustive({
      axes: {
        sample: cases,
      },
      prop: ({ sample }) =>
        Effect.sync(() => {
          const { fault, side, contradictory, upgraded, addition } = sample;
          const stated = isStated(fault);
          const made = (moduleName: string, change: Change) =>
            sideOf({ moduleName, change, mode: "hashes", head: true });
          const [main, next] = [
            made("Main", "none"),
            made("Main.Next", "none"),
          ];
          const other = contradictory ? made("Main", "altered") : main;
          const inputs = (at: "base" | "head") => {
            const hit = at === side;
            const claims = [
              ...Arr.map(main.receipt.claims, (c) => ({
                ...c,
                status:
                  upgraded && at === "base" && c.name === "target"
                    ? ("assumed" as const)
                    : c.status,
              })),
              ...(hit && fault === "claim-twice"
                ? Arr.filter(other.receipt.claims, (c) => c.name === "target")
                : []),
              ...(at === "head" &&
              (addition === "sound" ||
                addition === "axiom" ||
                addition === "unproven")
                ? [claimOf(addition)]
                : []),
            ];
            const receipt = {
              ...main.receipt,
              claims,
              theoremCount: claims.length,
            };
            const reports = [
              hit && fault === "other-spec"
                ? made("Main", "altered").report
                : main.report,
              ...(hit && fault === "report-twice" ? [other.report] : []),
              next.report,
            ];
            return {
              receipts: [
                receipt,
                ...(hit && fault === "receipt-twice" ? [other.receipt] : []),
                next.receipt,
                ...(at === "head" && addition === "module"
                  ? [made("Main.New", "none").receipt]
                  : []),
              ],
              reports:
                stated && !(hit && fault === "one-sided") ? reports : undefined,
            };
          };
          const [was, now] = [inputs("base"), inputs("head")];
          const result = V.compareStatementImmutability({
            baseReceipt: was.receipts,
            headReceipt: now.receipts,
            ...(was.reports === undefined
              ? {}
              : { baseStatements: was.reports }),
            ...(now.reports === undefined
              ? {}
              : { headStatements: now.reports }),
          });
          coherent(result);
          const readable = fault === "none";
          const rest =
            fault === "one-sided"
              ? []
              : ["Main.Next::other", "Main.Next::target"];
          const detail = JSON.stringify({ fault, side, addition, result });
          assert.deepStrictEqual(
            [...result.preservedTheorems],
            [
              ...rest,
              ...(readable ? ["Main::other"] : []),
              ...(readable && !upgraded ? ["Main::target"] : []),
            ],
            detail
          );
          assert.deepStrictEqual(
            [...result.strengthenedTheorems],
            readable && upgraded ? ["Main::target"] : [],
            detail
          );
          const news = {
            none: [],
            sound: readable ? ["Main::extra"] : [],
            axiom: [],
            unproven: [],
            module: ["Main.New::other", "Main.New::target"],
          }[addition];
          assert.deepStrictEqual([...result.addedTheorems], news, detail);
          assert.strictEqual(
            result.accepted,
            readable && addition !== "axiom" && addition !== "unproven",
            detail
          );
          completed.add(caseKey(sample));
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    assert.strictEqual(verdict.runs, expectedAll.length);
    assert.sameMembers([...completed], expectedAll);
    assert.deepStrictEqual(
      Arr.filter(expectedNone, (key) => !completed.has(key)),
      []
    );
  });

export const runAddedTheoremRefusedAxiom = () =>
  Effect.gen(function* () {
    const verdict = yield* exhaustive({
      axes: {
        retyped: [false, true] as const,
        axiom: [GIFT, "propext"] as const,
      },
      prop: ({ retyped, axiom }) =>
        Effect.sync(() => {
          const at = (head: boolean) =>
            sideOf({
              moduleName: "Main",
              change: "retyped",
              mode: "hashes",
              head: head && retyped,
            }).receipt;
          const after = at(true);
          const result = V.compareStatementImmutability({
            baseReceipt: at(false),
            headReceipt: {
              ...after,
              theoremCount: 3,
              claims: [
                ...after.claims,
                {
                  name: "extra",
                  status: "proven",
                  evidence: `lean4 kernel proof; axioms: ${axiom}; mem=systemd; sandbox=bwrap`,
                },
              ],
            },
            allowedStandardAxioms: [...C.STANDARD_KERNEL_AXIOMS, GIFT],
          });
          coherent(result);
          assert.strictEqual(result.accepted, !retyped);
          assert.deepStrictEqual(
            [...result.addedTheorems],
            retyped && axiom === GIFT ? [] : ["Main::extra"],
            JSON.stringify(result)
          );
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });

export const runCrossModuleRefusedAxiomOrder = () =>
  Effect.gen(function* () {
    const verdict = yield* exhaustive({
      axes: {
        refused: [false, true] as const,
        axiom: [GIFT, "propext"] as const,
        bucket: ["added", "preserved", "strengthened"] as const,
        stated: [false, true] as const,
        newFirst: [false, true] as const,
        baseFirst: [false, true] as const,
      },
      prop: ({ refused, axiom, bucket, stated, newFirst, baseFirst }) =>
        Effect.sync(() => {
          const main = (head: boolean) =>
            sideOf({
              moduleName: "Main",
              change: "retyped",
              mode: "reports",
              head: head && refused,
            });
          const thm = rowOf({
            name: "leaf",
            rawType: "C(True,[])",
            axioms: [axiom],
            definitions: [],
          });
          const steady = main(false);
          const leafOf = (status: "assumed" | "proven") => {
            const receipt: C.VerificationReceipt = {
              ...steady.receipt,
              moduleName: "Main.New",
              theoremCount: 1,
              claims: [
                {
                  name: "leaf",
                  status,
                  evidence: `lean4 kernel proof; axioms: ${axiom}; stmt=${thm.statementHash}; mem=systemd; sandbox=bwrap`,
                },
              ],
            };
            const {
              expectedAxioms: _axioms,
              reportDigest: _digest,
              ...rest
            } = steady.report;
            const body = {
              ...rest,
              moduleName: "Main.New",
              theorems: [thm],
              closure: [],
            };
            return {
              receipt,
              report: {
                ...body,
                reportDigest: V.computeStatementReportDigest(body),
              },
            };
          };
          const order = <T>(items: ReadonlyArray<T>, flip: boolean) =>
            flip ? Arr.reverse(items) : items;
          const was = order(
            bucket === "added"
              ? [main(false)]
              : [
                  main(false),
                  leafOf(bucket === "strengthened" ? "assumed" : "proven"),
                ],
            baseFirst
          );
          const now = order([main(true), leafOf("proven")], newFirst);
          const result = V.compareStatementImmutability({
            baseReceipt: Arr.map(was, (s) => s.receipt),
            headReceipt: Arr.map(now, (s) => s.receipt),
            ...(stated
              ? {
                  baseStatements: Arr.map(was, (s) => s.report),
                  headStatements: Arr.map(now, (s) => s.report),
                }
              : {}),
            allowedStandardAxioms: [...C.STANDARD_KERNEL_AXIOMS, GIFT],
          });
          coherent(result);
          const detail = JSON.stringify({ bucket, result });
          assert.strictEqual(result.accepted, !refused, detail);
          const leaf = refused && axiom === GIFT ? [] : ["Main.New::leaf"];
          const inBucket = (name: typeof bucket) =>
            bucket === name ? leaf : [];
          assert.deepStrictEqual(
            [...result.addedTheorems],
            inBucket("added"),
            detail
          );
          assert.deepStrictEqual(
            [...result.strengthenedTheorems],
            inBucket("strengthened"),
            detail
          );
          assert.deepStrictEqual(
            [...result.preservedTheorems],
            [
              ...inBucket("preserved"),
              "Main::other",
              ...(refused ? [] : ["Main::target"]),
            ],
            detail
          );
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });
