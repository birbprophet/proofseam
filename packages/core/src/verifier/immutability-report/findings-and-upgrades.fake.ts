import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import {
  CHANGES,
  coherent,
  compare,
  immutabilityReportOps,
  sideOf,
} from "./fixtures.fake.ts";

const { targetCodes } = immutabilityReportOps;

export const runChangedTheoremReportedOnce = () =>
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
  });

export const runMergedFindingCauses = () =>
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
  });

export const runModuleFindingsAndInvalidRecords = () =>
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
          assert.deepStrictEqual(
            [...result.preservedTheorems],
            upgraded ? [] : kept,
            detail
          );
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
  });
