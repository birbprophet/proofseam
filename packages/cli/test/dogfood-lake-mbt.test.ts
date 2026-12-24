import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import type * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  applyLakeEdit,
  UPSTREAM_PIN,
  judgeLakeCase,
  LAKE_CASES,
  LAKE_FIXTURE,
  LAKE_VARIANT_NAMES,
  LAKE_VARIANTS,
  type LakeCase,
  type LakeEdit,
  type LakeOutcome,
} from "../scripts/dogfood-lake.ts";

const TIMEOUT = 60_000;
const ROOT = path.resolve(import.meta.dirname, "../../..");
const DIGEST = C.sha256Digest("other");
const THEOREMS = [
  "Fixture.twice_bound",
  "Fixture.scale_twice",
  "Fixture.scale_mono",
  "Fixture.scale_exact",
  "Upstream.twice_mono",
  "Upstream.twice_eq",
];

const receipts = (names: ReadonlyArray<string>, axioms: string) => {
  const receipt: C.VerificationReceipt = {
    moduleName: "fixture",
    specHash: DIGEST,
    backend: "lean4",
    toolchain: "lean",
    tcbLoc: 1,
    deBruijnBudgetLoc: 2_200,
    theoremCount: names.length,
    claims: Arr.map(names, (name) => ({
      name,
      status: "proven" as const,
      evidence: `lean4 kernel proof; axioms: ${axioms}; mem=none`,
    })),
    mode: "strict",
  };
  return JSON.stringify([receipt]);
};
const verdictOf = (
  violations: V.StatementImmutabilityVerdict["violations"],
  added: ReadonlyArray<string>
) => {
  const verdict: V.StatementImmutabilityVerdict = {
    schemaVersion: "statement-immutability/1",
    accepted: violations.length === 0,
    modulesCompared: ["fixture.model"],
    preservedTheorems: [],
    addedTheorems: added,
    strengthenedTheorems: [],
    violations,
    baseReceiptDigests: [],
    headReceiptDigests: [],
    verdictDigest: DIGEST,
  };
  return JSON.stringify(verdict);
};
const driftOf = (
  violations: V.StatementImmutabilityVerdict["violations"],
  added: ReadonlyArray<string>,
  refusal: Readonly<Record<string, unknown>> = {
    ok: false,
    error: {
      code: "refused",
      message: Arr.join(
        Arr.map(violations, (v) => `[${v.code}] ${v.message}`),
        "; "
      ),
    },
  }
) =>
  `${Str.slice(0, -1)(verdictOf(violations, added))},${Str.slice(1)(JSON.stringify(refusal))}`;
const finding = (
  code: V.StatementImmutabilityViolationCode,
  theoremName: string
) => ({ code, moduleName: "fixture.model", theoremName, message: code });
const ALTERED = finding("statement-altered", "Fixture.scale_exact");
const DELETED = finding("theorem-deleted", "Fixture.scale_mono");
const RENAMED = ["fixture.model::Fixture.scale_monotone"];
const ZERO = ["fixture.model::Fixture.scale_zero"];
const refusal = (message: string) =>
  JSON.stringify({
    tool: "proofseam",
    command: "verify",
    ok: false,
    moduleName: "fixture",
    error: { code: "refused", message },
  });
const unpinned = (digest: string) =>
  refusal(`Unpinned external root upstream: loaded ${digest}`);
const swapped = (actual: string, pin: string) =>
  refusal(`External root upstream digest ${actual} != pinned ${pin}`);

const GOOD: Readonly<Record<LakeCase, LakeOutcome>> = {
  pinned: { exitCode: 0, output: receipts(THEOREMS, "propext") },
  unpinned: { exitCode: 2, output: unpinned(UPSTREAM_PIN) },
  swapped: { exitCode: 2, output: swapped(DIGEST, UPSTREAM_PIN) },
  drifted: { exitCode: 2, output: driftOf([ALTERED, DELETED], RENAMED) },
  extended: { exitCode: 0, output: verdictOf([], ZERO) },
};
const BAD: Readonly<Record<LakeCase, ReadonlyArray<string>>> = {
  pinned: [
    receipts(Arr.drop(THEOREMS, 1), "propext"),
    receipts([...THEOREMS, "Extra.t"], "propext"),
    receipts(THEOREMS, "custom"),
    "[]",
  ],
  unpinned: [
    unpinned(DIGEST),
    swapped(DIGEST, UPSTREAM_PIN),
    `verify: Unpinned external root upstream: loaded ${UPSTREAM_PIN}`,
  ],
  swapped: [
    swapped(UPSTREAM_PIN, UPSTREAM_PIN),
    swapped(DIGEST, DIGEST),
    unpinned(UPSTREAM_PIN),
    unpinned(DIGEST),
  ],
  drifted: [
    driftOf([ALTERED], RENAMED),
    driftOf([DELETED], RENAMED),
    driftOf([ALTERED, DELETED], []),
    driftOf([ALTERED, finding("theorem-deleted", "Other.t")], RENAMED),
    driftOf([], RENAMED),
    verdictOf([ALTERED, DELETED], RENAMED),
    driftOf([ALTERED, DELETED], RENAMED, {
      ok: true,
      error: {
        code: "refused",
        message: "[statement-altered] a; [theorem-deleted] b",
      },
    }),
    driftOf([ALTERED, DELETED], RENAMED, { ok: false }),
    driftOf([ALTERED, DELETED], RENAMED, {
      ok: false,
      error: { code: "refused", message: "[statement-altered] a" },
    }),
  ],
  extended: [
    verdictOf([], []),
    verdictOf([ALTERED], ZERO),
    verdictOf([], RENAMED),
  ],
};

it.effect(
  "accepts each Lake fixture case only for its own exit code and reason",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0x232_0005,
        runs: 800,
        gen: (t) => ({
          name: t.pick(LAKE_CASES) ?? "pinned",
          fault: t.pick(["none", "exit", "reason", "text"] as const) ?? "none",
          exit: t.int(0, 3),
          pick: t.int(0, 8),
        }),
        prop: ({ name, fault, exit, pick }) =>
          Effect.sync(() => {
            const good = GOOD[name];
            const bad = BAD[name][pick % BAD[name].length] ?? "";
            const outcome = {
              none: good,
              exit: { ...good, exitCode: exit },
              reason: { ...good, output: bad },
              text: { ...good, output: `verify: failure ${String(pick)}` },
            }[fault];
            const expected =
              fault === "none" || (fault === "exit" && exit === good.exitCode);
            seen.add(`${name} ${String(expected)}`);
            const result = judgeLakeCase({ ...outcome, name });
            assert.strictEqual(
              Result.isSuccess(result),
              expected,
              `${name} ${JSON.stringify(outcome)}`
            );
            if (Result.isFailure(result))
              assert.isTrue(
                Str.startsWith(`Lake fixture ${name}: `)(result.failure)
              );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.strictEqual(seen.size, 2 * LAKE_CASES.length);
    }),
  TIMEOUT
);

it.effect(
  "rewrites each fixture anchor exactly once and refuses a drifted fixture",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          variant: LAKE_VARIANT_NAMES,
          copies: [0, 1, 2] as const,
        },
        prop: ({ variant, copies }) =>
          Effect.sync(() => {
            const sources = new Map<string, string>();
            const edits: ReadonlyArray<LakeEdit> = LAKE_VARIANTS[variant];
            for (const edit of edits) {
              const original =
                sources.get(edit.file) ??
                fs.readFileSync(
                  path.join(ROOT, LAKE_FIXTURE, edit.file),
                  "utf8"
                );
              const edited = applyLakeEdit({ ...edit, source: original });
              assert.isTrue(Result.isSuccess(edited), variant);
              if (Result.isFailure(edited)) return;
              assert.notStrictEqual(edited.success, original);
              assert.include(edited.success, edit.replace);
              sources.set(edit.file, edited.success);
              const synthetic = applyLakeEdit({
                ...edit,
                source: Str.repeat(copies)(`<${edit.find}>`),
              });
              assert.deepStrictEqual(
                Result.getOrElse(synthetic, () => "refused"),
                copies === 1 ? `<${edit.replace}>` : "refused"
              );
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
