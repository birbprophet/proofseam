import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import type * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Record from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import {
  applyLakeEdit,
  UPSTREAM_PIN,
  judgeLakeCase,
  LAKE_CASES,
  LAKE_FIXTURE,
  LAKE_VARIANT_NAMES,
  LAKE_VARIANTS,
  mintThenLake,
  PATTERNS,
  PATTERNS_FILE,
  requirePatterns,
  type LakeCase,
  type LakeEdit,
  type LakeOutcome,
} from "./dogfood-lake.ts";

const TIMEOUT = 60_000;
const ROOT = path.resolve(import.meta.dirname, "../../..");
const DIGEST = C.sha256Digest("other");
const THEOREMS = [
  "Fixture.rank_twice",
  "Fixture.rank_queued_pos",
  "Fixture.rank_queued",
  "Fixture.rank_idle",
  "Fixture.phases_differ",
  "Fixture.ready_bound",
  "Fixture.idle_ready",
  "Fixture.chosen_le",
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
  refusal: {
    readonly ok: boolean;
    readonly error?: { readonly code: string; readonly message: string };
  } = {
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
  theoremName: string,
  moduleName = "fixture.model"
) => ({ code, moduleName, theoremName, message: code });
const PATTERNS_MODULE = "fixture.patterns";
const ALTERED = finding("statement-altered", "Fixture.scale_exact");
const DELETED = finding("theorem-deleted", "Fixture.scale_mono");
const WEAKENED = finding(
  "statement-altered",
  "Fixture.chosen_le",
  PATTERNS_MODULE
);
const DROPPED = finding(
  "theorem-deleted",
  "Fixture.idle_ready",
  PATTERNS_MODULE
);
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
const UNCODED = {
  ok: false,
  error: { code: "refused", message: "refused" },
};
const unbounded = (module: string, value: string) =>
  refusal(
    `lean build failed in ${module}: forbidden option maxHeartbeats ${value}`
  );
const swapped = (actual: string, pin: string) =>
  refusal(`External root upstream digest ${actual} != pinned ${pin}`);

const GOOD: Readonly<Record<LakeCase, LakeOutcome>> = {
  pinned: { exitCode: 0, output: receipts(THEOREMS, "propext") },
  unpinned: { exitCode: 2, output: unpinned(UPSTREAM_PIN) },
  swapped: { exitCode: 2, output: swapped(DIGEST, UPSTREAM_PIN) },
  drifted: { exitCode: 2, output: driftOf([ALTERED, DELETED], RENAMED) },
  extended: { exitCode: 0, output: verdictOf([], ZERO) },
  weakened: { exitCode: 2, output: driftOf([WEAKENED], []) },
  dropped: { exitCode: 2, output: driftOf([DROPPED], []) },
  unbounded: { exitCode: 2, output: unbounded("fixture.patterns", "0") },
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
    driftOf([{ ...ALTERED, moduleName: PATTERNS_MODULE }, DELETED], RENAMED),
    driftOf([ALTERED, { ...DELETED, moduleName: PATTERNS_MODULE }], RENAMED),
    driftOf([ALTERED, DELETED, WEAKENED], RENAMED),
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
  weakened: [
    driftOf([DROPPED], []),
    driftOf([ALTERED], []),
    driftOf(
      [finding("theorem-deleted", "Fixture.chosen_le", PATTERNS_MODULE)],
      []
    ),
    driftOf([finding("statement-altered", "Fixture.chosen_le")], []),
    driftOf([WEAKENED, { ...WEAKENED, moduleName: "fixture.model" }], []),
    driftOf([WEAKENED, DROPPED], []),
    driftOf([WEAKENED], ZERO),
    verdictOf([WEAKENED], []),
    driftOf([WEAKENED], [], UNCODED),
    driftOf([], []),
  ],
  dropped: [
    driftOf([WEAKENED], []),
    driftOf([DELETED], []),
    driftOf(
      [finding("statement-altered", "Fixture.idle_ready", PATTERNS_MODULE)],
      []
    ),
    driftOf([finding("theorem-deleted", "Fixture.idle_ready")], []),
    driftOf([DROPPED, { ...DROPPED, moduleName: "fixture.model" }], []),
    driftOf([DROPPED, WEAKENED], []),
    driftOf([DROPPED], ZERO),
    verdictOf([DROPPED], []),
    driftOf([DROPPED], [], UNCODED),
    driftOf([], []),
  ],
  unbounded: [
    unbounded("fixture.patterns", "1000001"),
    unbounded("fixture.model", "0"),
    unpinned(UPSTREAM_PIN),
    driftOf([WEAKENED], []),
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
  "refuses every misattributed, extra, or missing finding and tolerates repeats",
  () =>
    Effect.gen(function* () {
      const cases = Arr.flatMap(LAKE_CASES, (name) =>
        Arr.map(BAD[name], (output) => ({ name, output }))
      );
      const verdict = yield* exhaustive({
        axes: { index: Arr.range(0, cases.length - 1) },
        prop: ({ index }) =>
          Effect.sync(() => {
            const { name, output } = Arr.getUnsafe(cases, index);
            const { exitCode } = GOOD[name];
            assert.isTrue(
              Result.isFailure(judgeLakeCase({ name, exitCode, output })),
              `${name} ${output}`
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isTrue(
        Result.isSuccess(
          judgeLakeCase({
            name: "weakened",
            exitCode: 2,
            output: driftOf([WEAKENED, WEAKENED], []),
          })
        )
      );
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
              assert(Result.isSuccess(edited), variant);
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

const PATTERN_CUTS = {
  options: ["set_option autoImplicit false", "set_option autoImplicit true"],
  heartbeats: ["maxHeartbeats 400000", "maxHeartbeats 0"],
  recursion: ["maxRecDepth 2000", "maxRecDepth 0"],
  simp: ["@[simp] theorem", "theorem"],
  simpUse: ["  simp\n", "  exact Nat.succ_pos ticket\n"],
  equality: ["deriving DecidableEq", "deriving BEq"],
  decidable: ["Decidable (Ready phase)", "Inhabited (Ready phase)"],
  choice: ["Classical.choice ", "id "],
  hygiene: ["rename_i ready", "skip"],
} as const satisfies Record<
  Exclude<keyof typeof PATTERNS, "constructors">,
  readonly [string, string]
>;
const PATTERN_KEYS = [
  "options",
  "heartbeats",
  "recursion",
  "simp",
  "simpUse",
  "equality",
  "constructors",
  "decidable",
  "choice",
  "hygiene",
] as const satisfies ReadonlyArray<keyof typeof PATTERNS>;
const cutPattern = (source: string, key: (typeof PATTERN_KEYS)[number]) => {
  if (key === "constructors")
    return Arr.reduce(["leased", "paused", "flushed"], source, (text, name) =>
      Str.replace(`  | ${name}\n`, "")(text)
    );
  const [find, replace] = PATTERN_CUTS[key];
  return Str.replaceAll(find, replace)(source);
};

it.effect(
  "keeps every real-world Lean pattern in the fixture and names a missing one",
  () =>
    Effect.gen(function* () {
      const source = fs.readFileSync(
        path.join(ROOT, LAKE_FIXTURE, PATTERNS_FILE),
        "utf8"
      );
      assert.isTrue(Result.isSuccess(requirePatterns(source)));
      assert.sameMembers(Record.keys(PATTERNS), [...PATTERN_KEYS]);
      const verdict = yield* exhaustive({
        axes: { key: PATTERN_KEYS },
        prop: ({ key }) =>
          Effect.sync(() => {
            const cut = cutPattern(source, key);
            assert.notStrictEqual(cut, source, key);
            const result = requirePatterns(cut);
            assert.isTrue(Result.isFailure(result), key);
            if (Result.isFailure(result))
              assert.include(Str.split(/: missing |, /u)(result.failure), key);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "starts the Lake stage only after minting succeeds and keeps both failures",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          mint: ["ok", "fail"] as const,
          lake: ["ok", "fail"] as const,
          yields: [0, 1, 5] as const,
        },
        prop: ({ mint, lake, yields }) =>
          Effect.gen(function* () {
            const events: Array<string> = [];
            const stage = (name: string, outcome: "ok" | "fail") =>
              Effect.gen(function* () {
                events.push(`${name} start`);
                for (let i = 0; i < yields; i += 1) yield* Effect.yieldNow;
                events.push(`${name} end`);
                if (outcome === "fail") return yield* Effect.fail(name);
                return [name];
              });
            const result = yield* Effect.result(
              mintThenLake({
                mint: stage("mint", mint),
                lake: Effect.asVoid(stage("lake", lake)),
              })
            );
            assert.deepStrictEqual(events, [
              "mint start",
              "mint end",
              ...(mint === "ok" ? ["lake start", "lake end"] : []),
            ]);
            if (mint === "ok" && lake === "ok") {
              assert.deepStrictEqual(result, Result.succeed(["mint"]));
              return;
            }
            assert.deepStrictEqual(
              result,
              Result.fail(mint === "fail" ? "mint" : "lake")
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      const program = fs.readFileSync(
        path.join(ROOT, "packages/ops/src/dogfood-self.ts"),
        "utf8"
      );
      assert.match(
        program,
        /const mints = yield\* Lake\.mintThenLake\(\{\s+mint: mintStage\(receipts\),\s+lake: lakeStage,\s+\}\);/u
      );
      assert.lengthOf(Str.split("lakeStage")(program), 3);
      assert.lengthOf(Str.split("mintStage")(program), 3);
    }),
  TIMEOUT
);
