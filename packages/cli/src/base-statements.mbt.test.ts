import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Schema from "effect/Schema";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import { casesOf, it } from "../../core/src/split-suite.fake.ts";
import * as LeanServices from "../../core/src/verifier/lean-services.fake.ts";
import { runCli } from "./index.ts";

const TIMEOUT = 120_000;
const STEP = `def Lib.step (n : Nat) : Nat := n + 1\n`;
const GROWS = "theorem Lib.grows (n : Nat) (h : 0 < n) : 0 < Lib.step n :=";
const PLUS = "theorem Lib.plus (n : Nat) : Lib.step n = n + 1 := rfl\n";
const LIB = `${STEP}${GROWS} Nat.lt_succ_of_lt h\n${PLUS}`;
const MAIN = "import Lib.Core\ntheorem Main.two : Lib.step 1 = 2 := rfl\n";
const VARIANTS = {
  same: [LIB, MAIN],
  proofs: [
    `${STEP}${GROWS} by\n  unfold Lib.step\n  exact Nat.lt_succ_of_lt h\n${PLUS}`,
    "import Lib.Core\ntheorem Main.two : Lib.step 1 = 2 := by decide\n",
  ],
  weakened: [
    `${STEP}theorem Lib.grows (n : Nat) (h : 1 < n) : 0 < Lib.step n := Nat.lt_succ_of_lt (Nat.lt_of_succ_lt h)\n${PLUS}`,
    MAIN,
  ],
} as const;
const VARIANT_KEYS = [
  "same",
  "proofs",
  "weakened",
] as const satisfies ReadonlyArray<keyof typeof VARIANTS>;

const GUARD = ["--forbid-decl", "Lib.grows,Main.two"] as const;
const RUNS = [
  ["proofs", GUARD, []],
  ["proofs", [...GUARD, "--max-tcb-loc", "2201"], ["budget-raised"]],
  [
    "weakened",
    ["--forbid-decl", "Main.two"],
    [
      "forbid-dropped",
      "premise-altered Lib.grows",
      "statement-altered Lib.grows",
    ],
  ],
] as const;
const PARTS = ["weakened", "full"] as const;
const KEPT_PARTS = casesOf(PARTS);
const Report = Schema.fromJsonString(V.StatementInspectReport);
const Verdict = Schema.fromJsonString(V.StatementImmutabilityVerdict);

it.live(
  "diffs a module and its project imports against base statements and refuses every weakening",
  () =>
    Effect.scoped(
      Effect.gen(function* () {
        const root = yield* Effect.acquireRelease(
          Effect.sync(() =>
            fs.realpathSync(
              fs.mkdtempSync(path.join(os.tmpdir(), "base-statements-"))
            )
          ),
          (d) =>
            Effect.sync(() => fs.rmSync(d, { recursive: true, force: true }))
        );
        const runFull = Arr.contains(KEPT_PARTS, "full");
        const includeWeakened =
          !runFull || process.env["FORMAL_MUTANT_PLAN"] === undefined;
        const pickVariants = () => {
          if (!runFull) return ["same", "weakened"] as const;
          if (includeWeakened) return VARIANT_KEYS;
          return ["same", "proofs"] as const;
        };
        for (const name of pickVariants()) {
          const [lib, main] = VARIANTS[name];
          fs.mkdirSync(path.join(root, name, "Lib"), { recursive: true });
          fs.writeFileSync(path.join(root, name, "Lib", "Core.lean"), lib);
          fs.writeFileSync(path.join(root, name, "Main.lean"), main);
        }
        const verify = (project: string, flags: ReadonlyArray<string>) =>
          runCli([
            "verify",
            "Main",
            "--cwd",
            root,
            "--project",
            project,
            "--json",
            ...flags,
          ]);
        const [checked, shown] = yield* Effect.all(
          [verify("same", GUARD), verify("same", [...GUARD, "--show"])],
          { concurrency: 2 }
        );
        assert.deepStrictEqual([checked.exitCode, shown.exitCode], [0, 0]);
        const report = yield* Schema.decodeEffect(Report)(shown.output);
        assert.deepStrictEqual(
          Arr.map(report.theorems, (t) => t.name),
          ["Main.two"]
        );
        assert.deepStrictEqual(
          Arr.map(report.importedTheorems ?? [], (t) => [t.module, t.name]),
          [
            ["Lib.Core", "Lib.grows"],
            ["Lib.Core", "Lib.plus"],
          ]
        );
        const [receiptFile, statementsFile] = [
          path.join(root, "receipt.json"),
          path.join(root, "statements.json"),
        ];
        fs.writeFileSync(receiptFile, checked.output);
        fs.writeFileSync(statementsFile, shown.output);
        const pickRuns = () => {
          if (!runFull) return [RUNS[2]] as const;
          if (includeWeakened) return RUNS;
          return [RUNS[0], RUNS[1]] as const;
        };
        const selectedRuns = pickRuns();
        const phaseTwoConcurrency =
          process.env["FORMAL_MUTANT_PLAN"] !== undefined ? 2 : 3;
        const phaseTwo = yield* Effect.all(
          [
            ...Arr.map(selectedRuns, ([name, flags]) =>
              verify(name, [
                "--base-receipt",
                receiptFile,
                "--base-statements",
                statementsFile,
                ...flags,
              ])
            ),
            ...(runFull
              ? [
                  verify("same", [
                    "--forbid-decl",
                    "Main.two",
                    "--forbid-decl",
                    "Lib.step",
                  ]),
                ]
              : []),
          ],
          { concurrency: phaseTwoConcurrency }
        );
        const diffs = Arr.take(phaseTwo, selectedRuns.length);
        const reached = runFull ? phaseTwo[selectedRuns.length] : undefined;
        const checkDiff = (index: number) =>
          Effect.gen(function* () {
            const [name, , expected] = selectedRuns[index] ?? selectedRuns[0];
            const result = diffs[index] ?? checked;
            const judged = yield* Schema.decodeEffect(Verdict)(result.output);
            const label = `${name} ${result.output}`;
            assert.deepStrictEqual(
              Arr.dedupe(
                Arr.map(judged.violations, (v) =>
                  v.theoremName === undefined
                    ? v.code
                    : `${v.code} ${v.theoremName}`
                )
              ).sort(),
              [...expected].sort(),
              label
            );
            assert.strictEqual(
              result.exitCode,
              expected.length === 0 ? 0 : 2,
              label
            );
            if (expected.length === 0)
              assert.deepStrictEqual(
                judged.preservedTheorems,
                ["Main::Lib.grows", "Main::Lib.plus", "Main::Main.two"],
                label
              );
          });
        if (selectedRuns.length === 1) {
          yield* checkDiff(0);
        } else {
          const verdict = yield* exhaustive({
            axes: { index: Arr.range(0, selectedRuns.length - 1) },
            prop: ({ index }) => checkDiff(index),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

          assert.isDefined(reached);
          assert.strictEqual(reached.exitCode, 2);
          assert.include(reached.output, "Main.two -> Lib.step");
        }
      })
    ).pipe(Effect.provide(LeanServices.layer)),
  TIMEOUT
);
