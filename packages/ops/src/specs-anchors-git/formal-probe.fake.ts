import { spawnSync } from "node:child_process";

import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
import * as R from "effect/Record";
import * as Str from "effect/String";

import { probeProblem } from "../../../core/src/specs-anchors-runner.fake.ts";
import { git, withRoot, write } from "../specs-anchors-harness.fake.ts";
import { specsAnchorsGitOps } from "./fixtures.fake.ts";

const { nested } = specsAnchorsGitOps;

export const registerFormalProbeTests = (): void => {
  it.effect(
    "rejects a nested Formal mutant whose named test skips before a sibling failure",
    () =>
      Effect.gen(function* () {
        const output = yield* withRoot((root) => {
          nested(root, ["packages/ops"]);
          const file = "packages/ops/src/value.ts";
          const suite = "packages/ops/src/probe.mbt.test.ts";
          const value = "packages/ops/src/probe-value.ts";
          const timeoutSuite = "packages/ops/src/value.mbt.test.ts";
          write({ root, file: value, text: "export const n = 1;" });
          write({
            root,
            file: timeoutSuite,
            text: `import {expect,it} from "vitest";
import {n} from "./probe-value.ts";
it("positive", { timeout: 250 }, async () => {
  if (n === 2) await new Promise(() => {});
  expect(n).toBeGreaterThan(0);
});
it("exact", () => expect(n).toBe(1));`,
          });
          write({ root, file, text: "export const alive = true;" });
          write({
            root,
            file: suite,
            text: `import {it,expect} from "@effect/vitest";
 import {alive} from "./value.ts";
 it("other", () => expect(alive).toBe(true))
 it("named", ctx => {
   if (!alive) ctx.skip()
   expect(alive).toBe(true)
 })`,
          });
          write({
            root,
            file: "specs.json",
            text: JSON.stringify({
              mbt: {
                [timeoutSuite]: {
                  covers: [value],
                  breaks: [
                    {
                      file: value,
                      find: "= 1",
                      replace: "= 2",
                      killedBy: "positive",
                    },
                    {
                      file: value,
                      find: "= 1",
                      replace: "= 3",
                      killedBy: "positive",
                    },
                  ],
                },
                [suite]: {
                  covers: [file],
                  breaks: [
                    {
                      file,
                      find: "= true",
                      replace: "= false",
                      killedBy: "named",
                    },
                  ],
                },
              },
            }),
          });
          git({ root, args: ["init", "-q"] });
          git({
            root,
            args: [
              "add",
              "*.ts",
              "*.json",
              ":!node_modules",
              ":!*/node_modules",
            ],
          });
          git({
            root,
            args: [
              "-c",
              "user.name=probe",
              "-c",
              "user.email=probe@example.invalid",
              "commit",
              "-qm",
              "probe",
            ],
          });
          const result = spawnSync(
            "vp",
            ["exec", "formal", "--changed", file, "--changed", value],
            {
              cwd: root,
              encoding: "utf8",
              timeout: 60000,
              env: { ...process.env, FORMAL_MUTANT_PLAN: undefined },
            }
          );
          return { status: result.status, text: result.stdout + result.stderr };
        });
        assert.strictEqual(output.status, 1, output.text);
        const verdict = yield* exhaustive({
          axes: {
            message: [
              "Runtime skip: src/probe.mbt.test.ts > named",
              'Named probe "positive": TestTimeoutError',
              'Named probe "positive": pass',
              'Named probe "positive": diagnostic retry',
              "suite/compile error",
              " killed ",
            ],
          },
          prop: ({ message }) =>
            Effect.sync(() => {
              assert.strictEqual(
                Str.includes(message)(output.text),
                message !== " killed ",
                output.text
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 120_000 }
  );

  it.effect(
    "credits only the single named assertion or model violation in a filtered mutation",
    () =>
      Effect.gen(function* () {
        const outcomes = {
          pass: { state: "pass" },
          skipped: { state: "skip" },
          timeout: { state: "fail", errors: [{ name: "TestTimeoutError" }] },
          thrown: { state: "fail", errors: [{ name: "Error" }] },
          mixed: {
            state: "fail",
            errors: [{ name: "AssertionError" }, { name: "Error" }],
          },
          empty: { state: "fail", errors: [] },
          stale: { state: "pass", errors: [{ name: "AssertionError" }] },
          crash: undefined,
          assertion: { state: "fail", errors: [{ name: "AssertionError" }] },
          model: { state: "fail", errors: [{ name: "ExhaustiveViolation" }] },
        };
        const verdict = yield* exhaustive({
          axes: {
            outcome: R.keys(outcomes),
            filtered: [false, true],
            layout: [
              "single",
              "before",
              "after",
              "duplicate",
              "missing",
              "different",
            ],
          },
          prop: ({ outcome, filtered, layout }) =>
            Effect.sync(() => {
              const target = {
                fullName: "src/value.mbt.test.ts > group > positive",
                result: outcomes[outcome],
              };
              const sibling = {
                fullName: "src/value.mbt.test.ts > group > exact",
                result: outcomes.assertion,
              };
              const selectedTests = {
                single: [target],
                before: [sibling, target],
                after: [target, sibling],
                duplicate: [target, target],
                different: [sibling],
                missing: [],
              }[layout];
              const accepted =
                filtered &&
                layout === "single" &&
                (outcome === "assertion" || outcome === "model");
              assert.strictEqual(
                probeProblem({
                  name: "group positive",
                  filtered,
                  selectedTests,
                }) === undefined,
                accepted
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
  );
};
