import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as R from "effect/Record";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  edit,
  problemsOf,
  ROOT,
  seed,
  withRoot,
  write,
  writeSpecs,
} from "../specs-anchors-harness.fake.ts";
import { checkSpecs } from "../specs-anchors.ts";
import { readUtf8, runner, specsAnchorsGitOps, twin } from "./fixtures.fake.ts";

const { nested } = specsAnchorsGitOps;

const runtime = {
  beforeEach:
    'beforeEach(ctx => ctx.skip()); it("target", () => expect(1).toBe(1))',
  beforeAll:
    'beforeAll(ctx => ctx.skip()); it("target", () => expect(1).toBe(1))',
  afterEach: 'afterEach(c => c.skip()); it("target", () => expect(1).toBe(1))',
  onTestFinished: 'it("target", () => {onTestFinished(c => c.skip())})',
  onTestFailed:
    'it("target", () => {onTestFailed(c => c.skip()); expect(1).toBe(2)})',
  current: 'it("target", () => TestRunner.getCurrentTest().context.skip())',
  row: 'it.each([1])("target", a => TestRunner.getCurrentTest().context.skip())',
  direct: 'it("target", ctx => ctx.skip())',
  renamed: 'it("target", renamed => {const context=renamed; context.skip()})',
  destructured: 'it("target", ({skip: omit}) => omit())',
  forwarded:
    'const forward=ctx=>ctx.skip(); it("target", value=>forward(value))',
  bound: 'const forward=ctx=>ctx.skip(); it("target", forward.bind(null))',
  effect: 'it.effect("target", ctx=>ctx.skip())',
  helper:
    'const register=()=>beforeEach(ctx=>ctx.skip()); register(); describe("inner",()=>it("target",()=>{}))',
  for: 'it.for([1])("target", (n,ctx)=>ctx.skip())',
};

const accepted = {
  expect: 'it("target", ({expect})=>expect(1).toBe(1))',
  signal: 'it("target", ({signal})=>expect(signal.aborted).toBe(false))',
  ordinary: 'it("target", function(){expect(1).toBe(1)})',
  pair: 'it.each([[1, 2]])("target", (a, b) => expect(a + b).toBe(3))',
  task: 'it.live("target", ({task})=>Effect.sync(()=>expect(task.file.filepath).toContain("routes.test.ts")))',
};

const routes = "packages/ops/src/routes.test.ts";

const runRoutes = (root: string, pattern: string, plan: string) => {
  const output = path.join(root, "report.json");
  fs.rmSync(output, { force: true });
  const child = spawnSync(
    "node",
    [
      "node_modules/vitest/vitest.mjs",
      "run",
      routes,
      "-t",
      pattern,
      ...(pattern === "bail" ? ["--bail=1"] : []),
      "--reporter=json",
      "--outputFile",
      output,
    ],
    {
      cwd: root,
      encoding: "utf8",
      timeout: 30000,
      env: { ...process.env, FORMAL_MUTANT_PLAN: plan },
    }
  );
  assert.isTrue(fs.existsSync(output), child.stderr + child.stdout);
  const report = S.decodeSync(
    S.fromJsonString(
      S.Struct({
        numPassedTests: S.Number,
        numFailedTests: S.Number,
        testResults: S.Array(S.Struct({ message: S.String })),
      })
    )
  )(readUtf8(output));
  return {
    status: child.status,
    passed: report.numPassedTests,
    failed: report.numFailedTests,
    message: report.testResults[0]?.message ?? "",
  };
};

export const registerRuntimeSkipTests = (): void => {
  it.effect(
    "rejects runtime skips as suite errors and preserves filtered and passing tests",
    () =>
      Effect.gen(function* () {
        const observed = yield* withRoot((root) => {
          fs.symlinkSync(
            path.join(ROOT, "node_modules"),
            path.join(root, "node_modules")
          );
          for (const file of ["vite.config.ts", runner, "package.json"])
            write({
              root,
              file,
              text: readUtf8(path.join(ROOT, file)),
            });
          const groups = Arr.map(
            R.toEntries({ ...runtime, ...accepted }),
            ([name, body]) => `describe("${name}",()=>{${body}});`
          );
          const text = `import {it,expect,describe,beforeAll,beforeEach,afterEach,onTestFinished,onTestFailed,TestRunner} from "@effect/vitest";
 import * as Effect from "effect/Effect";
 ${Arr.join(groups, "\n")}
 describe("bail",()=>{
 it("first",()=>expect(false).toBe(true));
 it("second",()=>expect(true).toBe(true));
 });`;
          write({ root, file: routes, text });
          seed(root);
          writeSpecs({
            root,
            suites: {
              [routes]: Arr.map(R.keys(accepted), (name, i) => ({
                ...edit(i),
                killedBy: name + " target",
              })),
            },
          });
          assert.deepStrictEqual(
            problemsOf(checkSpecs({ root, configured: [] })),
            []
          );
          const valid = Arr.join(R.keys(accepted), "|");
          const plan = path.join(root, "plan");
          for (const file of [plan, plan + ".bail"])
            write({
              root,
              file: path.basename(file),
              text: JSON.stringify({
                progress: file + ".jsonl",
                jobs: [
                  { test: path.join(root, routes), report: file + ".report" },
                ],
              }),
            });
          const bail = runRoutes(root, "bail", plan + ".bail");
          const clean = runRoutes(root, valid, "");
          const skipped = runRoutes(root, "target", plan);
          const retry = runRoutes(root, valid, plan);
          return { clean, skipped, retry, bail };
        });
        const { clean, skipped, retry, bail } = observed;
        assert.strictEqual(bail.status, 1, bail.message);
        assert.strictEqual(bail.failed, 1, bail.message);
        assert.strictEqual(bail.passed, 1, bail.message);
        assert.strictEqual(clean.status, 0, clean.message);
        assert.strictEqual(clean.passed, R.keys(accepted).length);
        assert.strictEqual(skipped.status, 1);
        assert.strictEqual(skipped.failed, 0, skipped.message);
        assert.strictEqual(skipped.passed, clean.passed);
        assert.strictEqual(retry.status, 1);
        assert.strictEqual(retry.message, skipped.message);
        const verdict = yield* exhaustive({
          axes: { route: R.keys({ ...runtime, ...accepted }) },
          prop: ({ route }) =>
            Effect.sync(() => {
              const label = `Runtime skip: ${routes} > ${route} > ${route === "helper" ? "inner > " : ""}target`;
              assert.strictEqual(
                Str.includes(label)(skipped.message),
                Arr.some(R.keys(runtime), (key) => key === route),
                skipped.message
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 120_000 }
  );

  it.effect(
    "requires the runner in suite owners and a required project for every twin",
    () =>
      Effect.gen(function* () {
        const moved = "apps/web/src/trajectory.conformance.test.ts";
        const valid =
          "packages/core/src/contract/trajectory.conformance.test.ts";
        const bad = "packages/new/src/probe.test.ts";
        const observed = yield* withRoot((root) => {
          nested(root, ["packages/core", "apps/web"]);
          seed(root);
          write({
            root,
            file: "packages/new/package.json",
            text: '{"type":"module"}',
          });
          write({
            root,
            file: "packages/new/vite.config.ts",
            text: "export default {test:{}}",
          });
          for (const file of [moved, valid, bad])
            write({
              root,
              file,
              text: `import {it,beforeEach} from "@effect/vitest";
 beforeEach(({skip})=>skip());
 it.effect("${twin}",()=>{});`,
            });
          const entry = (file: string) => ({
            covers: ["src/a.ts"],
            twinTestRef: { path: file, test: twin },
          });
          const suite = {
            covers: ["src/a.ts"],
            breaks: [{ ...edit(0), killedBy: twin }],
          };
          write({
            root,
            file: "specs.json",
            text: JSON.stringify({
              mbt: {
                [valid]: suite,
                [bad]: { ...suite, breaks: [{ ...edit(1), killedBy: twin }] },
              },
              specs: { "one.spock": entry(valid), "two.spock": entry(moved) },
            }),
          });
          const problems = problemsOf(checkSpecs({ root, configured: [] }));
          write({
            root,
            file: ".github/workflows/ready.yml",
            text: "jobs: {}",
          });
          const unreadable = problemsOf(checkSpecs({ root, configured: [] }));
          return { problems, unreadable };
        });
        const verdict = yield* exhaustive({
          axes: {
            check: [
              "packages/core: project",
              "packages/new",
              moved,
              valid,
              "workflow",
            ],
          },
          prop: ({ check }) =>
            Effect.sync(() => {
              const messages = Arr.join(observed.problems, "\n");
              if (check === "workflow")
                assert.include(
                  Arr.join(observed.unreadable, " "),
                  "cannot determine required"
                );
              else if (check === moved)
                assert.include(
                  messages,
                  moved + ": twin outside required",
                  messages
                );
              else if (check === "packages/new")
                assert.isTrue(
                  Arr.some(
                    observed.problems,
                    (p) => Str.includes(check)(p) && Str.includes("must use")(p)
                  ),
                  messages
                );
              else assert.notInclude(messages, check, messages);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 120_000 }
  );
};
