import { spawnSync } from "node:child_process";

import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import {
  FIRST,
  git,
  inTempRoot,
  ROOT,
  seed,
  write,
} from "../specs-anchors-harness.fake.ts";
import {
  hasSinglePassingTwin,
  twinTestPattern,
  twinVitestArgs,
} from "../specs-anchors-twin.ts";
import { fixture } from "./fixtures.fake.ts";

const SCRIPT = "packages/ops/src/specs-anchor-guard.ts";

export const registerTwinExecutionTests = (): void => {
  it.effect(
    "builds exact escaped single-worker Vitest arguments and verifies single passing twin reports",
    () =>
      Effect.gen(function* () {
        const names = [
          "accepts traces",
          "accepts exactly the legal seam-run traces as trajectory/1",
          "checks a+b (1.0) [ok] $x^y?",
          "a.b|c",
          "-flag case",
        ] as const;
        const patternVerdict = yield* exhaustive({
          axes: { name: names },
          prop: ({ name }) =>
            Effect.sync(() => {
              const raw = twinTestPattern(name);
              const re = new RegExp(raw, "u");
              assert.isTrue(re.test(name), name);
              assert.isTrue(re.test(`Suite Name ${name}`), name);
              assert.isFalse(re.test(`${name} extra`), name);
              assert.isFalse(re.test(`prefix${name}`), name);
              assert.isFalse(re.test(`Suite prefix${name}`), name);
              if (name === "a.b|c") {
                assert.isFalse(re.test("axb"));
                assert.isFalse(re.test("c"));
              }
              if (name === "checks a+b (1.0) [ok] $x^y?")
                assert.isFalse(re.test("checks aab (1.0) [ok] $x^y?"));
              const args = twinVitestArgs({
                path: "twin.test.ts",
                test: name,
                outputFile: "/tmp/report.json",
              });
              assert.deepStrictEqual(args, [
                "test",
                "run",
                "twin.test.ts",
                "--maxWorkers=1",
                "--testNamePattern",
                raw,
                "--reporter=json",
                "--outputFile=/tmp/report.json",
              ]);
            }),
        });
        assert.strictEqual(
          patternVerdict._tag,
          "Passed",
          JSON.stringify(patternVerdict)
        );

        const reportVerdict = yield* exhaustive({
          axes: {
            suiteMatches: [false, true],
            count: [0, 1, 2],
            status: ["passed", "failed", "skipped", "pending"] as const,
            hasSibling: [false, true],
          },
          prop: ({ suiteMatches, count, status, hasSibling }) =>
            Effect.sync(() => {
              const suitePath = "/repo/twin.test.ts";
              const test = "target twin";
              const matched =
                count === 0
                  ? []
                  : Arr.makeBy(count, () => ({
                      title: test,
                      status,
                    }));
              const sibling = hasSibling
                ? [{ title: "unrelated sibling", status: "skipped" }]
                : [];
              const ok = hasSinglePassingTwin({
                report: {
                  testResults: [
                    {
                      name: suiteMatches ? suitePath : "/repo/other.test.ts",
                      assertionResults: [...sibling, ...matched],
                    },
                  ],
                },
                suitePath,
                test,
              });
              assert.strictEqual(
                ok,
                suiteMatches && count === 1 && status === "passed"
              );
            }),
        });
        assert.strictEqual(
          reportVerdict._tag,
          "Passed",
          JSON.stringify(reportVerdict)
        );
      })
  );

  it.effect(
    "runs only the named twin test in specs-anchor-guard and fails closed on failures or runtime skips",
    () =>
      Effect.gen(function* () {
        const twinTitle = "checks seam/1 (a+b) [ok]";
        const verdict = yield* inTempRoot((root) => {
          seed(root);
          git({ root, args: ["init", "-q", "--template=", "-b", "main"] });
          fixture(root);
          write({
            root,
            file: "package.json",
            text: '{"name":"tmp-twin","private":true,"type":"module"}',
          });
          git({ root, args: ["add", "src/a.ts"] });
          write({
            root,
            file: "one",
            text: 'import {it} from "@effect/vitest"; it.effect("oracle",()=>{});',
          });
          write({
            root,
            file: "specs.json",
            text: JSON.stringify({
              mbt: {
                one: {
                  covers: ["src/a.ts"],
                  breaks: Arr.map(FIRST, (item) => ({
                    ...item,
                    killedBy: "oracle",
                  })),
                },
              },
              specs: {
                "seam.spock": {
                  covers: ["src/a.ts"],
                  twinTestRef: { path: "twin.test.ts", test: twinTitle },
                },
              },
            }),
          });
          return exhaustive({
            axes: { mode: ["ok", "fail", "runtime-skip"] as const },
            prop: ({ mode }) =>
              Effect.sync(() => {
                const body = {
                  ok: "expect(1).toBe(1);",
                  fail: "expect(1).toBe(2);",
                  "runtime-skip": "ctx.skip();",
                }[mode];
                write({
                  root,
                  file: "twin.test.ts",
                  text: `import {describe,expect,it} from "@effect/vitest";
describe("seam (v1)", () => {
  it("${twinTitle}", (ctx) => { ${body} });
  it("${twinTitle} extra", () => { throw new Error("suffix sibling ran"); });
  it("checks seam/1 (ab) [ok]", () => { throw new Error("regex sibling ran"); });
  it("unrelated sibling", () => { throw new Error("unrelated sibling ran"); });
});`,
                });
                const child = spawnSync("bun", ["run", SCRIPT, root], {
                  cwd: ROOT,
                  encoding: "utf8",
                  env: {
                    ...process.env,
                    FORMAL_MUTANT_PLAN: "/nonexistent/plan.json",
                  },
                });
                const combined = child.stdout + child.stderr;
                assert.isTrue(
                  Str.startsWith("specs anchors: 3 triples")(child.stdout),
                  combined
                );
                if (mode === "ok")
                  assert.strictEqual(child.status, 0, combined);
                else assert.notStrictEqual(child.status, 0, combined);
              }),
          });
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 120_000 }
  );
};
