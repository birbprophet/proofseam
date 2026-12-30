import { symlinkSync } from "node:fs";
import { join } from "node:path";

import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as R from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  ROOT,
  TIMEOUT,
  withRoot,
  write,
  edit,
} from "./specs-anchors-harness.fake.ts";
import { checkSpecs } from "./specs-anchors.ts";
import { referenceProblems } from "./specs-tests.ts";

const names = {
  bare: ["cost ($1) + [x]?", true],
  nested: ["inner cost ($1) + [x]?", true],
  full: ["outer inner cost ($1) + [x]?", true],
  separated: ["outer > inner > cost ($1) + [x]?", true],
  truncated: ["cost ($1) + [x]", false],
  absent: ["no such oracle", false],
  prefix: ["cost", false],
  regex: [".*", false],
  suffix: ["ner cost ($1) + [x]?", false],
  missing: [undefined, false],
  blank: [" ", false],
} as const;
const states = ["run", "skip", "todo", "fails"] as const;

it.effect(
  "resolves a formal probe to exactly one enabled test in its own file",
  () =>
    Effect.gen(function* () {
      const result = yield* exhaustive({
        axes: {
          name: R.keys(names),
          state: states,
          count: [0, 1, 2],
          collected: [false, true],
        },
        prop: ({ name, state, count, collected }) =>
          Effect.sync(() => {
            const [query, matches] = names[name];
            const test = {
              title: "outer > inner > cost ($1) + [x]?",
              mode: state === "fails" ? "run" : state,
              fails: state === "fails",
            };
            const files = new Map([["elsewhere", [test]]]);
            if (collected)
              files.set(
                "suite",
                Arr.take(
                  Arr.makeBy(count, () => test),
                  count
                )
              );
            const problems = referenceProblems({
              references: [{ file: "suite", at: "break", name: query }],
              files,
            });
            const valid =
              collected && count === 1 && matches && state === "run";
            assert.strictEqual(problems.length, valid ? 0 : 1);
          }),
      });
      assert.strictEqual(result._tag, "Passed", JSON.stringify(result));
    })
);

const twin = "accepts exactly the legal seam-run traces as trajectory/1";
const cases = {
  nested: ["outer inner named", undefined],
  each: ["row 2", undefined],
  generated: ["computed 3", undefined],
  ghost: ["no such oracle", "no match"],
  duplicate: ["same", "2 matches"],
  skipped: ["disabled", "skip"],
  todo: ["later", "todo"],
  fails: ["inverted", "fails"],
  condition: ["condition", "skip"],
  inherited: ["inherited", "skip"],
  missing: [undefined, "missing test name"],
} as const;

it.effect(
  "checks every break and Spock twin against registered Vitest tasks",
  () =>
    Effect.gen(function* () {
      const problems = yield* withRoot((root) => {
        symlinkSync(join(ROOT, "node_modules"), join(root, "node_modules"));
        const suite = "suite.test.ts";
        const focused = "focus.test.ts";
        const wrapper = "wrapper.test.ts";
        const sibling = "sibling.test.ts";
        const sources = {
          [suite]: `import {it,describe} from "@effect/vitest";
 const decoy="no such oracle";
 describe("outer",()=>describe("inner",()=>it.effect("named",()=>{})));
 it.each([1,2])("row %i",()=>{});
 const register=n=>it.live("computed "+n,()=>{});
 register(3);
 for(const name of ["a","b"])describe(name,()=>it("same",()=>{}));
 it.effect.skip("disabled",()=>{});
 it.todo("later");
 it.fails("inverted",()=>{});
 it.skipIf(true)("condition",()=>{});
 describe.skip("parent",()=>it("inherited",()=>{}));
 it.effect.skip("${twin}",()=>{});`,
          [focused]: `import {it} from "@effect/vitest"; it.only("focused",()=>{});it("other",()=>{});`,
          [sibling]: `import "./suite.test.ts";`,
          [wrapper]: `import "./suite.test.ts";`,
        };
        for (const [file, text] of R.toEntries(sources))
          write({ root, file, text });
        const entries = R.values(cases);
        const breaks = Arr.map(entries, ([name], i) =>
          name === undefined ? edit(i) : { ...edit(i), killedBy: name }
        );
        const covers = ["src/a.ts"];
        const manifest = {
          mbt: {
            [suite]: { covers, breaks },
            [focused]: { covers, breaks: [{ ...edit(20), killedBy: "other" }] },
            [sibling]: {
              covers,
              breaks: [{ ...edit(19), killedBy: "computed 3" }],
            },
            [wrapper]: {
              covers,
              breaks: [{ ...edit(21), killedBy: "computed 3" }],
            },
          },
          specs: {
            "one.spock": {
              covers,
              twinTestRef: { path: suite, test: "computed 3" },
            },
            "two.spock": { covers, twinTestRef: { path: suite, test: twin } },
            "three.spock": {
              covers,
              twinTestRef: { path: suite, test: "no such oracle" },
            },
          },
        };
        write({
          root,
          file: "src/a.ts",
          text: Arr.join(
            Arr.makeBy(22, (i) => edit(i).find),
            ""
          ),
        });
        write({ root, file: "specs.json", text: JSON.stringify(manifest) });
        const checked = checkSpecs({ root, configured: [] });
        return Result.isFailure(checked) ? checked.failure : [];
      });
      const expected: Array<readonly [string, string]> = Arr.flatMap(
        R.values(cases),
        ([, problem], i) =>
          problem === undefined
            ? []
            : [[`mbt suite.test.ts breaks[${i}] killedBy`, problem] as const]
      );
      expected.push(
        ["mbt focus.test.ts breaks[0] killedBy", "skip"],
        ["specs two.spock twinTestRef", "skip"],
        ["specs three.spock twinTestRef", "no match"]
      );
      assert.strictEqual(
        problems.length,
        expected.length,
        JSON.stringify(problems)
      );
      const verdict = yield* exhaustive({
        axes: { entry: expected },
        prop: ({ entry }) =>
          Effect.sync(() => {
            const [at, reason] = entry;
            assert.isTrue(
              Arr.some(
                problems,
                (p) => Str.startsWith(at)(p) && Str.endsWith(reason)(p)
              ),
              JSON.stringify(problems)
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
