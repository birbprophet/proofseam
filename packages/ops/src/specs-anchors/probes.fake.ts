import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as R from "effect/Record";
import * as Result from "effect/Result";

import { edit } from "../specs-anchors-harness.fake.ts";
import { referenceProblems } from "../specs-anchors-tests.ts";
import { referencesOf } from "../specs-anchors.ts";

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

export const registerProbeTests = () => {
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

  it.effect("preserves the file and title of every break and model twin", () =>
    Effect.gen(function* () {
      const sections = ["mbt", "proofs", "security"] as const;
      const namedFlags = [false, true] as const;
      const twins = ["missing", "valid", "malformed"] as const;
      const completedMalformed = new Set<string>();
      const completedValid = new Set<string>();
      const result = yield* exhaustive({
        axes: {
          section: sections,
          named: namedFlags,
          twin: twins,
        },
        prop: ({ section, named, twin }) =>
          Effect.sync(() => {
            const key = `${section}:${String(named)}:${twin}`;
            const file = "nested suite.test.ts";
            const test = "named";
            const name = named ? test : undefined;
            const ref = { path: "twin.test.ts", test: "twin" };
            const models = {
              "model.spock": {
                covers: ["source.ts"] as const,
                ...(twin === "missing"
                  ? {}
                  : {
                      twinTestRef: twin === "valid" ? ref : { path: ref.path },
                    }),
              },
            };
            const suite = section + " " + file;
            const actual = referencesOf({
              suites: {
                [suite]: [
                  named ? { ...edit(1), killedBy: test } : edit(1),
                  edit(2),
                ],
              },
              specs: models,
            });
            if (twin === "malformed") {
              assert.isTrue(Result.isFailure(actual));
              completedMalformed.add(key);
            } else {
              assert.deepStrictEqual(
                Result.isSuccess(actual) ? actual.success : actual.failure,
                [
                  { file, at: suite + " breaks[0] killedBy", name },
                  { file, at: suite + " breaks[1] killedBy", name: undefined },
                  ...(twin === "valid"
                    ? [
                        {
                          file: ref.path,
                          at: "specs model.spock twinTestRef",
                          name: ref.test,
                        },
                      ]
                    : []),
                ]
              );
              completedValid.add(key);
            }
          }),
      });
      assert.strictEqual(result._tag, "Passed", JSON.stringify(result));
      const allKeys = Arr.flatMap(sections, (section) =>
        Arr.flatMap(namedFlags, (named) =>
          Arr.map(twins, (twin) => ({
            key: `${section}:${String(named)}:${twin}`,
            twin,
          }))
        )
      );
      assert.sameMembers(
        [...completedMalformed],
        Arr.map(
          Arr.filter(allKeys, (c) => c.twin === "malformed"),
          (c) => c.key
        )
      );
      assert.sameMembers(
        [...completedValid],
        Arr.map(
          Arr.filter(allKeys, (c) => c.twin !== "malformed"),
          (c) => c.key
        )
      );
    })
  );
};
