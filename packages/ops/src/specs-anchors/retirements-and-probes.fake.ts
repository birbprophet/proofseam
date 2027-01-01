import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import { canonicalJson, sha256Digest } from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as R from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  edit,
  importCommits,
  place,
  problemsOf,
  specsText,
  type Suites,
  withRoot,
  write,
  writeSpecs,
} from "../specs-anchors-harness.fake.ts";
import { referenceProblems } from "../specs-anchors-tests.ts";
import {
  checkAnchors,
  referencesOf,
  type Retirement,
} from "../specs-anchors.ts";

const RETIREE = {
  one: [edit(0), edit(1), edit(2), edit(3)],
  two: [edit(4)],
};
const PIN: Retirement = {
  suite: "mbt one",
  from: 1,
  to: 3,
  digest: sha256Digest(
    canonicalJson(
      Arr.map([edit(0), edit(1), edit(2)], ({ file, find, replace }) => ({
        file,
        find,
        replace,
        expectCompileError: false,
      }))
    )
  ),
};
const ALL_PIN: Retirement = {
  suite: "mbt one",
  from: 0,
  to: 4,
  digest: sha256Digest(
    canonicalJson(
      Arr.map(RETIREE.one, ({ file, find, replace }) => ({
        file,
        find,
        replace,
        expectCompileError: false,
      }))
    )
  ),
};
const RETIRED = { ...RETIREE, one: [edit(0), edit(3)] };
interface Retiral {
  readonly base?: Suites;
  readonly after?: Suites;
  readonly pins?: ReadonlyArray<Retirement> | undefined;
  readonly broken?: string;
}
const RETIRALS = {
  exact: {},
  "named killers": {
    base: {
      ...RETIREE,
      one: Arr.map(RETIREE.one, (kept) => ({ ...kept, killedBy: "a test" })),
    },
  },
  "later triple": {
    base: { ...RETIREE, one: [...RETIREE.one, edit(5)] },
    after: { ...RETIREE, one: [edit(0), edit(3), edit(5)] },
  },
  "later triple is dropped": {
    base: { ...RETIREE, one: [...RETIREE.one, edit(5)] },
    broken: "mbt one breaks[2]",
  },
  "no pin": { pins: [], broken: "mbt one breaks[1]" },
  "shipped pins": { pins: undefined, broken: "mbt one breaks[1]" },
  "pin for another suite": {
    pins: [{ ...PIN, suite: "mbt two" }],
    broken: "mbt one breaks[1]",
  },
  "pin for another section": {
    pins: [{ ...PIN, suite: "proofs one" }],
    broken: "mbt one breaks[1]",
  },
  "one more is dropped": {
    after: { ...RETIREE, one: [edit(0)] },
    broken: "mbt one breaks[1]",
  },
  "an earlier one is dropped": {
    after: { ...RETIREE, one: [edit(3)] },
    broken: "mbt one breaks[0]",
  },
  "a survivor is weakened": {
    after: { ...RETIREE, one: [edit(0), { ...edit(3), replace: "y" }] },
    broken: "mbt one breaks[1]",
  },
  "survivors trade places": {
    after: { ...RETIREE, one: [edit(3), edit(0)] },
    broken: "mbt one breaks[0]",
  },
  "the suite is dropped": {
    after: { two: RETIREE.two },
    broken: "mbt one",
  },
  "another suite is dropped": {
    after: { one: RETIRED.one },
    broken: "mbt two",
  },
  "the base has another prefix": {
    base: {
      ...RETIREE,
      one: [{ ...edit(0), replace: "y" }, ...Arr.drop(RETIREE.one, 1)],
    },
    after: { ...RETIREE, one: [{ ...edit(0), replace: "y" }, edit(3)] },
    broken: "mbt one breaks[1]",
  },
  "the base has another retiree": {
    base: {
      ...RETIREE,
      one: [edit(0), { ...edit(1), replace: "y" }, edit(2), edit(3)],
    },
    broken: "mbt one breaks[1]",
  },
  "the base has a flagged retiree": {
    base: {
      ...RETIREE,
      one: [
        edit(0),
        { ...edit(1), expectCompileError: true },
        edit(2),
        edit(3),
      ],
    },
    broken: "mbt one breaks[1]",
  },
  "already retired": { base: RETIRED },
  "already retired, then one more": {
    base: RETIRED,
    after: { ...RETIREE, one: [edit(0)] },
    broken: "mbt one breaks[1]",
  },
  "whole suite exact": {
    after: { two: RETIREE.two },
    pins: [ALL_PIN],
  },
  "whole suite keeps later triple": {
    base: { ...RETIREE, one: [...RETIREE.one, edit(5)] },
    after: { ...RETIREE, one: [edit(5)] },
    pins: [ALL_PIN],
  },
  "whole suite with later triple dropped": {
    base: { ...RETIREE, one: [...RETIREE.one, edit(5)] },
    after: { two: RETIREE.two },
    pins: [ALL_PIN],
    broken: "mbt one",
  },
  "whole suite wrong digest": {
    after: { two: RETIREE.two },
    pins: [{ suite: "mbt one", from: 0, to: 4, digest: PIN.digest }],
    broken: "mbt one",
  },
  "whole suite drops other suite": {
    after: {},
    pins: [ALL_PIN],
    broken: "mbt two",
  },
  "multi-range exact": {
    after: { ...RETIREE, one: [edit(1), edit(3)] },
    pins: [
      {
        suite: "mbt one",
        ranges: [
          { from: 0, to: 1 },
          { from: 2, to: 3 },
        ],
        digest: PIN.digest,
      },
    ],
  },
  "multi-range drops middle survivor": {
    after: { ...RETIREE, one: [edit(3)] },
    pins: [
      {
        suite: "mbt one",
        ranges: [
          { from: 0, to: 1 },
          { from: 2, to: 3 },
        ],
        digest: PIN.digest,
      },
    ],
    broken: "mbt one breaks[0]",
  },
  "multi-range overlapping refused": {
    after: { ...RETIREE, one: [edit(3)] },
    pins: [
      {
        suite: "mbt one",
        ranges: [
          { from: 0, to: 2 },
          { from: 1, to: 3 },
        ],
        digest: PIN.digest,
      },
    ],
    broken: "mbt one breaks[0]",
  },
  "multi-range unsorted refused": {
    after: { ...RETIREE, one: [edit(1), edit(3)] },
    pins: [
      {
        suite: "mbt one",
        ranges: [
          { from: 2, to: 3 },
          { from: 0, to: 1 },
        ],
        digest: PIN.digest,
      },
    ],
    broken: "mbt one breaks[0]",
  },
  "multi-range empty refused": {
    after: { ...RETIREE, one: [edit(1), edit(3)] },
    pins: [{ suite: "mbt one", ranges: [], digest: PIN.digest }],
    broken: "mbt one breaks[0]",
  },
} satisfies Readonly<Record<string, Retiral>>;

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

export const registerRetirementAndProbeTests = () => {
  it.effect(
    "retires only the pinned triples of a base suite and keeps every other triple",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            name: R.keys(RETIRALS),
            history: ["branch", "pushed", "uncommitted"] as const,
          },
          prop: ({ name, history }) =>
            withRoot((root) => {
              const retiral: Retiral = RETIRALS[name];
              const { base = RETIREE, after = RETIRED, broken } = retiral;
              const pins = "pins" in retiral ? retiral.pins : [PIN];
              write({ root, file: "src/a.ts", text: "a0;a1;a2;a3;a4;a5;" });
              const sha = importCommits({
                root,
                commits: {
                  base: { specs: specsText(base) },
                  head: { parent: "base", specs: specsText(after) },
                },
              });
              place({
                root,
                head: sha(history === "uncommitted" ? "base" : "head"),
                main: sha(history === "pushed" ? "head" : "base"),
              });
              writeSpecs({ root, suites: after });
              const problems = problemsOf(
                checkAnchors({
                  root,
                  configured: history === "pushed" ? [sha("base")] : [],
                  ...(pins === undefined ? {} : { retirements: pins }),
                })
              );
              const label = JSON.stringify({ name, history, problems });
              assert.strictEqual(
                problems.length,
                broken === undefined ? 0 : 1,
                label
              );
              if (broken === undefined) return;
              const [problem = ""] = problems;
              assert.isTrue(Str.startsWith(`${broken}: `)(problem), label);
              assert.include(problem, sha("base"));
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 120_000 }
  );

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
      const result = yield* exhaustive({
        axes: {
          section: ["mbt", "proofs", "security"],
          named: [false, true],
          twin: ["missing", "valid", "malformed"],
        },
        prop: ({ section, named, twin }) =>
          Effect.sync(() => {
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
              return;
            }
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
          }),
      });
      assert.strictEqual(result._tag, "Passed", JSON.stringify(result));
    })
  );
};
