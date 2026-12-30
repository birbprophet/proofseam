import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import {
  canonicalJson,
  parseWorkflowYaml,
  sha256Digest,
} from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as R from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  TIMEOUT,
  ROOT,
  type Edit,
  type Suites,
  specsText,
  INVALID_BYTE,
  inTempRoot,
  withRoot,
  write,
  problemsOf,
  importCommits,
  place,
  edit,
  FIRST,
  BEFORE,
  writeSpecs,
  seed,
} from "./specs-anchors-harness.fake.ts";
import { referenceProblems } from "./specs-anchors-tests.ts";
import {
  checkAnchors,
  referencesOf,
  configuredRefs,
  type Retirement,
} from "./specs-anchors.ts";

const SOURCES = {
  none: { text: "é\nplain\n", problem: "find has no match" },
  once: { text: "é\nabab\nplain\n", problem: undefined },
  twice: {
    text: "é\nabab\nplain\n\nabab",
    problem: "find matches more than once, at lines 2 and 5",
  },
  overlapping: {
    text: "é\nababab\n",
    problem: "find matches more than once, at lines 2 and 2",
  },
} as const;
const UNNORMALIZED = "path must be a normalized repo file";
const EMPTY = "length of at least 1";
const MISSING = "the file is missing or unreadable";
const SYMLINK = "the path goes through a symbolic link";
const PATHS = {
  regular: ["src/a.ts", undefined],
  missing: ["src/gone.ts", MISSING],
  underFile: ["src/a.ts/b.ts", MISSING],
  directory: ["src", "the path is not a regular file"],
  linkedFile: ["src/link.ts", SYMLINK],
  linkedParent: ["linked/a.ts", SYMLINK],
  escapingLink: ["src/out.ts", SYMLINK],
  escaping: ["../outside.ts", UNNORMALIZED],
  absolute: ["/src/a.ts", UNNORMALIZED],
  dotted: ["src/./a.ts", UNNORMALIZED],
  doubled: ["src//a.ts", UNNORMALIZED],
  empty: ["", EMPTY],
  fragment: ["src/a#.ts", UNNORMALIZED],
  glob: ["src/*.ts", UNNORMALIZED],
} as const;
const EDITS = {
  plain: { find: "abab", replace: "x", problem: undefined },
  empty: { find: "", replace: "x", problem: EMPTY },
  noop: {
    find: "abab",
    replace: "abab",
    problem: "mutation break changes nothing",
  },
} as const;

it.effect(
  "accepts a triple only when its find occurs once in a regular file inside the root and no triple repeats",
  () =>
    Effect.gen(function* () {
      const verdict = yield* inTempRoot((top) => {
        const root = path.join(top, "repo");
        write({ root, file: "src/other.ts", text: "one" });
        write({ root: top, file: "outside.ts", text: "abab" });
        fs.symlinkSync("a.ts", path.join(root, "src/link.ts"));
        fs.symlinkSync("src", path.join(root, "linked"));
        fs.symlinkSync("../../outside.ts", path.join(root, "src/out.ts"));
        return exhaustive({
          axes: {
            source: ["none", "once", "twice", "overlapping"] as const,
            target: R.keys(PATHS),
            edit: ["plain", "empty", "noop"] as const,
            copy: ["none", "same suite", "other suite"] as const,
          },
          prop: ({ source, target, edit, copy }) =>
            Effect.sync(() => {
              const { text, problem: matchProblem } = SOURCES[source];
              write({ root, file: "src/a.ts", text });
              const [file, pathProblem] = PATHS[target];
              const { find, replace, problem: editProblem } = EDITS[edit];
              const good = {
                file: "src/other.ts",
                find: "one",
                replace: "two",
              };
              const near = { ...good, replace: "three" };
              const subject = { file, find, replace };
              write({
                root,
                file: "specs.json",
                text: specsText({
                  first: [
                    good,
                    subject,
                    ...(copy === "same suite" ? [subject] : []),
                  ],
                  second: [near, ...(copy === "other suite" ? [subject] : [])],
                }),
              });
              const invalid = Arr.contains([UNNORMALIZED, EMPTY], pathProblem)
                ? pathProblem
                : editProblem;
              const problem = pathProblem ?? matchProblem;
              const triple = JSON.stringify(subject);
              const own = (place: string) =>
                problem === undefined
                  ? []
                  : [`${place}: ${problem}: ${triple}`];
              const again = {
                none: undefined,
                "same suite": "mbt first breaks[2]",
                "other suite": "mbt second breaks[1]",
              }[copy];
              const expected = [
                ...own("mbt first breaks[1]"),
                ...(again === undefined
                  ? []
                  : [
                      ...own(again),
                      `${again}: duplicates mbt first breaks[1]: ${triple}`,
                    ]),
              ];
              const checked = checkAnchors({ root, configured: [] });
              if (invalid === undefined) {
                assert.deepStrictEqual(problemsOf(checked), expected);
                assert.strictEqual(
                  Result.isSuccess(checked),
                  expected.length === 0
                );
                return;
              }
              const [first, ...others] = problemsOf(checked);
              const refusal = String(first);
              assert.deepStrictEqual(others, []);
              assert.isTrue(
                Str.startsWith(
                  "cannot read specs.json in the working tree: mbt first breaks[1]: "
                )(refusal),
                refusal
              );
              assert.include(refusal, invalid);
              assert.isTrue(Str.endsWith(triple)(refusal), refusal);
            }),
        });
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const GOOD: Edit = { file: "src/a.ts", find: "a0", replace: "x" };
const GOOD_TEXT = specsText({ one: [GOOD] });
const MALFORMED = {
  empty: "",
  truncated: Str.slice(0, -1)(GOOD_TEXT),
  "no mbt": "{}",
  "repeated suite": Str.replace(
    '{"mbt":{',
    '{"mbt":{"one":{"breaks":[]},'
  )(GOOD_TEXT),
  "repeated find": Str.replace('"find":', '"find":"gone","find":')(GOOD_TEXT),
  "unknown break key": Str.replace('"find":', '"skip":true,"find":')(GOOD_TEXT),
  "empty killer": Str.replace('"find":', '"killedBy":"","find":')(GOOD_TEXT),
  "blank killer": Str.replace(
    '"find":',
    '"killedBy":" \\t","find":'
  )(GOOD_TEXT),
  "numeric killer": Str.replace('"find":', '"killedBy":7,"find":')(GOOD_TEXT),
  "no breaks": '{"mbt":{"one":{"covers":["src/a.ts"]}}}',
  "empty breaks": '{"mbt":{"one":{"covers":["src/a.ts"],"breaks":[]}}}',
  "no covers": Str.replace('"covers":["src/a.ts"],', "")(GOOD_TEXT),
  "false covers": Str.replace('["src/a.ts"]', "false")(GOOD_TEXT),
  "empty covers": Str.replace('["src/a.ts"]', "[]")(GOOD_TEXT),
  "unnormalized cover": Str.replace("src/a.ts", "src/../a.ts")(GOOD_TEXT),
  "fragment cover": Str.replace('["src/a.ts"]', '["src/a#.ts"]')(GOOD_TEXT),
  "fragment break": Str.replace(
    '"file":"src/a.ts"',
    '"file":"src/a#.ts"'
  )(GOOD_TEXT),
  "glob break": Str.replace(
    '"file":"src/a.ts"',
    '"file":"src/*.ts"'
  )(GOOD_TEXT),
  "empty find": Str.replace('"a0"', '""')(GOOD_TEXT),
  "idle break": Str.replace('"x"', '"a0"')(GOOD_TEXT),
  "unnormalized suite": Str.replace('"one"', '"../one"')(GOOD_TEXT),
  "unknown suite key": Str.replace(
    '"covers"',
    '"skip":true,"covers"'
  )(GOOD_TEXT),
  "unknown manifest key": Str.replace(
    '{"mbt"',
    '{"includes":[],"mbt"'
  )(GOOD_TEXT),
  "model without covers": Str.replace(
    '{"mbt"',
    '{"specs":{"a.spock":{"mode":"gate"}},"mbt"'
  )(GOOD_TEXT),
  "invalid UTF-8": Str.replace('"x"', `"${INVALID_BYTE}"`)(GOOD_TEXT),
  "no replace": Str.replace(',"replace":"x"', "")(GOOD_TEXT),
  "numeric find": Str.replace('"a0"', "0")(GOOD_TEXT),
} as const;

const BASE_DEFECTS = [
  "truncated",
  "repeated suite",
  "unknown break key",
  "blank killer",
  "false covers",
  "fragment break",
  "empty find",
  "idle break",
  "empty breaks",
  "unknown suite key",
  "unknown manifest key",
  "invalid UTF-8",
] as const satisfies ReadonlyArray<keyof typeof MALFORMED>;

const SUBJECTS: ReadonlyArray<{
  readonly defect: keyof typeof MALFORMED;
  readonly where: "now" | "base";
}> = [
  ...Arr.map(R.keys(MALFORMED), (defect) => ({
    defect,
    where: "now" as const,
  })),
  ...Arr.map(BASE_DEFECTS, (defect) => ({
    defect,
    where: "base" as const,
  })),
];

it.effect(
  "refuses a manifest that is malformed, repeats a key, or cannot be read, now or at the base",
  () =>
    Effect.gen(function* () {
      const verdict = yield* inTempRoot((root) => {
        write({ root, file: "src/a.ts", text: "a0" });
        const defects = R.keys(MALFORMED);
        const sha = importCommits({
          root,
          commits: {
            good: { specs: GOOD_TEXT },
            next: { parent: "good", specs: GOOD_TEXT },
            ...R.fromEntries(
              Arr.flatMap(defects, (defect) => [
                [`bad ${defect}`, { specs: MALFORMED[defect] }],
                [
                  `fixed ${defect}`,
                  { parent: `bad ${defect}`, specs: GOOD_TEXT },
                ],
              ])
            ),
          },
        });
        return exhaustive({
          axes: {
            subject: SUBJECTS,
          },
          prop: ({ subject: { defect, where } }) =>
            Effect.sync(() => {
              const base = sha(where === "now" ? "good" : `bad ${defect}`);
              const head = sha(where === "now" ? "next" : `fixed ${defect}`);
              place({ root, head, main: base });
              write({
                root,
                file: "specs.json",
                text: where === "now" ? MALFORMED[defect] : GOOD_TEXT,
              });
              const [first, ...others] = problemsOf(
                checkAnchors({ root, configured: [] })
              );
              const problem = String(first);
              assert.deepStrictEqual(others, []);
              assert.isTrue(
                Str.startsWith(
                  `cannot read specs.json ${where === "now" ? "in the working tree" : `at ${base}`}: `
                )(problem),
                problem
              );
            }),
        });
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

      const unreadable = yield* exhaustive({
        axes: { kind: ["missing", "linked", "directory"] as const },
        prop: ({ kind }) =>
          withRoot((root) => {
            write({ root, file: "src/a.ts", text: "a0" });
            write({ root, file: "real.json", text: GOOD_TEXT });
            if (kind === "linked")
              fs.symlinkSync("real.json", path.join(root, "specs.json"));
            if (kind === "directory")
              fs.mkdirSync(path.join(root, "specs.json"));
            assert.deepStrictEqual(
              problemsOf(checkAnchors({ root, configured: [] })),
              [
                `specs.json: ${{ missing: MISSING, linked: SYMLINK, directory: "the path is not a regular file" }[kind]}`,
              ]
            );
          }),
      });
      assert.strictEqual(unreadable._tag, "Passed", JSON.stringify(unreadable));
    }),
  TIMEOUT
);

it.effect(
  "audits the proof and security sections like the mutation suites",
  () =>
    Effect.gen(function* () {
      const verdict = yield* inTempRoot((root) => {
        seed(root);
        const suite = (breaks: ReadonlyArray<Edit>) => ({
          one: { covers: ["src/a.ts"], breaks },
        });
        return exhaustive({
          axes: {
            section: ["proofs", "security"] as const,
            subject: ["new", "repeated", "unmatched"] as const,
          },
          prop: ({ section, subject }) =>
            Effect.sync(() => {
              const chosen = {
                new: edit(1),
                repeated: edit(0),
                unmatched: edit(9),
              }[subject];
              write({
                root,
                file: "specs.json",
                text: JSON.stringify({
                  mbt: suite([edit(0)]),
                  [section]: suite([chosen]),
                }),
              });
              const problem = {
                new: undefined,
                repeated: "duplicates mbt one breaks[0]",
                unmatched: "find has no match",
              }[subject];
              assert.deepStrictEqual(
                problemsOf(checkAnchors({ root, configured: [] })),
                problem === undefined
                  ? []
                  : [
                      `${section} one breaks[0]: ${problem}: ${JSON.stringify(chosen)}`,
                    ]
              );
            }),
        });
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const LOCKED_WORKFLOW = ".github/workflows/ready.yml";
const Workflow = S.Struct({
  on: S.Struct({
    pull_request: S.Unknown,
    push: S.Struct({ branches: S.Array(S.String) }),
    workflow_dispatch: S.Unknown,
  }),
  jobs: S.Struct({
    select: S.Struct({ env: S.Struct({ BASE: S.String }) }),
    static: S.Struct({
      steps: S.Array(S.Struct({ run: S.optionalKey(S.String) })),
    }),
  }),
});

const SHA = Str.repeat(20)("a1");
const ZERO = Str.repeat(40)("0");
const pushOf = (before: string): string =>
  JSON.stringify({ before, after: SHA });
const pullOf = (sha: string): string =>
  JSON.stringify({ before: "HEAD", pull_request: { base: { sha } } });
const PAYLOADS = {
  missing: undefined,
  empty: "",
  truncated: "{",
  list: "[]",
  "no fields": "{}",
  push: pushOf(SHA),
  "first push": pushOf(ZERO),
  "push from HEAD": pushOf("HEAD"),
  "push from nothing": pushOf(""),
  "push from a short commit": pushOf(Str.slice(0, 39)(SHA)),
  "push from a long commit": pushOf(`${SHA}0`),
  "push from capitals": pushOf(Str.toUpperCase(SHA)),
  "push from a number": '{"before":1}',
  "push with a repeated key": `{"before":"HEAD","before":"${SHA}"}`,
  "push with an invalid byte": `{"before":"${SHA}","ref":"${INVALID_BYTE}"}`,
  pull: pullOf(SHA),
  "pull from HEAD": pullOf("HEAD"),
  "pull from nothing": pullOf(""),
  "pull without a base": '{"pull_request":{}}',
  "pull with a repeated key": `{"pull_request":{"base":{"sha":"HEAD","sha":"${SHA}"}}}`,
  "pull with an invalid byte": `{"pull_request":{"base":{"sha":"${SHA}","ref":"${INVALID_BYTE}"}}}`,
} as const;
const pulls = { pull: SHA };
const others = {
  "no fields": "",
  push: "",
  "first push": "",
  "push from HEAD": "",
  "push from nothing": "",
  "push from a short commit": "",
  "push from a long commit": "",
  "push from capitals": "",
  "push from a number": "",
  pull: "",
  "pull from HEAD": "",
  "pull from nothing": "",
  "pull without a base": "",
};
const EVENTS = {
  push: { push: SHA, "first push": "" },
  pull_request: pulls,
  pull_request_target: pulls,
  workflow_dispatch: others,
  schedule: others,
  release: {},
  "": {},
} as const;

it.effect(
  "compares every commit of a push and a pull request with the base the workflow names",
  () =>
    Effect.gen(function* () {
      const yaml = yield* Effect.fromResult(
        parseWorkflowYaml(
          fs.readFileSync(path.join(ROOT, LOCKED_WORKFLOW), "utf8")
        )
      );
      const { jobs } = yield* S.decodeUnknownEffect(Workflow)(yaml);
      assert.strictEqual(
        jobs.select.env.BASE,
        "${{ github.event.pull_request.base.sha || github.event.before || '' }}"
      );
      assert.isTrue(
        Arr.some(jobs.static.steps, ({ run = "" }) =>
          Str.includes("vp exec toolchain guard")(run)
        )
      );
      const verdict = yield* inTempRoot((root) => {
        seed(root);
        const cut = specsText({ one: FIRST });
        const sha = importCommits({
          root,
          commits: {
            root: { specs: specsText({}) },
            first: { parent: "root", specs: specsText(BEFORE) },
            cut: { parent: "first", specs: cut },
            "last cut": { parent: "cut" },
            "last restored": { parent: "cut", specs: specsText(BEFORE) },
          },
        });
        const eventPath = path.join(root, "event.json");
        return exhaustive({
          axes: {
            event: ["push", "pull_request", "workflow_dispatch"] as const,
            last: ["cut", "restored"] as const,
            base: ["", "root"] as const,
          },
          prop: ({ event, last, base }) =>
            Effect.sync(() => {
              const head = sha(`last ${last}`);
              const first = sha("first");
              place({
                root,
                head,
                main: event === "pull_request" ? undefined : head,
              });
              writeSpecs({
                root,
                suites: last === "cut" ? { one: FIRST } : BEFORE,
              });
              fs.writeFileSync(
                eventPath,
                JSON.stringify(
                  {
                    push: { before: first, after: head },
                    pull_request: {
                      before: sha("cut"),
                      pull_request: { base: { sha: first } },
                    },
                    workflow_dispatch: { ref: "refs/heads/main" },
                  }[event]
                )
              );
              const configured = configuredRefs({
                base: base === "" ? base : sha(base),
                eventName: event,
                eventPath,
              });
              assert.isTrue(Result.isSuccess(configured));
              if (Result.isFailure(configured)) return;
              assert.deepStrictEqual(
                configured.success,
                Arr.filter(
                  [
                    base === "" ? base : sha(base),
                    event === "workflow_dispatch" ? "" : first,
                  ],
                  Str.isNonEmpty
                )
              );
              const label = JSON.stringify({ event, last, base });
              const problems = problemsOf(
                checkAnchors({ root, configured: configured.success })
              );
              assert.deepStrictEqual(
                problems,
                last === "cut" && event !== "workflow_dispatch"
                  ? [`mbt two: the suite at ${first} is gone`]
                  : [],
                label
              );
            }),
        });
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

      const refused = yield* inTempRoot((root) =>
        exhaustive({
          axes: {
            name: R.keys(EVENTS),
            payload: R.keys(PAYLOADS),
            base: ["", "main"] as const,
          },
          prop: ({ name, payload, base }) =>
            Effect.sync(() => {
              const eventPath = path.join(root, "event.json");
              fs.rmSync(eventPath, { force: true });
              const text = PAYLOADS[payload];
              if (text !== undefined) write({ root, file: "event.json", text });
              const refs = configuredRefs({ base, eventName: name, eventPath });
              const accepted: Readonly<Record<string, string>> = EVENTS[name];
              const label = JSON.stringify({ name, payload, refs });
              const sha = accepted[payload];
              assert.strictEqual(
                Result.isSuccess(refs),
                sha !== undefined,
                label
              );
              if (Result.isSuccess(refs))
                assert.deepStrictEqual(
                  refs.success,
                  Arr.filter([base, String(sha)], Str.isNonEmpty),
                  label
                );
            }),
        })
      );
      assert.strictEqual(refused._tag, "Passed", JSON.stringify(refused));
    }),
  TIMEOUT
);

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
  TIMEOUT
);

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
const states = ["run", "skip", "todo", "fails", "runtime"] as const;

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
              mode: state === "fails" || state === "runtime" ? "run" : state,
              fails: state === "fails",
              contextSafe: state !== "runtime",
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
                : { twinTestRef: twin === "valid" ? ref : { path: ref.path } }),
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
