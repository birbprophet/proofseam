import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as R from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import {
  edit,
  type Edit,
  inTempRoot,
  INVALID_BYTE,
  problemsOf,
  seed,
  specsText,
  withRoot,
  write,
} from "../specs-anchors-harness.fake.ts";
import { checkAnchors } from "../specs-anchors.ts";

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
    '{"unknown":[],"mbt"'
  )(GOOD_TEXT),
  "string includes": Str.replace('{"mbt"', '{"includes":"","mbt"')(GOOD_TEXT),
  "model without covers": Str.replace(
    '{"mbt"',
    '{"specs":{"a.spock":{"mode":"gate"}},"mbt"'
  )(GOOD_TEXT),
  "invalid UTF-8": Str.replace('"x"', `"${INVALID_BYTE}"`)(GOOD_TEXT),
  "no replace": Str.replace(',"replace":"x"', "")(GOOD_TEXT),
  "numeric find": Str.replace('"a0"', "0")(GOOD_TEXT),
} as const;

export const registerTriplesAndManifestTests = () => {
  it.effect(
    "accepts a triple only when its find occurs once in a regular file inside the root and no triple repeats",
    () =>
      Effect.gen(function* () {
        const sources = ["none", "once", "twice", "overlapping"] as const;
        const targets = R.keys(PATHS);
        const edits = ["plain", "empty", "noop"] as const;
        const copies = ["none", "same suite", "other suite"] as const;
        const completedAccepted = new Set<string>();
        const completedProblem = new Set<string>();
        const completedInvalid = new Set<string>();
        const verdict = yield* inTempRoot((top) => {
          const root = path.join(top, "repo");
          write({ root, file: "src/other.ts", text: "one" });
          write({ root: top, file: "outside.ts", text: "abab" });
          fs.symlinkSync("a.ts", path.join(root, "src/link.ts"));
          fs.symlinkSync("src", path.join(root, "linked"));
          fs.symlinkSync("../../outside.ts", path.join(root, "src/out.ts"));
          return exhaustive({
            axes: {
              source: sources,
              target: targets,
              edit: edits,
              copy: copies,
            },
            prop: ({ source, target, edit: editKey, copy }) =>
              Effect.sync(() => {
                const key = `${source}:${target}:${editKey}:${copy}`;
                const { text, problem: matchProblem } = SOURCES[source];
                write({ root, file: "src/a.ts", text });
                const [file, pathProblem] = PATHS[target];
                const { find, replace, problem: editProblem } = EDITS[editKey];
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
                    second: [
                      near,
                      ...(copy === "other suite" ? [subject] : []),
                    ],
                  }),
                });
                const invalid = Arr.contains([UNNORMALIZED, EMPTY], pathProblem)
                  ? pathProblem
                  : editProblem;
                const problem = pathProblem ?? matchProblem;
                const triple = JSON.stringify(subject);
                const own = (at: string) =>
                  problem === undefined ? [] : [`${at}: ${problem}: ${triple}`];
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
                const checked = checkAnchors({ root });
                if (invalid === undefined) {
                  assert.deepStrictEqual(problemsOf(checked), expected);
                  assert.strictEqual(
                    Result.isSuccess(checked),
                    expected.length === 0
                  );
                  if (expected.length === 0) completedAccepted.add(key);
                  else completedProblem.add(key);
                } else {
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
                  completedInvalid.add(key);
                }
              }),
          });
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        const expectedAccepted: Array<string> = [];
        const expectedProblem: Array<string> = [];
        const expectedInvalid: Array<string> = [];
        for (const source of sources) {
          for (const target of targets) {
            const [, pathProblem] = PATHS[target];
            const matchProblem = SOURCES[source].problem;
            for (const editKey of edits) {
              const editProblem = EDITS[editKey].problem;
              const invalid = Arr.contains([UNNORMALIZED, EMPTY], pathProblem)
                ? pathProblem
                : editProblem;
              for (const copy of copies) {
                const key = `${source}:${target}:${editKey}:${copy}`;
                if (invalid !== undefined) {
                  expectedInvalid.push(key);
                } else if (
                  pathProblem === undefined &&
                  matchProblem === undefined &&
                  copy === "none"
                ) {
                  expectedAccepted.push(key);
                } else {
                  expectedProblem.push(key);
                }
              }
            }
          }
        }
        assert.sameMembers([...completedAccepted], expectedAccepted);
        assert.sameMembers([...completedProblem], expectedProblem);
        assert.sameMembers([...completedInvalid], expectedInvalid);
      }),
    { timeout: 120_000 }
  );

  it.effect(
    "refuses a manifest that is malformed, repeats a key, or cannot be read, now or at the base",
    () =>
      Effect.gen(function* () {
        const defects = R.keys(MALFORMED);
        const completedDefects = new Set<string>();
        const verdict = yield* inTempRoot((root) => {
          write({ root, file: "src/a.ts", text: "a0" });
          return exhaustive({
            axes: {
              defect: defects,
            },
            prop: ({ defect }) =>
              Effect.sync(() => {
                write({
                  root,
                  file: "specs.json",
                  text: MALFORMED[defect],
                });
                const [first, ...others] = problemsOf(checkAnchors({ root }));
                const problem = String(first);
                assert.deepStrictEqual(others, []);
                assert.isTrue(
                  Str.startsWith(
                    "cannot read specs.json in the working tree: "
                  )(problem),
                  problem
                );
                completedDefects.add(defect);
              }),
          });
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.sameMembers([...completedDefects], defects);

        const kinds = ["missing", "linked", "directory"] as const;
        const completedKinds = new Set<string>();
        const unreadable = yield* exhaustive({
          axes: { kind: kinds },
          prop: ({ kind }) =>
            withRoot((root) => {
              write({ root, file: "src/a.ts", text: "a0" });
              write({ root, file: "real.json", text: GOOD_TEXT });
              if (kind === "linked")
                fs.symlinkSync("real.json", path.join(root, "specs.json"));
              if (kind === "directory")
                fs.mkdirSync(path.join(root, "specs.json"));
              assert.deepStrictEqual(problemsOf(checkAnchors({ root })), [
                `specs.json: ${{ missing: MISSING, linked: SYMLINK, directory: "the path is not a regular file" }[kind]}`,
              ]);
              completedKinds.add(kind);
            }),
        });
        assert.strictEqual(
          unreadable._tag,
          "Passed",
          JSON.stringify(unreadable)
        );
        assert.sameMembers([...completedKinds], [...kinds]);
      }),
    { timeout: 120_000 }
  );

  it.effect(
    "audits the proof and security sections like the mutation suites",
    () =>
      Effect.gen(function* () {
        const sections = ["proofs", "security"] as const;
        const subjects = ["new", "repeated", "unmatched"] as const;
        const completedAccepted = new Set<string>();
        const completedProblem = new Set<string>();
        const verdict = yield* inTempRoot((root) => {
          seed(root);
          const suite = (breaks: ReadonlyArray<Edit>) => ({
            one: { covers: ["src/a.ts"], breaks },
          });
          return exhaustive({
            axes: {
              section: sections,
              subject: subjects,
            },
            prop: ({ section, subject }) =>
              Effect.sync(() => {
                const key = `${section}:${subject}`;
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
                  problemsOf(checkAnchors({ root })),
                  problem === undefined
                    ? []
                    : [
                        `${section} one breaks[0]: ${problem}: ${JSON.stringify(chosen)}`,
                      ]
                );
                if (problem === undefined) completedAccepted.add(key);
                else completedProblem.add(key);
              }),
          });
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        const cells = Arr.flatMap(sections, (section) =>
          Arr.map(subjects, (subject) => ({
            key: `${section}:${subject}`,
            accepted: subject === "new",
          }))
        );
        assert.sameMembers(
          [...completedAccepted],
          Arr.map(
            Arr.filter(cells, (c) => c.accepted),
            (c) => c.key
          )
        );
        assert.sameMembers(
          [...completedProblem],
          Arr.map(
            Arr.filter(cells, (c) => !c.accepted),
            (c) => c.key
          )
        );
      }),
    { timeout: 120_000 }
  );
};
