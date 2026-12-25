import { execFileSync, spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it, vi } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as R from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { checkSpecs } from "../scripts/specs-anchors.ts";

for (const name of [
  "BASE",
  "GIT_DIR",
  "GIT_WORK_TREE",
  "GIT_INDEX_FILE",
  "GIT_OBJECT_DIRECTORY",
])
  vi.stubEnv(name, undefined);
vi.stubEnv("GIT_CONFIG_GLOBAL", "/dev/null");
vi.stubEnv("GIT_CONFIG_NOSYSTEM", "1");

const TIMEOUT = 120_000;
const ROOT = path.resolve(import.meta.dirname, "../../..");
const SCRIPT = "packages/cli/scripts/specs-anchor-guard.ts";

interface Edit {
  readonly file: string;
  readonly find: string;
  readonly replace: string;
  readonly expectCompileError?: boolean;
}
type Suites = Readonly<Record<string, ReadonlyArray<Edit>>>;

const specsText = (suites: Suites): string =>
  JSON.stringify({
    mbt: R.map(suites, (breaks) => ({ covers: ["src/a.ts"], breaks })),
  });

const inTempRoot = <A, E, R>(use: (root: string) => Effect.Effect<A, E, R>) =>
  Effect.acquireUseRelease(
    Effect.sync(() =>
      fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "specs-anchors-")))
    ),
    use,
    (root) =>
      Effect.sync(() => {
        fs.rmSync(root, { recursive: true, force: true });
      })
  );
const withRoot = <A>(use: (root: string) => A) =>
  inTempRoot((root) => Effect.sync(() => use(root)));

const write = (input: {
  readonly root: string;
  readonly file: string;
  readonly text: string;
}): void => {
  const target = path.join(input.root, input.file);
  fs.mkdirSync(path.dirname(target), { recursive: true });
  fs.writeFileSync(target, input.text);
};

const problemsOf = (
  verdict: Result.Result<string, ReadonlyArray<string>>
): ReadonlyArray<string> => (Result.isFailure(verdict) ? verdict.failure : []);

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
const UNNORMALIZED = "the path is not a normalized path inside the root";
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
  empty: ["", UNNORMALIZED],
} as const;
const EDITS = {
  plain: { find: "abab", replace: "x", problem: undefined },
  empty: { find: "", replace: "x", problem: "find is empty" },
  noop: {
    find: "abab",
    replace: "abab",
    problem: "find and replace are the same",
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
              const problem = editProblem ?? pathProblem ?? matchProblem;
              const triple = JSON.stringify(subject);
              const own = (place: string) =>
                problem === undefined
                  ? []
                  : [`${place}: ${problem}: ${triple}`];
              const again = {
                none: undefined,
                "same suite": "first breaks[2]",
                "other suite": "second breaks[1]",
              }[copy];
              const expected = [
                ...own("first breaks[1]"),
                ...(again === undefined
                  ? []
                  : [
                      ...own(again),
                      `${again}: duplicates first breaks[1]: ${triple}`,
                    ]),
              ];
              const checked = checkSpecs({ root, before: undefined });
              assert.deepStrictEqual(problemsOf(checked), expected);
              assert.strictEqual(
                Result.isSuccess(checked),
                expected.length === 0
              );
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
  "no breaks": '{"mbt":{"one":{"covers":[]}}}',
  "no replace": Str.replace(',"replace":"x"', "")(GOOD_TEXT),
  "numeric find": Str.replace('"a0"', "0")(GOOD_TEXT),
} as const;

const git = (root: string, args: ReadonlyArray<string>, input = ""): string =>
  execFileSync("git", args, { cwd: root, encoding: "utf8", input });

interface Commit {
  readonly parent?: string;
  readonly specs?: string;
}
const importCommits = (
  root: string,
  commits: Readonly<Record<string, Commit>>
): ((name: string) => string) => {
  const names = R.keys(commits);
  const mark = (name: string): number => names.indexOf(name) + 1;
  git(root, ["init", "-q", "--template=", "-b", "main"]);
  git(
    root,
    ["fast-import", "--quiet", "--export-marks=marks"],
    Arr.join(
      Arr.map(
        R.toEntries(commits),
        ([name, { parent, specs }]) =>
          `commit refs/heads/c${mark(name)}\nmark :${mark(name)}\ncommitter t <t@example.com> 0 +0000\ndata 0\n${
            parent === undefined ? "" : `from :${mark(parent)}\n`
          }${
            specs === undefined
              ? ""
              : `M 100644 inline specs.json\ndata ${Buffer.byteLength(specs)}\n${specs}\n`
          }\n`
      ),
      ""
    )
  );
  const marks = new Map(
    Arr.map(
      Str.split("\n")(
        Str.trim(fs.readFileSync(path.join(root, "marks"), "utf8"))
      ),
      (line) => {
        const [key, sha = ""] = Str.split(" ")(line);
        return [key, sha] as const;
      }
    )
  );
  return (name) => {
    const sha = marks.get(`:${mark(name)}`);
    assert.isDefined(sha, name);
    return sha;
  };
};
const MAIN = ".git/refs/remotes/origin/main";
const place = (input: {
  readonly root: string;
  readonly head: string;
  readonly main: string | undefined;
}): void => {
  const { root, head, main } = input;
  write({ root, file: ".git/HEAD", text: `${head}\n` });
  if (main === undefined) fs.rmSync(path.join(root, MAIN), { force: true });
  else write({ root, file: MAIN, text: `${main}\n` });
};

it.effect(
  "refuses a manifest that is malformed, repeats a key, or cannot be read, now or at the base",
  () =>
    Effect.gen(function* () {
      const verdict = yield* inTempRoot((root) => {
        write({ root, file: "src/a.ts", text: "a0" });
        const defects = R.keys(MALFORMED);
        const sha = importCommits(root, {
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
        });
        return exhaustive({
          axes: { defect: defects, where: ["now", "base"] as const },
          prop: ({ defect, where }) =>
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
                checkSpecs({ root, before: undefined })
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
              problemsOf(checkSpecs({ root, before: undefined })),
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

const edit = (n: number): Edit => ({
  file: "src/a.ts",
  find: `a${n};`,
  replace: "x",
});
const FIRST = [edit(0), edit(1), edit(2)];
const BEFORE = { one: FIRST, two: [edit(3)] };
const swapFirst = (change: Partial<Edit>) => ({
  ...BEFORE,
  one: [{ ...edit(0), ...change }, edit(1), edit(2)],
});
const CHANGES = {
  same: [BEFORE, undefined],
  append: [{ ...BEFORE, one: [...FIRST, edit(4)] }, undefined],
  "new suite": [{ zero: [edit(4)], ...BEFORE }, undefined],
  "suite order": [{ two: [edit(3)], one: FIRST }, undefined],
  "delete first": [{ ...BEFORE, one: Arr.drop(FIRST, 1) }, "one breaks[0]"],
  "delete last": [{ ...BEFORE, one: Arr.take(FIRST, 2) }, "one breaks[2]"],
  "swap last": [
    { ...BEFORE, one: [edit(0), edit(2), edit(1)] },
    "one breaks[1]",
  ],
  prepend: [{ ...BEFORE, one: [edit(4), ...FIRST] }, "one breaks[0]"],
  insert: [
    { ...BEFORE, one: [edit(0), edit(4), edit(1), edit(2)] },
    "one breaks[1]",
  ],
  "change find": [swapFirst({ find: "a0" }), "one breaks[0]"],
  "change replace": [swapFirst({ replace: "y" }), "one breaks[0]"],
  "change file": [swapFirst({ file: "src/b.ts" }), "one breaks[0]"],
  "add flag": [swapFirst({ expectCompileError: true }), "one breaks[0]"],
  "move suite": [{ one: [...FIRST, edit(3)], two: [] }, "two breaks[0]"],
  "drop suite": [{ one: FIRST }, "two"],
  "rename suite": [{ one: FIRST, three: [edit(3)] }, "two"],
} satisfies Readonly<
  Record<string, readonly [after: Suites, broken: string | undefined]>
>;
type Change = keyof typeof CHANGES;
const HISTORIES = {
  branch: { head: "after", main: "base" },
  uncommitted: { head: "base", main: "base" },
  "uncommitted on a branch": { head: "again", main: "base" },
  pushed: { head: "after", main: "after" },
  "pushed twice": { head: "later", main: "after", compared: false },
  "pushed twice with BASE": { head: "later", main: "later", before: "base" },
  "BASE only": { head: "after", before: "base" },
  "behind main": { head: "after", main: "side" },
  "no ref": { head: "after", compared: false },
  "no git": { compared: false },
} satisfies Readonly<
  Record<
    string,
    {
      readonly head?: string;
      readonly main?: string;
      readonly before?: string;
      readonly compared?: false;
    }
  >
>;
type History = keyof typeof HISTORIES;

const writeSpecs = (root: string, suites: Suites): void => {
  write({ root, file: "specs.json", text: specsText(suites) });
};
const seed = (root: string): void => {
  const text = "a0;a1;a2;a3;a4;";
  write({ root, file: "src/a.ts", text });
  write({ root, file: "src/b.ts", text });
};
const commitsOf = (changes: ReadonlyArray<Change>) => ({
  root: { specs: specsText({}) },
  base: { parent: "root", specs: specsText(BEFORE) },
  again: { parent: "base" },
  side: { parent: "base", specs: specsText({}) },
  ...R.fromEntries(
    Arr.flatMap(changes, (change): ReadonlyArray<[string, Commit]> => [
      [
        `after ${change}`,
        { parent: "base", specs: specsText(CHANGES[change][0]) },
      ],
      [`later ${change}`, { parent: `after ${change}` }],
    ])
  ),
});

const checkArrival = (input: {
  readonly root: string;
  readonly sha: (name: string) => string;
  readonly change: Change;
  readonly history: History;
}): void => {
  const { root, sha, change, history } = input;
  const [after, broken]: readonly [Suites, string | undefined] =
    CHANGES[change];
  const {
    head,
    main,
    before,
    compared,
  }: {
    readonly head?: string;
    readonly main?: string;
    readonly before?: string;
    readonly compared?: false;
  } = HISTORIES[history];
  const at = (name: string | undefined): string | undefined =>
    name === undefined
      ? undefined
      : sha(name === "after" || name === "later" ? `${name} ${change}` : name);
  const headSha = at(head);
  if (headSha !== undefined) place({ root, head: headSha, main: at(main) });
  writeSpecs(root, after);
  const checked = checkSpecs({ root, before: at(before) });
  const problems = problemsOf(checked);
  if (compared === false || broken === undefined) {
    assert.isTrue(Result.isSuccess(checked), Arr.join(problems, "\n"));
    if (Result.isSuccess(checked))
      assert.strictEqual(
        Str.includes("no base ref")(checked.success),
        main === undefined && before === undefined
      );
    return;
  }
  assert.strictEqual(problems.length, 1, Arr.join(problems, "\n"));
  const [problem = ""] = problems;
  assert.isTrue(Str.startsWith(`${broken}: `)(problem), problem);
  assert.include(problem, sha("base"));
  const [, suite, index] = /^(\w+) breaks\[(\d)\]$/u.exec(broken) ?? [];
  if (suite === undefined || index === undefined) return;
  assert.include(
    problem,
    JSON.stringify(R.fromEntries(R.toEntries(BEFORE))[suite]?.[Number(index)])
  );
  assert.isTrue(
    Str.endsWith(
      `now ${JSON.stringify(after[suite]?.[Number(index)] ?? null)}`
    )(problem),
    problem
  );
};

it.effect(
  "keeps every base suite and its triples as an exact prefix for every way a change can arrive",
  () =>
    Effect.gen(function* () {
      const arrivals = [
        "append",
        "delete last",
        "drop suite",
      ] as const satisfies ReadonlyArray<Change>;
      const verdict = yield* inTempRoot((root) => {
        seed(root);
        const sha = importCommits(root, commitsOf(R.keys(CHANGES)));
        return exhaustive({
          axes: { change: R.keys(CHANGES) },
          prop: ({ change }) =>
            Effect.sync(() => {
              checkArrival({ root, sha, change, history: "branch" });
            }),
        });
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      const arrived = yield* inTempRoot((top) => {
        const root = path.join(top, "repo");
        const bare = path.join(top, "bare");
        seed(root);
        seed(bare);
        const sha = importCommits(root, commitsOf(arrivals));
        return exhaustive({
          axes: { change: arrivals, history: R.keys(HISTORIES) },
          prop: ({ change, history }) =>
            Effect.sync(() => {
              checkArrival({
                root: history === "no git" ? bare : root,
                sha,
                change,
                history,
              });
            }),
        });
      });
      assert.strictEqual(arrived._tag, "Passed", JSON.stringify(arrived));
    }),
  TIMEOUT
);

interface GitCase {
  readonly root: string;
  readonly sha: (name: string) => string;
}
interface GitState {
  readonly accepted: boolean;
  readonly head?: string;
  readonly main?: string;
  readonly before?: string;
  readonly harm?: (input: GitCase) => void;
}
const ZERO = Str.repeat(40)("0");
const dropObject = (root: string, revision: string): void => {
  const sha = Str.trim(git(root, ["rev-parse", revision]));
  fs.rmSync(
    path.join(root, ".git/objects", Str.slice(0, 2)(sha), Str.slice(2)(sha))
  );
};
const setMain =
  (text: string) =>
  ({ root }: GitCase): void => {
    write({ root, file: MAIN, text });
  };
const dropAt =
  (name: string, suffix: string) =>
  ({ root, sha }: GitCase): void => {
    dropObject(root, `${sha(name)}${suffix}`);
  };
const GIT_STATES = {
  intact: { accepted: true },
  "root commit": { accepted: true, head: "base", main: "base" },
  "no manifest at the base": {
    accepted: true,
    head: "added",
    main: "bare",
  },
  "corrupt ref": { accepted: false, harm: setMain("garbage") },
  "zero ref": { accepted: false, harm: setMain(ZERO) },
  "unrelated history": { accepted: false, main: "bare" },
  "unborn HEAD": {
    accepted: false,
    harm: ({ root }) => {
      write({ root, file: ".git/HEAD", text: "ref: refs/heads/apart\n" });
    },
  },
  "lost blob": { accepted: false, harm: dropAt("base", ":specs.json") },
  "lost tree": { accepted: false, harm: dropAt("base", "^{tree}") },
  "lost parent": { accepted: false, main: "next", harm: dropAt("base", "") },
  "replaced blob": {
    accepted: false,
    head: "cut",
    harm: ({ root, sha }) => {
      git(root, [
        "replace",
        `${sha("base")}:specs.json`,
        `${sha("cut")}:specs.json`,
      ]);
    },
  },
  "broken .git": {
    accepted: false,
    harm: ({ root }) => {
      fs.rmSync(path.join(root, ".git/HEAD"));
    },
  },
  "unknown BASE": { accepted: false, before: "gone" },
  "option BASE": { accepted: false, before: "--independent" },
  "zero BASE": { accepted: false, before: ZERO },
  "BASE without main": {
    accepted: false,
    before: "gone",
    harm: ({ root }) => {
      fs.rmSync(path.join(root, MAIN));
    },
  },
  "BASE without git": {
    accepted: false,
    before: "HEAD",
    harm: ({ root }) => {
      fs.rmSync(path.join(root, ".git"), { recursive: true });
    },
  },
} satisfies Readonly<Record<string, GitState>>;

it.effect(
  "refuses when a base ref exists but its manifest cannot be compared",
  () =>
    Effect.gen(function* () {
      const verdict = yield* inTempRoot((top) => {
        const origin = path.join(top, "origin");
        seed(origin);
        const next = specsText({ ...BEFORE, three: [edit(4)] });
        const cut = specsText({ one: FIRST });
        const sha = importCommits(origin, {
          base: { specs: specsText(BEFORE) },
          next: { parent: "base", specs: next },
          cut: { parent: "base", specs: cut },
          bare: {},
          added: { parent: "bare", specs: next },
        });
        return exhaustive({
          axes: { state: R.keys(GIT_STATES) },
          prop: ({ state }) =>
            Effect.sync(() => {
              const {
                accepted,
                head = "next",
                main = "base",
                before,
                harm,
              }: GitState = GIT_STATES[state];
              const root = path.join(top, Str.replaceAll(" ", "-")(state));
              fs.cpSync(origin, root, { recursive: true });
              place({ root, head: sha(head), main: sha(main) });
              write({
                root,
                file: "specs.json",
                text: head === "cut" ? cut : next,
              });
              harm?.({ root, sha });
              const checked = checkSpecs({ root, before });
              assert.strictEqual(
                Result.isSuccess(checked),
                accepted,
                JSON.stringify(checked)
              );
            }),
        });
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const Manifest = S.fromJsonString(
  S.Struct({ guard: S.Struct({ steps: S.Array(S.Unknown) }) })
);
const RUNS = {
  "no base": { base: "", specs: { one: FIRST }, status: 0, text: "3 triples" },
  kept: {
    base: "HEAD",
    specs: BEFORE,
    status: 0,
    text: "4 triples in 2 suites match once; baseline kept",
  },
  dropped: {
    base: "HEAD",
    specs: { one: FIRST },
    status: 1,
    text: "two: the suite at ",
  },
} as const;

it.effect(
  "runs in toolchain guard and exits with the verdict",
  () =>
    Effect.gen(function* () {
      const manifest = yield* S.decodeEffect(Manifest)(
        fs.readFileSync(path.join(ROOT, "toolchain.manifest.json"), "utf8")
      );
      assert.deepInclude(manifest.guard.steps, {
        name: "specs-anchors",
        cmd: "bun",
        args: ["run", SCRIPT],
      });
      const verdict = yield* inTempRoot((root) => {
        seed(root);
        const sha = importCommits(root, {
          base: { specs: specsText(BEFORE) },
        });
        place({ root, head: sha("base"), main: undefined });
        return exhaustive({
          axes: { run: R.keys(RUNS) },
          prop: ({ run }) =>
            Effect.sync(() => {
              const { base, specs, status, text } = RUNS[run];
              writeSpecs(root, specs);
              const child = spawnSync("bun", ["run", SCRIPT, root], {
                cwd: ROOT,
                encoding: "utf8",
                env: { ...process.env, BASE: base },
              });
              assert.strictEqual(
                child.status,
                status,
                child.stdout + child.stderr
              );
              assert.isTrue(
                Str.startsWith(`specs anchors: ${text}`)(child.stdout),
                child.stdout
              );
            }),
        });
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
