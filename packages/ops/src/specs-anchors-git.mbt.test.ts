import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it, vi } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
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
  inTempRoot,
  write,
  problemsOf,
  git,
  type Commit,
  importCommits,
  MAIN,
  place,
  edit,
  FIRST,
  BEFORE,
  writeSpecs,
  seed,
} from "./specs-anchors-harness.fake.ts";
import { checkSpecs } from "./specs-anchors.ts";

const SCRIPT = "packages/ops/src/specs-anchor-guard.ts";
const swapFirst = (change: Partial<Edit>) => ({
  ...BEFORE,
  one: [{ ...edit(0), ...change }, edit(1), edit(2)],
});
const CHANGES = {
  same: [BEFORE, undefined],
  append: [{ ...BEFORE, one: [...FIRST, edit(4)] }, undefined],
  "new suite": [{ zero: [edit(4)], ...BEFORE }, undefined],
  "suite order": [{ two: [edit(3)], one: FIRST }, undefined],
  "delete first": [{ ...BEFORE, one: Arr.drop(FIRST, 1) }, "mbt one breaks[0]"],
  "delete last": [{ ...BEFORE, one: Arr.take(FIRST, 2) }, "mbt one breaks[2]"],
  "swap last": [
    { ...BEFORE, one: [edit(0), edit(2), edit(1)] },
    "mbt one breaks[1]",
  ],
  prepend: [{ ...BEFORE, one: [edit(4), ...FIRST] }, "mbt one breaks[0]"],
  insert: [
    { ...BEFORE, one: [edit(0), edit(4), edit(1), edit(2)] },
    "mbt one breaks[1]",
  ],
  "change find": [swapFirst({ find: "a0" }), "mbt one breaks[0]"],
  "change replace": [swapFirst({ replace: "y" }), "mbt one breaks[0]"],
  "change file": [swapFirst({ file: "src/b.ts" }), "mbt one breaks[0]"],
  "add flag": [swapFirst({ expectCompileError: true }), "mbt one breaks[0]"],
  "name killer": [swapFirst({ killedBy: "gate refuses" }), undefined],
  "rename killer": [
    { ...BEFORE, two: [{ ...edit(3), killedBy: "gate rejects" }] },
    undefined,
  ],
  "remove killer": [{ ...BEFORE, two: [edit(3)] }, undefined],
  "name killer and change replace": [
    swapFirst({ killedBy: "gate refuses", replace: "y" }),
    "mbt one breaks[0]",
  ],
  "move suite": [
    { one: [...FIRST, edit(3)], two: [edit(4)] },
    "mbt two breaks[0]",
  ],
  "drop suite": [{ one: FIRST }, "mbt two"],
  "rename suite": [{ one: FIRST, three: [edit(3)] }, "mbt two"],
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
  writeSpecs({ root, suites: after });
  const checked = checkSpecs({
    root,
    configured: Arr.fromNullishOr(at(before)),
  });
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
  const [, suite, index] = /^mbt (\w+) breaks\[(\d)\]$/u.exec(broken) ?? [];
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
      const arrivals = ["drop suite"] as const satisfies ReadonlyArray<Change>;
      const verdict = yield* inTempRoot((root) => {
        seed(root);
        const sha = importCommits({
          root,
          commits: commitsOf(R.keys(CHANGES)),
        });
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
        const sha = importCommits({ root, commits: commitsOf(arrivals) });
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
  const sha = Str.trim(git({ root, args: ["rev-parse", revision] }));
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
const AMBIENT = {
  GIT_CONFIG_PARAMETERS: "broken",
  GIT_CONFIG_COUNT: "broken",
  GIT_DIR: "/dev/null",
  GIT_COMMON_DIR: "/dev/null",
  GIT_OBJECT_DIRECTORY: "/dev/null",
} as const;
const GIT_STATES = {
  intact: { accepted: true },
  "root commit": { accepted: true, head: "base", main: "base" },
  "no manifest at the base": {
    accepted: true,
    head: "added",
    main: "bare",
  },
  "main added specs after divergence": {
    accepted: false,
    head: "added",
    main: "parallel",
  },
  "push added specs after a bare parent": {
    accepted: false,
    head: "added",
    main: "added",
  },
  "corrupt ref": { accepted: false, harm: setMain("garbage") },
  "zero ref": { accepted: false, harm: setMain(ZERO) },
  "shallow with a visible base": {
    accepted: false,
    harm: ({ root, sha }) =>
      write({ root, file: ".git/shallow", text: `${sha("base")}\n` }),
  },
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
      git({
        root,
        args: [
          "replace",
          `${sha("base")}:specs.json`,
          `${sha("cut")}:specs.json`,
        ],
      });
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
        const sha = importCommits({
          root: origin,
          commits: {
            base: { specs: specsText(BEFORE) },
            next: { parent: "base", specs: next },
            cut: { parent: "base", specs: cut },
            bare: {},
            added: { parent: "bare", specs: next },
            parallel: { parent: "bare", specs: cut },
          },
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
              const checked = checkSpecs({
                root,
                configured: Arr.fromNullishOr(before),
              });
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

it.effect(
  "ignores ambient variables that point git at another configuration or repository",
  () =>
    Effect.gen(function* () {
      const verdict = yield* inTempRoot((root) => {
        seed(root);
        const sha = importCommits({
          root,
          commits: {
            base: { specs: specsText(BEFORE) },
            next: { parent: "base" },
          },
        });
        place({ root, head: sha("next"), main: sha("base") });
        writeSpecs({ root, suites: { one: FIRST } });
        return exhaustive({
          axes: { name: R.keys(AMBIENT) },
          prop: ({ name }) =>
            Effect.acquireUseRelease(
              Effect.sync(() => {
                vi.stubEnv(name, AMBIENT[name]);
              }),
              () =>
                Effect.sync(() => {
                  assert.deepStrictEqual(
                    problemsOf(checkSpecs({ root, configured: [] })),
                    [`mbt two: the suite at ${sha("base")} is gone`]
                  );
                }),
              () =>
                Effect.sync(() => {
                  vi.stubEnv(name, undefined);
                })
            ),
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
  "untracked cover": {
    base: "",
    specs: { one: FIRST },
    status: 1,
    text: "3 triples",
  },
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
    text: "mbt two: the suite at ",
  },
  "dropped before a later push": {
    base: "",
    event: { name: "push", before: "base" },
    specs: { one: FIRST },
    status: 1,
    text: "mbt two: the suite at ",
  },
  "push without a commit": {
    base: "",
    event: { name: "push", before: "HEAD" },
    specs: BEFORE,
    status: 1,
    text: 'cannot read the GitHub event "push": ',
  },
  "event without a name": {
    base: "",
    event: { name: "", before: "base" },
    specs: BEFORE,
    status: 1,
    text: 'cannot read the GitHub event "": ',
  },
} satisfies Readonly<
  Record<
    string,
    {
      readonly base: string;
      readonly event?: { readonly name: string; readonly before: string };
      readonly specs: Suites;
      readonly status: number;
      readonly text: string;
    }
  >
>;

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
        const sha = importCommits({
          root,
          commits: {
            base: { specs: specsText(BEFORE) },
          },
        });
        place({ root, head: sha("base"), main: undefined });
        git({ root, args: ["add", "src/a.ts"] });
        return exhaustive({
          axes: { run: R.keys(RUNS) },
          prop: ({ run }) =>
            Effect.sync(() => {
              const {
                base,
                event,
                specs,
                status,
                text,
              }: {
                readonly base: string;
                readonly event?: {
                  readonly name: string;
                  readonly before: string;
                };
                readonly specs: Suites;
                readonly status: number;
                readonly text: string;
              } = RUNS[run];
              const eventPath = path.join(root, "event.json");
              if (event !== undefined)
                fs.writeFileSync(
                  eventPath,
                  JSON.stringify({
                    before:
                      event.before === "base" ? sha("base") : event.before,
                  })
                );
              writeSpecs({ root, suites: specs });
              if (run === "untracked cover")
                write({
                  root,
                  file: "specs.json",
                  text: Str.replace(
                    specsText(specs),
                    '"covers":["src/a.ts"]',
                    '"covers":["src/b.ts"]'
                  ),
                });
              const child = spawnSync("bun", ["run", SCRIPT, root], {
                cwd: ROOT,
                encoding: "utf8",
                env: {
                  ...process.env,
                  BASE: base,
                  GITHUB_EVENT_NAME: event?.name ?? "",
                  GITHUB_EVENT_PATH: event === undefined ? "" : eventPath,
                },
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
