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

import { probeProblem } from "../../core/src/specs-anchors-runner.fake.ts";
import {
  ROOT,
  type Edit,
  type Suites,
  specsText,
  inTempRoot,
  withRoot,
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
import { checkAnchors, checkSpecs } from "./specs-anchors.ts";

const TIMEOUT = 120_000;
const runner = "packages/core/src/specs-anchors-runner.fake.ts";
const copy = (root: string, file: string) =>
  write({ root, file, text: fs.readFileSync(path.join(ROOT, file), "utf8") });
const fixture = (root: string) => {
  fs.symlinkSync(
    path.join(ROOT, "node_modules"),
    path.join(root, "node_modules")
  );
  for (const file of [runner, ".github/workflows/ready.yml"]) copy(root, file);
  write({
    root,
    file: "vite.config.ts",
    text: 'export default {test:{name:"packages",runner:"./packages/core/src/specs-anchors-runner.fake.ts",include:["one","two","three","zero","*.test.ts"]}}',
  });
};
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
  const checked = checkAnchors({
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
              const checked = checkAnchors({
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
                    problemsOf(checkAnchors({ root, configured: [] })),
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
        fixture(root);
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
              const suites = R.map(specs, (edits, file) => {
                write({
                  root,
                  file,
                  text: 'import {it} from "@effect/vitest"; it.effect("oracle",()=>{});',
                });
                return Arr.map(edits, (edit) => ({
                  ...edit,
                  killedBy: "oracle",
                }));
              });
              writeSpecs({ root, suites });
              if (run === "untracked cover")
                write({
                  root,
                  file: "specs.json",
                  text: Str.replace(
                    specsText(suites),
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

const twin = "accepts exactly the legal seam-run traces as trajectory/1";
const cases = {
  runtime: ["target", undefined],
  renamed: ["alias", undefined],
  destructured: ["destructured", undefined],
  helper: ["helper", undefined],
  effect: ["effect", undefined],
  opaque: ["opaque", undefined],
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
        fixture(root);
        const suite = "suite.test.ts";
        const focused = "focus.test.ts";
        const wrapper = "wrapper.test.ts";
        const sibling = "sibling.test.ts";
        const sources = {
          [suite]: `import {it,describe} from "@effect/vitest";
 it("target", ctx => ctx.skip());
 it("alias", renamed => {const context = renamed; context.skip()});
 it("destructured", ({skip: omit}) => omit());
 const forward = ctx => ctx.skip();
 it("helper", value => forward(value));
 it.effect("effect", ctx => ctx.skip());
 it("opaque", forward.bind(null));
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
          [focused]: `import {it} from "@effect/vitest"; it.only("target", () => {});it("other",()=>{});`,
          "shared.ts": `import {it} from "vitest"; it("target", () => {});`,
          "first.test.ts": `import "./shared.ts"`,
          "second.test.ts": `import "./shared.ts"`,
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
            [focused]: {
              covers,
              breaks: [
                { ...edit(20), killedBy: "other" },
                { ...edit(22), killedBy: "target" },
              ],
            },
            "first.test.ts": {
              covers,
              breaks: [{ ...edit(23), killedBy: "target" }],
            },
            "second.test.ts": {
              covers,
              breaks: [{ ...edit(24), killedBy: "target" }],
            },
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
            "runtime.spock": {
              covers,
              twinTestRef: { path: suite, test: "target" },
            },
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
            Arr.makeBy(25, (i) => edit(i).find),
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
        ["focus.test.ts: target:", "Unexpected .only modifier"],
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
                (p) =>
                  Str.startsWith(at)(p) &&
                  (at === "focus.test.ts: target:"
                    ? Str.includes(reason)(p)
                    : Str.endsWith(reason)(p))
              ),
              JSON.stringify(problems)
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "identifies the stalled entry before the collection deadline",
  () =>
    Effect.gen(function* () {
      const stalled = "paused.test.ts";
      const problems = yield* withRoot((root) => {
        fixture(root);
        seed(root);
        write({
          root,
          file: "normal.test.ts",
          text: `import {it} from "vitest"; it("target", () => {})`,
        });
        write({
          root,
          file: stalled,
          text: `setInterval(() => {}, 1000); await new Promise(() => {});`,
        });
        writeSpecs({
          root,
          suites: {
            "normal.test.ts": [{ ...edit(0), killedBy: "target" }],
            [stalled]: [{ ...edit(1), killedBy: "target" }],
          },
        });
        return problemsOf(checkSpecs({ root, configured: [] }));
      });
      assert.lengthOf(problems, 1, JSON.stringify(problems));
      const result = yield* exhaustive({
        axes: { file: [stalled, "normal.test.ts"] },
        prop: ({ file }) =>
          Effect.sync(() => {
            const diagnostic = problems[0] ?? "";
            assert.include(diagnostic, "collection timed out loading");
            assert.strictEqual(
              Str.includes(file)(diagnostic),
              file === stalled,
              diagnostic
            );
          }),
      });
      assert.strictEqual(result._tag, "Passed", JSON.stringify(result));
    }),
  TIMEOUT
);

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
  )(fs.readFileSync(output, "utf8"));
  return {
    status: child.status,
    passed: report.numPassedTests,
    failed: report.numFailedTests,
    message: report.testResults[0]?.message ?? "",
  };
};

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
            text: fs.readFileSync(path.join(ROOT, file), "utf8"),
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
  TIMEOUT
);

const nested = (root: string, dirs: ReadonlyArray<string>) => {
  fixture(root);
  for (const file of ["vite.config.ts", "package.json", "tsconfig.json"])
    copy(root, file);
  for (const dir of dirs) {
    for (const base of ["package.json", "vite.config.ts"])
      copy(root, path.join(dir, base));
    fs.symlinkSync(
      path.join(ROOT, dir, "node_modules"),
      path.join(root, dir, "node_modules")
    );
  }
};

it.effect(
  "requires the runner in suite owners and a required project for every twin",
  () =>
    Effect.gen(function* () {
      const moved = "apps/web/src/trajectory.conformance.test.ts";
      const valid = "packages/core/src/contract/trajectory.conformance.test.ts";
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
        write({ root, file: ".github/workflows/ready.yml", text: "jobs: {}" });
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
  TIMEOUT
);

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
          args: ["add", "*.ts", "*.json", ":!node_modules", ":!*/node_modules"],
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
  TIMEOUT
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
