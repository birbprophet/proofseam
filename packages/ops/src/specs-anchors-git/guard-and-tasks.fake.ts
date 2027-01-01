import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as R from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  BEFORE,
  edit,
  FIRST,
  git,
  importCommits,
  inTempRoot,
  place,
  problemsOf,
  ROOT,
  seed,
  specsText,
  type Suites,
  withRoot,
  write,
  writeSpecs,
} from "../specs-anchors-harness.fake.ts";
import { checkSpecs } from "../specs-anchors.ts";
import { fixture, readUtf8, twin } from "./fixtures.fake.ts";

const SCRIPT = "packages/ops/src/specs-anchor-guard.ts";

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

export const registerGuardAndTaskTests = (): void => {
  it.effect(
    "runs in toolchain guard and exits with the verdict",
    () =>
      Effect.gen(function* () {
        const manifest = yield* S.decodeEffect(Manifest)(
          readUtf8(path.join(ROOT, "toolchain.manifest.json"))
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
    { timeout: 120_000 }
  );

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
    { timeout: 120_000 }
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
    { timeout: 120_000 }
  );
};
