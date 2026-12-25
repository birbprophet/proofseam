import { execFileSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, vi } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as R from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

for (const name of [
  "BASE",
  "GITHUB_EVENT_NAME",
  "GITHUB_EVENT_PATH",
  "GIT_DIR",
  "GIT_WORK_TREE",
  "GIT_INDEX_FILE",
  "GIT_OBJECT_DIRECTORY",
])
  vi.stubEnv(name, undefined);
vi.stubEnv("GIT_CONFIG_GLOBAL", "/dev/null");
vi.stubEnv("GIT_CONFIG_NOSYSTEM", "1");

export const TIMEOUT = 120_000;
export const ROOT = path.resolve(import.meta.dirname, "../../..");

export interface Edit {
  readonly file: string;
  readonly find: string;
  readonly replace: string;
  readonly expectCompileError?: boolean;
  readonly killedBy?: string;
}
export type Suites = Readonly<Record<string, ReadonlyArray<Edit>>>;

export const specsText = (suites: Suites): string =>
  JSON.stringify({
    mbt: R.map(suites, (breaks) => ({ covers: ["src/a.ts"], breaks })),
  });

export const INVALID_BYTE = "\uE0FF";
const rawOf = (text: string): string =>
  Str.replaceAll(
    Buffer.from(INVALID_BYTE).toString("latin1"),
    "\xFF"
  )(Buffer.from(text).toString("latin1"));

export const inTempRoot = <A, E, R>(
  use: (root: string) => Effect.Effect<A, E, R>
) =>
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
export const withRoot = <A>(use: (root: string) => A) =>
  inTempRoot((root) => Effect.sync(() => use(root)));

export const write = (input: {
  readonly root: string;
  readonly file: string;
  readonly text: string;
}): void => {
  const target = path.join(input.root, input.file);
  fs.mkdirSync(path.dirname(target), { recursive: true });
  fs.writeFileSync(target, rawOf(input.text), "latin1");
};

export const problemsOf = (
  verdict: Result.Result<string, ReadonlyArray<string>>
): ReadonlyArray<string> => (Result.isFailure(verdict) ? verdict.failure : []);

export const git = ({
  root,
  args,
  input = "",
}: {
  readonly root: string;
  readonly args: ReadonlyArray<string>;
  readonly input?: string;
}): string =>
  execFileSync("git", args, {
    cwd: root,
    encoding: "utf8",
    input: Buffer.from(input, "latin1"),
  });

export interface Commit {
  readonly parent?: string;
  readonly specs?: string;
}
export const importCommits = ({
  root,
  commits,
}: {
  readonly root: string;
  readonly commits: Readonly<Record<string, Commit>>;
}): ((name: string) => string) => {
  const names = R.keys(commits);
  const mark = (name: string): number => names.indexOf(name) + 1;
  git({ root, args: ["init", "-q", "--template=", "-b", "main"] });
  git({
    root,
    args: ["fast-import", "--quiet", "--export-marks=marks"],
    input: Arr.join(
      Arr.map(
        R.toEntries(commits),
        ([name, { parent, specs }]) =>
          `commit refs/heads/c${mark(name)}\nmark :${mark(name)}\ncommitter t <t@example.com> 0 +0000\ndata 0\n${
            parent === undefined ? "" : `from :${mark(parent)}\n`
          }${
            specs === undefined
              ? ""
              : `M 100644 inline specs.json\ndata ${rawOf(specs).length}\n${rawOf(specs)}\n`
          }\n`
      ),
      ""
    ),
  });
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
export const MAIN = ".git/refs/remotes/origin/main";
export const place = (input: {
  readonly root: string;
  readonly head: string;
  readonly main: string | undefined;
}): void => {
  const { root, head, main } = input;
  write({ root, file: ".git/HEAD", text: `${head}\n` });
  if (main === undefined) fs.rmSync(path.join(root, MAIN), { force: true });
  else write({ root, file: MAIN, text: `${main}\n` });
};

export const edit = (n: number): Edit => ({
  file: "src/a.ts",
  find: `a${n};`,
  replace: "x",
});
export const FIRST = [edit(0), edit(1), edit(2)];
export const BEFORE = {
  one: FIRST,
  two: [{ ...edit(3), killedBy: "gate refuses" }],
};
export const writeSpecs = ({
  root,
  suites,
}: {
  readonly root: string;
  readonly suites: Suites;
}): void => {
  write({ root, file: "specs.json", text: specsText(suites) });
};
export const seed = (root: string): void => {
  const text = "a0;a1;a2;a3;a4;";
  write({ root, file: "src/a.ts", text });
  write({ root, file: "src/b.ts", text });
};
