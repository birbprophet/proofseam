import { spawnSync } from "node:child_process";
import { lstatSync, readFileSync } from "node:fs";
import { join } from "node:path";

import { parseStrictJson } from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as R from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const SPECS_PATH = "specs.json";
const MAIN_REF = "refs/remotes/origin/main";
const REF_MISSING = 2;

const Break = S.Struct({
  file: S.String,
  find: S.String,
  replace: S.String,
  expectCompileError: S.optionalKey(S.Boolean),
});
type Break = typeof Break.Type;
type Suites = Readonly<Record<string, ReadonlyArray<Break>>>;
const decodeSpecs = S.decodeUnknownResult(
  S.Struct({
    mbt: S.Record(S.String, S.Struct({ breaks: S.Array(S.Unknown) })),
  })
);
const decodeBreaks = S.decodeUnknownResult(S.Array(Break), {
  onExcessProperty: "error",
});

const parseSuites = (input: {
  readonly text: string;
  readonly origin: string;
}): Result.Result<Suites, string> =>
  parseStrictJson(input.text).pipe(
    Result.flatMap(decodeSpecs),
    Result.mapError(({ message }) => message),
    Result.flatMap(({ mbt }) =>
      Result.all(
        R.map(mbt, ({ breaks }, suite) =>
          Result.mapError(
            decodeBreaks(breaks),
            ({ message }) => `${suite} breaks: ${message}`
          )
        )
      )
    ),
    Result.mapError(
      (problem) => `cannot read ${SPECS_PATH} ${input.origin}: ${problem}`
    )
  );

const readTarget = (input: {
  readonly root: string;
  readonly file: string;
}): Result.Result<Buffer, string> => {
  const { root, file } = input;
  const segments: ReadonlyArray<string> = Str.split("/")(file);
  if (
    Arr.some(segments, (part) => part === "" || part === "." || part === "..")
  )
    return Result.fail("the path is not a normalized path inside the root");
  const paths: ReadonlyArray<string> = Arr.map(segments, (_, i) =>
    join(root, ...Arr.take(segments, i + 1))
  );
  return Result.try({
    try: () => {
      if (Arr.some(paths, (path) => lstatSync(path).isSymbolicLink()))
        return Result.fail("the path goes through a symbolic link");
      return lstatSync(join(root, file)).isFile()
        ? Result.succeed(readFileSync(join(root, file)))
        : Result.fail("the path is not a regular file");
    },
    catch: () => "the file is missing or unreadable",
  }).pipe(Result.flatMap((read) => read));
};

const lineAt = (source: Buffer, offset: number): number =>
  Str.split("\n")(source.toString("latin1", 0, offset)).length;

const anchorProblem = (input: {
  readonly edit: Break;
  readonly source: Result.Result<Buffer, string>;
}): string | undefined => {
  const { edit, source } = input;
  if (edit.find === "") return "find is empty";
  if (edit.find === edit.replace) return "find and replace are the same";
  if (Result.isFailure(source)) return source.failure;
  const bytes = source.success;
  const needle = Buffer.from(edit.find, "utf8");
  const first = bytes.indexOf(needle);
  if (first < 0) return "find has no match";
  const second = bytes.indexOf(needle, first + 1);
  return second < 0
    ? undefined
    : `find matches more than once, at lines ${lineAt(bytes, first)} and ${lineAt(bytes, second)}`;
};

const place = (suite: string, index: number): string =>
  `${suite} breaks[${index}]`;

const auditAnchors = (input: {
  readonly root: string;
  readonly suites: Suites;
}): ReadonlyArray<string> => {
  const sources = new Map<string, Result.Result<Buffer, string>>();
  const seen = new Map<string, string>();
  return Arr.flatMap(R.toEntries(input.suites), ([suite, breaks]) =>
    Arr.flatMap(breaks, (edit, index) => {
      const { file, find, replace } = edit;
      const source =
        sources.get(file) ?? readTarget({ root: input.root, file });
      sources.set(file, source);
      const here = place(suite, index);
      const triple = JSON.stringify({ file, find, replace });
      const earlier = seen.get(triple);
      if (earlier === undefined) seen.set(triple, here);
      const problem = anchorProblem({ edit, source });
      return [
        ...(problem === undefined ? [] : [`${here}: ${problem}: ${triple}`]),
        ...(earlier === undefined
          ? []
          : [`${here}: duplicates ${earlier}: ${triple}`]),
      ];
    })
  );
};

const sameBreak = (a: Break, b: Break | undefined): boolean =>
  a.file === b?.file &&
  a.find === b.find &&
  a.replace === b.replace &&
  a.expectCompileError === b.expectCompileError;

const auditBaseline = (input: {
  readonly suites: Suites;
  readonly base: Suites;
  readonly commit: string;
}): ReadonlyArray<string> =>
  Arr.flatMap(R.toEntries(input.base), ([suite, breaks]) => {
    const kept = R.has(input.suites, suite) ? input.suites[suite] : undefined;
    if (kept === undefined)
      return [`${suite}: the suite at ${input.commit} is gone`];
    const index = breaks.findIndex((edit, i) => !sameBreak(edit, kept[i]));
    return index < 0
      ? []
      : [
          `${place(suite, index)}: the triple at ${input.commit} was changed, moved, or deleted: ${JSON.stringify(breaks[index])}, now ${JSON.stringify(kept[index] ?? null)}`,
        ];
  });

const runGit = (root: string, args: ReadonlyArray<string>) =>
  spawnSync(
    "git",
    ["--no-replace-objects", "--git-dir", join(root, ".git"), ...args],
    { cwd: root, encoding: "utf8", maxBuffer: 67_108_864 }
  );

const git = (
  root: string,
  args: ReadonlyArray<string>
): Result.Result<string, string> => {
  const run = runGit(root, args);
  return run.status === 0
    ? Result.succeed(run.stdout)
    : Result.fail(
        `git ${Arr.join(args, " ")} failed: ${Str.trim(String(run.stderr))}`
      );
};

const baseRefs = (input: {
  readonly root: string;
  readonly before: string | undefined;
}): Result.Result<ReadonlyArray<string>, string> => {
  const { root, before } = input;
  const configured = before === undefined ? [] : [before];
  const dotGit = lstatSync(join(root, ".git"), { throwIfNoEntry: false });
  if (dotGit === undefined) return Result.succeed(configured);
  const { status, stderr } = runGit(root, ["show-ref", "--exists", MAIN_REF]);
  if (status === REF_MISSING) return Result.succeed(configured);
  return status === 0
    ? Result.succeed([...configured, MAIN_REF])
    : Result.fail(`cannot look up ${MAIN_REF}: ${Str.trim(String(stderr))}`);
};

const baseCommits = (input: {
  readonly root: string;
  readonly refs: ReadonlyArray<string>;
}): Result.Result<ReadonlyArray<string>, string> =>
  Result.gen(function* () {
    const { root, refs } = input;
    if (refs.length === 0) return [];
    const head = Str.trim(yield* git(root, ["rev-parse", "--verify", "HEAD"]));
    const merged = Arr.map(
      yield* Result.all(
        Arr.map(refs, (ref) =>
          git(root, ["merge-base", "--end-of-options", ref, "HEAD"])
        )
      ),
      Str.trim
    );
    if (Arr.some(merged, (commit) => commit !== head))
      return Arr.dedupe(merged);
    const [header] = Str.split("\n\n")(
      yield* git(root, ["cat-file", "commit", head])
    );
    const parent = /^parent ([0-9a-f]+)$/mu.exec(header)?.[1];
    return parent === undefined ? [head] : [head, parent];
  });

const specsAt = (
  root: string,
  commit: string
): Result.Result<string | undefined, string> =>
  Result.flatMap(
    git(root, ["ls-tree", "--name-only", commit, "--", SPECS_PATH]),
    (listed) =>
      listed === ""
        ? Result.succeed(undefined)
        : git(root, ["cat-file", "blob", `${commit}:${SPECS_PATH}`])
  );

export const checkSpecs = (input: {
  readonly root: string;
  readonly before: string | undefined;
}): Result.Result<string, ReadonlyArray<string>> =>
  Result.gen(function* () {
    const { root } = input;
    const text = (yield* Result.mapError(
      readTarget({ root, file: SPECS_PATH }),
      (problem) => `${SPECS_PATH}: ${problem}`
    )).toString("utf8");
    const suites = yield* parseSuites({ text, origin: "in the working tree" });
    const commits = yield* baseCommits({ root, refs: yield* baseRefs(input) });
    const problems = [...auditAnchors({ root, suites })];
    for (const commit of commits) {
      const baseText = yield* specsAt(root, commit);
      if (baseText === undefined || baseText === text) continue;
      const base = yield* parseSuites({
        text: baseText,
        origin: `at ${commit}`,
      });
      problems.push(...auditBaseline({ suites, base, commit }));
    }
    const triples = Arr.flatten(R.values(suites));
    return {
      problems,
      summary: `${triples.length} triples in ${R.size(suites)} suites match once; ${
        commits.length === 0
          ? "no base ref, so the baseline was not compared"
          : `baseline kept from ${Arr.join(commits, ", ")}`
      }`,
    };
  }).pipe(
    Result.mapError((problem): ReadonlyArray<string> => [problem]),
    Result.flatMap(({ problems, summary }) =>
      problems.length === 0 ? Result.succeed(summary) : Result.fail(problems)
    )
  );
