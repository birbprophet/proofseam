import { spawnSync } from "node:child_process";
import { lstatSync, readFileSync } from "node:fs";
import { join } from "node:path";

import {
  CoverageManifest,
  MutationBreak,
  parseStrictJson,
} from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as R from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const SPECS_PATH = "specs.json";
const MAIN_REF = "refs/remotes/origin/main";
const REF_MISSING = 2;

const LOCAL_GIT_ENV =
  /^GIT_(?:CONFIG_(?:COUNT|PARAMETERS|KEY_\d+|VALUE_\d+)|DIR|WORK_TREE|COMMON_DIR|INDEX_FILE|OBJECT_DIRECTORY|ALTERNATE_OBJECT_DIRECTORIES|GRAFT_FILE|SHALLOW_FILE|NAMESPACE)$/u;

const RepoFile = MutationBreak.fields.file;
const strict = { onExcessProperty: "error" } as const;
type Suites = Readonly<Record<string, ReadonlyArray<MutationBreak>>>;
const Positive = S.Int.check(S.isGreaterThanOrEqualTo(1));
const Suite = S.Struct({
  covers: S.NonEmptyArray(RepoFile),
  breaks: S.NonEmptyArray(S.Unknown),
  tests: S.optionalKey(S.NonEmptyArray(S.NonEmptyString)),
  generated: S.optionalKey(S.NonEmptyArray(S.NonEmptyString)),
  config: S.optionalKey(RepoFile),
  kind: S.optionalKey(S.Literals(["every", "z3"])),
  samples: S.optionalKey(Positive),
  timeoutSeconds: S.optionalKey(Positive),
});
const Section = S.Record(RepoFile, Suite);
const decodeManifest = S.decodeUnknownResult(
  S.Struct({
    ...CoverageManifest.fields,
    mbt: Section,
    proofs: S.optionalKey(Section),
    security: S.optionalKey(Section),
  }),
  strict
);
const decodeBreak = S.decodeUnknownResult(MutationBreak, strict);

const decodeText = (bytes: Buffer): Result.Result<string, string> =>
  Result.try({
    try: () =>
      new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes),
    catch: () => "the text is not valid UTF-8",
  });

const parseJson = (bytes: Buffer): Result.Result<S.Json, string> =>
  Result.flatMap(decodeText(bytes), (text) =>
    Result.mapError(parseStrictJson(text), ({ message }) => message)
  );

const place = (suite: string, index: number): string =>
  `${suite} breaks[${index}]`;

const parseSuites = (input: {
  readonly bytes: Buffer;
  readonly origin: string;
}): Result.Result<Suites, string> =>
  Result.gen(function* () {
    const {
      mbt,
      proofs = {},
      security = {},
    } = yield* Result.mapError(
      decodeManifest(yield* parseJson(input.bytes)),
      ({ message }) => message
    );
    const suites = Arr.flatMap(
      R.toEntries({ mbt, proofs, security }),
      ([name, section]) =>
        Arr.map(
          R.toEntries(section),
          ([suite, { breaks }]) => [`${name} ${suite}`, breaks] as const
        )
    );
    return yield* Result.all(
      R.map(R.fromEntries(suites), (breaks, suite) =>
        Result.all(
          Arr.map(breaks, (edit, index) =>
            Result.mapError(
              decodeBreak(edit),
              ({ message }) =>
                `${place(suite, index)}: ${message}: ${JSON.stringify(edit)}`
            )
          )
        )
      )
    );
  }).pipe(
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
  readonly edit: MutationBreak;
  readonly source: Result.Result<Buffer, string>;
}): string | undefined => {
  const { edit, source } = input;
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

const sameBreak = (a: MutationBreak, b: MutationBreak | undefined): boolean =>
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

export type Moves = Readonly<Record<string, string>>;

const quote = (file: string): string => `"${file}"`;

const relocate = (input: {
  readonly root: string;
  readonly base: Suites;
  readonly moves: Moves;
}): Result.Result<Suites, ReadonlyArray<string>> => {
  const { root, base, moves } = input;
  const suiteFile = (suite: string): string =>
    Str.slice(suite.indexOf(" ") + 1)(suite);
  const edits = Arr.flatten(R.values(base));
  const named = new Set([
    ...Arr.map(R.keys(base), suiteFile),
    ...Arr.map(edits, ({ file }) => file),
  ]);
  const quoted = Arr.join(
    Arr.flatMap(edits, ({ find, replace }) => [find, replace]),
    "\n"
  );
  const used = Arr.filter(
    R.toEntries(moves),
    ([from]) => named.has(from) || Str.includes(quote(from))(quoted)
  );
  const targets = Arr.map(used, ([, to]) => to);
  const problems = Arr.flatMap(used, ([from, to], index) => {
    const refuse = (problem: string) => [`move ${from} -> ${to}: ${problem}`];
    if (targets.indexOf(to) !== index)
      return refuse("another file moved there too");
    if (named.has(to)) return refuse("the base already uses the new path");
    if (lstatSync(join(root, from), { throwIfNoEntry: false }) !== undefined)
      return refuse("the old path still exists");
    const target = readTarget({ root, file: to });
    return Result.isFailure(target) ? refuse(target.failure) : [];
  });
  if (problems.length > 0) return Result.fail(problems);
  const moved = new Map(used);
  const rewrite = (text: string): string =>
    Arr.reduce(used, text, (out, [from, to]) =>
      Str.replaceAll(quote(from), quote(to))(out)
    );
  return Result.succeed(
    R.fromEntries(
      Arr.map(R.toEntries(base), ([suite, breaks]) => {
        const file = suiteFile(suite);
        const section = Str.slice(0, suite.length - file.length)(suite);
        return [
          `${section}${moved.get(file) ?? file}`,
          Arr.map(breaks, (edit) => ({
            ...edit,
            file: moved.get(edit.file) ?? edit.file,
            find: rewrite(edit.find),
            replace: rewrite(edit.replace),
          })),
        ] as const;
      })
    )
  );
};

const runGit = (root: string, args: ReadonlyArray<string>) =>
  spawnSync(
    "git",
    ["--no-replace-objects", "--git-dir", join(root, ".git"), ...args],
    {
      cwd: root,
      env: R.filter(process.env, (_, name) => !LOCAL_GIT_ENV.test(name)),
      maxBuffer: 67_108_864,
    }
  );

const git = (
  root: string,
  args: ReadonlyArray<string>
): Result.Result<Buffer, string> => {
  const run = runGit(root, args);
  return run.status === 0
    ? Result.succeed(run.stdout)
    : Result.fail(
        `git ${Arr.join(args, " ")} failed: ${Str.trim(String(run.stderr))}`
      );
};

const gitLine = (
  root: string,
  args: ReadonlyArray<string>
): Result.Result<string, string> =>
  Result.map(git(root, args), (bytes) => Str.trim(bytes.toString("utf8")));

const baseRefs = (input: {
  readonly root: string;
  readonly configured: ReadonlyArray<string>;
}): Result.Result<ReadonlyArray<string>, string> => {
  const { root, configured } = input;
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
    const head = yield* gitLine(root, ["rev-parse", "--verify", "HEAD"]);
    const merged = yield* Result.all(
      Arr.map(refs, (ref) =>
        gitLine(root, ["merge-base", "--end-of-options", ref, "HEAD"])
      )
    );
    if (Arr.some(merged, (commit) => commit !== head))
      return Arr.dedupe(merged);
    const [header] = Str.split("\n\n")(
      yield* gitLine(root, ["cat-file", "commit", head])
    );
    const parent = /^parent ([0-9a-f]+)$/mu.exec(header)?.[1];
    return parent === undefined ? [head] : [head, parent];
  });

const specsAt = (
  root: string,
  commit: string
): Result.Result<Buffer | undefined, string> =>
  Result.flatMap(
    gitLine(root, ["ls-tree", "--name-only", commit, "--", SPECS_PATH]),
    (listed) =>
      listed === ""
        ? Result.succeed(undefined)
        : git(root, ["cat-file", "blob", `${commit}:${SPECS_PATH}`])
  );

const Commit = S.String.check(S.isPattern(/^[0-9a-f]{40}$/u));
const NO_COMMIT = Str.repeat(40)("0");
const PushEvent = S.Struct({ before: Commit });
const PullRequestEvent = S.Struct({
  pull_request: S.Struct({ base: S.Struct({ sha: Commit }) }),
});
const decodePush = S.decodeUnknownResult(PushEvent);
const decodePullRequest = S.decodeUnknownResult(PullRequestEvent);
const decodeOther = S.decodeUnknownResult(S.Record(S.String, S.Json));

const eventBase = (input: {
  readonly name: string;
  readonly payload: S.Json;
}): Result.Result<string, string> => {
  const { name, payload } = input;
  const base = (() => {
    switch (name) {
      case "push":
        return Result.map(decodePush(payload), ({ before }) =>
          before === NO_COMMIT ? "" : before
        );
      case "pull_request":
      case "pull_request_target":
        return Result.map(
          decodePullRequest(payload),
          ({ pull_request }) => pull_request.base.sha
        );
      case "workflow_dispatch":
      case "schedule":
        return Result.map(decodeOther(payload), () => "");
      default:
        return Result.fail({ message: "the event has no known base" });
    }
  })();
  return Result.mapError(base, ({ message }) => message);
};

export const configuredRefs = (input: {
  readonly base: string | undefined;
  readonly eventName: string | undefined;
  readonly eventPath: string | undefined;
}): Result.Result<ReadonlyArray<string>, string> => {
  const { base = "", eventName = "", eventPath = "" } = input;
  if (eventName === "" && eventPath === "")
    return Result.succeed(Arr.filter([base], Str.isNonEmpty));
  return Result.try({
    try: () => readFileSync(eventPath),
    catch: () => "the payload is missing or unreadable",
  }).pipe(
    Result.flatMap(parseJson),
    Result.flatMap((payload) => eventBase({ name: eventName, payload })),
    Result.mapBoth({
      onSuccess: (sha) => Arr.dedupe(Arr.filter([base, sha], Str.isNonEmpty)),
      onFailure: (problem) =>
        `cannot read the GitHub event "${eventName}": ${problem}`,
    })
  );
};

export const checkSpecs = (input: {
  readonly root: string;
  readonly configured: ReadonlyArray<string>;
  readonly moves?: Moves;
}): Result.Result<string, ReadonlyArray<string>> =>
  Result.gen(function* () {
    const { root, moves = {} } = input;
    const bytes = yield* Result.mapError(
      readTarget({ root, file: SPECS_PATH }),
      (problem) => `${SPECS_PATH}: ${problem}`
    );
    const suites = yield* parseSuites({ bytes, origin: "in the working tree" });
    const commits = yield* baseCommits({ root, refs: yield* baseRefs(input) });
    const problems = [...auditAnchors({ root, suites })];
    for (const commit of commits) {
      const baseBytes = yield* specsAt(root, commit);
      if (baseBytes === undefined || baseBytes.equals(bytes)) continue;
      const base = yield* parseSuites({
        bytes: baseBytes,
        origin: `at ${commit}`,
      });
      const relocated = relocate({ root, base, moves });
      problems.push(
        ...(Result.isFailure(relocated)
          ? relocated.failure
          : auditBaseline({ suites, base: relocated.success, commit }))
      );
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
