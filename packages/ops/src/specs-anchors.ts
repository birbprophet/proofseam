import { spawnSync } from "node:child_process";
import { lstatSync, readFileSync } from "node:fs";
import { join } from "node:path";

import {
  canonicalJson,
  CoverageManifest,
  MutationBreak,
  parseStrictJson,
  sha256Digest,
} from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as R from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { type Manifest, specsAnchorsAuditOps } from "./specs-anchors-audit.ts";
import {
  APPROVED_RETIREMENTS,
  type Retirement,
  type RetirementRange,
} from "./specs-anchors-retirements.ts";
import type { Reference } from "./specs-anchors-tests.ts";

export type { Retirement } from "./specs-anchors-retirements.ts";

const encodeJson = S.encodeSync(S.fromJsonString(S.Unknown));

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

const Twin = S.Struct({ path: RepoFile, test: S.NonEmptyString });
const decodeTwin = S.decodeUnknownResult(Twin, strict);
const parseSuites = (input: {
  readonly bytes: Buffer;
  readonly origin: string;
}) =>
  Result.gen(function* () {
    const {
      specs = {},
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
    const decoded = yield* Result.all(
      R.map(R.fromEntries(suites), (breaks, suite) =>
        Result.all(
          Arr.map(breaks, (edit, index) =>
            Result.mapError(
              decodeBreak(edit),
              ({ message }) =>
                `${place(suite, index)}: ${message}: ${encodeJson(edit)}`
            )
          )
        )
      )
    );
    const configs = Arr.flatMap([mbt, proofs, security], (section) =>
      Arr.flatMap(R.toEntries(section), ([file, entry]) =>
        entry.config === undefined ? [] : [{ file, config: entry.config }]
      )
    );
    return { suites: decoded, specs, configs };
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
      const triple = `${String(file.length)}:${file},${String(find.length)}:${find},${String(replace.length)}:${replace}`;
      const earlier = seen.get(triple);
      if (earlier === undefined) seen.set(triple, here);
      const problem = anchorProblem({ edit, source });
      if (problem === undefined && earlier === undefined) return [];
      const shown = encodeJson({ file, find, replace });
      return [
        ...(problem === undefined ? [] : [`${here}: ${problem}: ${shown}`]),
        ...(earlier === undefined
          ? []
          : [`${here}: duplicates ${earlier}: ${shown}`]),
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
    const index = Option.getOrElse(
      Arr.findFirstIndex(breaks, (edit, i) => !sameBreak(edit, kept[i])),
      () => -1
    );
    return index < 0
      ? []
      : [
          `${place(suite, index)}: the triple at ${input.commit} was changed, moved, or deleted: ${encodeJson(breaks[index])}, now ${encodeJson(kept[index] ?? null)}`,
        ];
  });

const breaksDigest = (breaks: ReadonlyArray<MutationBreak>): string =>
  sha256Digest(
    canonicalJson(
      Arr.map(
        breaks,
        ({ file, find, replace, expectCompileError = false }) => ({
          file,
          find,
          replace,
          expectCompileError,
        })
      )
    )
  );

const rangesOf = (pin: Retirement): ReadonlyArray<RetirementRange> =>
  "ranges" in pin ? pin.ranges : [{ from: pin.from, to: pin.to }];

const validRanges = (
  ranges: ReadonlyArray<RetirementRange>,
  length: number
): boolean =>
  ranges.length > 0 &&
  Arr.every(
    ranges,
    ({ from, to }, index) =>
      Number.isSafeInteger(from) &&
      Number.isSafeInteger(to) &&
      from >= 0 &&
      from < to &&
      to <= length &&
      (index === 0 || (ranges[index - 1]?.to ?? 0) < from)
  );

const retire = (input: {
  readonly base: Suites;
  readonly retirements: ReadonlyArray<Retirement>;
}): Suites =>
  R.fromEntries(
    Arr.flatMap(R.toEntries(input.base), ([name, breaks]) => {
      const approved = Option.getOrUndefined(
        Arr.findFirst(input.retirements, (pin) => {
          if (pin.suite !== name) return false;
          const ranges = rangesOf(pin);
          const end = ranges.at(-1)?.to ?? 0;
          return (
            validRanges(ranges, breaks.length) &&
            breaksDigest(Arr.take(breaks, end)) === pin.digest
          );
        })
      );
      if (approved === undefined) return [[name, breaks] as const];
      const ranges = rangesOf(approved);
      const kept = Arr.filter(
        breaks,
        (_, index) =>
          !Arr.some(ranges, ({ from, to }) => index >= from && index < to)
      );
      return kept.length === 0 ? [] : [[name, kept] as const];
    })
  );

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
    if (
      (yield* gitLine(root, ["rev-parse", "--is-shallow-repository"])) !==
      "false"
    )
      return yield* Result.fail(
        "cannot verify the merge base without full history"
      );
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

export const referencesOf = ({ suites, specs }: Manifest) =>
  Result.gen(function* () {
    const references: Reference[] = Arr.flatMap(
      R.toEntries(suites),
      ([suite, breaks]) =>
        Arr.map(breaks, ({ killedBy }, i) => ({
          at: place(suite, i) + " killedBy",
          file: Str.replace(/^\S+ /u, "")(suite),
          name: killedBy,
        }))
    );
    for (const [model, spec] of R.toEntries(specs)) {
      const ref = spec["twinTestRef"];
      if (ref === undefined) continue;
      const at = `specs ${model} twinTestRef`;
      const { path, test } = yield* Result.mapError(
        decodeTwin(ref),
        ({ message }) => `${at}: ${message}`
      );
      references.push({ file: path, at, name: test });
    }
    return references;
  });

const auditTests = (root: string, manifest: Manifest) =>
  specsAnchorsAuditOps.auditTests({
    root,
    manifest,
    readTarget,
    referencesOf,
  });

interface CheckInput {
  readonly root: string;
  readonly configured: ReadonlyArray<string>;
  readonly retirements?: ReadonlyArray<Retirement>;
}
const check = (
  input: CheckInput,
  audit: (
    root: string,
    manifest: Manifest
  ) => Result.Result<ReadonlyArray<string>, string>
): Result.Result<string, ReadonlyArray<string>> =>
  Result.gen(function* () {
    const { root, retirements = APPROVED_RETIREMENTS } = input;
    const bytes = yield* Result.mapError(
      readTarget({ root, file: SPECS_PATH }),
      (problem) => `${SPECS_PATH}: ${problem}`
    );
    const manifest = yield* parseSuites({
      bytes,
      origin: "in the working tree",
    });
    const { suites } = manifest;
    const refs = yield* baseRefs(input);
    const commits = yield* baseCommits({ root, refs });
    const problems = [...auditAnchors({ root, suites })];
    for (const commit of commits) {
      const baseBytes = yield* specsAt(root, commit);
      if (
        baseBytes === undefined &&
        Arr.contains(refs, MAIN_REF) &&
        (yield* specsAt(root, MAIN_REF)) !== undefined
      )
        return yield* Result.fail(
          `specs.json is missing at ${commit} but present on origin/main. Update the branch from main.`
        );
      if (baseBytes === undefined || baseBytes.equals(bytes)) continue;
      const { suites: base } = yield* parseSuites({
        bytes: baseBytes,
        origin: `at ${commit}`,
      });
      problems.push(
        ...auditBaseline({
          suites,
          base: retire({ base, retirements }),
          commit,
        })
      );
    }
    if (problems.length === 0) problems.push(...(yield* audit(root, manifest)));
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

export const checkAnchors = (input: CheckInput) =>
  check(input, () => Result.succeed([]));
export const checkSpecs = (input: CheckInput) => check(input, auditTests);
