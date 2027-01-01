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

import { type Manifest, specsAnchorsAuditOps } from "./specs-anchors-audit.ts";
import type { Reference } from "./specs-anchors-tests.ts";

const encodeJson = S.encodeSync(S.fromJsonString(S.Unknown));

const SPECS_PATH = "specs.json";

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
}
const check = (
  input: CheckInput,
  audit: (
    root: string,
    manifest: Manifest
  ) => Result.Result<ReadonlyArray<string>, string>
): Result.Result<string, ReadonlyArray<string>> =>
  Result.gen(function* () {
    const { root } = input;
    const bytes = yield* Result.mapError(
      readTarget({ root, file: SPECS_PATH }),
      (problem) => `${SPECS_PATH}: ${problem}`
    );
    const manifest = yield* parseSuites({
      bytes,
      origin: "in the working tree",
    });
    const { suites } = manifest;
    const problems = [...auditAnchors({ root, suites })];
    if (problems.length === 0) problems.push(...(yield* audit(root, manifest)));
    const triples = Arr.flatten(R.values(suites));
    return {
      problems,
      summary: `${triples.length} triples in ${R.size(suites)} suites match once`,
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
