import { spawnSync } from "node:child_process";
import { join } from "node:path";

import {
  type CoverageManifest,
  MutationBreak,
  parseWorkflowYaml,
} from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as R from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  type Reference,
  referenceProblems,
  Test,
} from "./specs-anchors-tests.ts";

const encodeJson = S.encodeSync(S.fromJsonString(S.Unknown));
const RepoFile = MutationBreak.fields.file;
const decodeStrictUtf8 = (bytes: Buffer): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(bytes);

type Suites = Readonly<Record<string, ReadonlyArray<MutationBreak>>>;

const decodeTests = S.decodeUnknownResult(
  S.fromJsonString(
    S.Struct({
      errors: S.Array(S.String),
      tests: S.Record(RepoFile, S.Array(Test)),
    })
  )
);
const workflow = ".github/workflows/ready.yml";
const readWorkflow = S.decodeUnknownResult(
  S.Struct({
    jobs: S.Record(
      S.String,
      S.Struct({
        needs: S.optionalKey(S.Array(S.String)),
        steps: S.optionalKey(
          S.Array(S.Struct({ run: S.optionalKey(S.String) }))
        ),
      })
    ),
  })
);

interface Collection {
  readonly files: ReadonlyArray<string>;
  readonly configs: ReadonlyArray<{
    readonly file: string;
    readonly config: string;
  }>;
  readonly twins: ReadonlyArray<string>;
  readonly projects: ReadonlyArray<string>;
}

export interface Manifest {
  readonly configs?: Collection["configs"];
  readonly suites: Suites;
  readonly specs: NonNullable<CoverageManifest["specs"]>;
}

const requiredProjects = (input: {
  readonly root: string;
  readonly readTarget: (target: {
    readonly root: string;
    readonly file: string;
  }) => Result.Result<Buffer, string>;
}) =>
  Result.gen(function* () {
    const bytes = yield* input.readTarget({
      root: input.root,
      file: workflow,
    });
    const yaml = yield* Result.mapError(
      parseWorkflowYaml(decodeStrictUtf8(bytes)),
      String
    );
    const { jobs } = yield* Result.mapError(readWorkflow(yaml), String);
    const projects = new Set<string>();
    for (const job of jobs["ready"]?.needs ?? []) {
      for (const { run = "" } of jobs[job]?.steps ?? []) {
        for (const line of Str.split("\n")(run)) {
          const command =
            /^\s*(?:[A-Z_]+="[^"]*"\s+)*vp test run ((?:--project [\w-]+ )*--project [\w-]+)(?: --(?:shard "\$[A-Z_]+"|maxWorkers=\d+|reporter=[\w-]+))*\s*$/u;
          const flags = command.exec(line)?.[1];
          if (flags !== undefined)
            for (const name of Str.split(" --project ")(
              Str.replace(/^--project /u, "")(flags)
            ))
              projects.add(name);
        }
      }
    }
    if (projects.size === 0)
      return yield* Result.fail("cannot determine required Vitest projects");
    return [...projects];
  });

const collect = (root: string, input: Collection) => {
  const run = spawnSync(
    "node",
    [join(import.meta.dirname, "specs-anchors-collect.ts")],
    {
      cwd: root,
      input: encodeJson(input),
      encoding: "utf8",
      timeout: 50_000,
      killSignal: "SIGKILL",
      maxBuffer: 16_777_216,
      env: { ...process.env, FORMAL_MUTANT_PLAN: undefined },
    }
  );
  if (run.status !== 0 && !run.stdout)
    return Result.fail(
      `Vitest could not collect test names: ${String(run.error ?? "")} ${Arr.lastNonEmpty(Str.split("\n")(Str.trim(run.stderr)))}`
    );
  return Result.mapBoth(decodeTests(run.stdout), {
    onSuccess: ({ errors, tests }) => ({
      errors:
        run.status !== 0 && errors.length === 0
          ? [`Vitest collection failed: ${run.stderr}`]
          : errors,
      files: new Map(R.toEntries(tests)),
    }),
    onFailure: ({ message }) => `invalid Vitest collection: ${message}`,
  });
};

export const specsAnchorsAuditOps = {
  auditTests: (input: {
    readonly root: string;
    readonly manifest: Manifest;
    readonly readTarget: (target: {
      readonly root: string;
      readonly file: string;
    }) => Result.Result<Buffer, string>;
    readonly referencesOf: (
      manifest: Manifest
    ) => Result.Result<Array<Reference>, string>;
  }) =>
    Result.gen(function* () {
      const { manifest, readTarget, referencesOf, root } = input;
      const refs = yield* referencesOf(manifest);
      const files = Arr.dedupe(Arr.map(refs, (ref) => ref.file));
      for (const file of files)
        yield* Result.mapError(
          readTarget({ root, file }),
          (problem) => `${file}: ${problem}`
        );
      const twins = Arr.dedupe(
        Arr.map(
          Arr.filter(refs, (ref) => Str.endsWith(" twinTestRef")(ref.at)),
          (ref) => ref.file
        )
      );
      const projects =
        twins.length === 0
          ? []
          : yield* Result.mapError(
              requiredProjects({ root, readTarget }),
              (message) => `${workflow}: ${message}`
            );
      const collected = yield* collect(root, {
        files,
        configs: manifest.configs ?? [],
        twins,
        projects,
      });
      return [
        ...collected.errors,
        ...referenceProblems({ references: refs, files: collected.files }),
      ];
    }),
};
