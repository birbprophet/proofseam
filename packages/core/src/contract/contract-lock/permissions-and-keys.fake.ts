import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";

const PERMISSION_DECLARATIONS = [
  "omitted",
  "null",
  "empty",
  "contentsRead",
  "contentsWrite",
  "readAll",
  "writeAll",
] as const;

type PermissionDeclaration = (typeof PERMISSION_DECLARATIONS)[number];

const DECLARATION_YAML: Readonly<Record<PermissionDeclaration, string>> = {
  omitted: "",
  null: "permissions:\n",
  empty: "permissions: {}\n",
  contentsRead: "permissions: { contents: read }\n",
  contentsWrite: "permissions: { contents: write }\n",
  readAll: "permissions: read-all\n",
  writeAll: "permissions: write-all\n",
};

const JOB_CAPS = ["none", "contentsRead", "allWrite", "uncapped"] as const;

type JobCap = (typeof JOB_CAPS)[number];

const ALL_WRITE: C.PermissionMap = Rec.fromEntries(
  Arr.map(
    C.GITHUB_PERMISSION_SCOPES,
    (scope) => [scope, "write" as const] as const
  )
);

const JOB_CAP_MAPS: Readonly<
  Record<Exclude<JobCap, "uncapped">, C.PermissionMap>
> = {
  none: {},
  contentsRead: { contents: "read" },
  allWrite: ALL_WRITE,
};

const WITHIN_CAP: Readonly<
  Record<JobCap, ReadonlyArray<PermissionDeclaration>>
> = {
  none: ["empty"],
  contentsRead: ["empty", "contentsRead"],
  allWrite: ["empty", "contentsRead", "contentsWrite", "readAll", "writeAll"],
  uncapped: ["empty", "contentsRead", "contentsWrite", "readAll", "writeAll"],
};

const isUndeclared = (declaration: PermissionDeclaration): boolean =>
  declaration === "omitted" || declaration === "null";

const EQUIVALENT_JOB_KEYS = [
  "build:",
  "build :",
  "'build':",
  '"build":',
  '"\\u0062uild":',
  '"buil\\u0064" :',
] as const;

const AMBIGUOUS_JOB_KEYS = [
  '"\\x62uild":',
  '"\\U00000062uild":',
  '"\\142uild":',
  '"\\u62uild":',
  '"\\ud800build":',
  '"\\u0000build":',
  "&a build:",
  "!!str build:",
  "!local build:",
  "*build :",
  "? build:",
  "{ build: }:",
  "build\u00a0:",
] as const;

const CAPPED_JOB_BODY =
  "    runs-on: ubuntu-latest\n    steps:\n      - run: echo ok\n";

const AMBIGUOUS_DOCUMENTS = {
  lineSeparator: (doc: string) => `# note\u2028permissions: write-all\n${doc}`,
  paragraphSeparator: (doc: string) => `# note\u2029name: ci\n${doc}`,
  nextLine: (doc: string) => `# note\u0085name: ci\n${doc}`,
  carriageReturn: (doc: string) => `# note\rname: ci\n${doc}`,
  byteOrderMark: (doc: string) => `\ufeff${doc}`,
  secondDocument: (doc: string) => `name: ci\n---\n${doc}`,
  documentMarkerText: (doc: string) => `--- name\n${doc}`,
  flowAnchorKey: (doc: string) => `env: { &a A: b }\n${doc}`,
  flowTagKey: (doc: string) => `env: { !!str A: b }\n${doc}`,
  flowUnspacedColon: (doc: string) => `env: { A:b }\n${doc}`,
  flowInnerQuote: (doc: string) => `env: { A: it's, B: 'c' }\n${doc}`,
  flowSequencePair: (doc: string) => `env: [A: b]\n${doc}`,
  taggedValue: (doc: string) => `name: !!str ci\n${doc}`,
  nestedPlainMapping: (doc: string) => `name: a: b\n${doc}`,
} as const;

type AmbiguousDocument = keyof typeof AMBIGUOUS_DOCUMENTS;

const AMBIGUOUS_DOCUMENT_NAMES = Rec.keys(
  AMBIGUOUS_DOCUMENTS
) as ReadonlyArray<AmbiguousDocument>;

const SUPPORTED_ESCAPES = '"\\/bfnrtu';

const UNSUPPORTED_ESCAPES = Arr.filter(
  Arr.makeBy(0x7f - 0x20, (i) => String.fromCharCode(0x20 + i)),
  (ch) => !Str.includes(ch)(SUPPORTED_ESCAPES)
);

export const registerPermissionsAndKeysTests = (): void => {
  it.effect(
    "contract-lock bounds effective inherited workflow permissions by the job cap and rejects indeterminate grants",
    () =>
      Effect.gen(function* () {
        const seen = new Set<string>();
        const verdict = yield* checkTape({
          seed: 0xc0a7_14e7,
          runs: 1200,
          gen: (t) => ({
            workflow: t.pick(PERMISSION_DECLARATIONS) ?? "omitted",
            job: t.pick(PERMISSION_DECLARATIONS) ?? "omitted",
            cap: t.pick(JOB_CAPS) ?? "contentsRead",
          }),
          prop: ({ workflow, job, cap }) =>
            Effect.gen(function* () {
              const manifest = yield* Effect.fromResult(
                C.makeContractLockManifest({
                  workflows: [
                    {
                      id: "inherited",
                      path: ".github/workflows/inherited.yml",
                      maxPermissions: ALL_WRITE,
                      ...(cap === "uncapped"
                        ? {}
                        : { jobMaxPermissions: { build: JOB_CAP_MAPS[cap] } }),
                      requireExplicitWorkflowPermissions: false,
                      requireExplicitJobPermissions: false,
                      requirePinnedActionShas: true,
                    },
                  ],
                })
              );
              const jobPermissions =
                job === "omitted" ? "" : `    ${DECLARATION_YAML[job]}`;
              const res = C.evaluateContractLock({
                manifest,
                workflows: {
                  ".github/workflows/inherited.yml": `name: ci
${DECLARATION_YAML[workflow]}jobs:
  build:
    runs-on: ubuntu-latest
${jobPermissions}    steps:
      - run: echo ok
`,
                },
              });
              const inherited = isUndeclared(job);
              const effective = inherited ? workflow : job;
              const source = inherited ? "inherited" : "explicit";
              if (isUndeclared(effective)) {
                seen.add("indeterminate");
                assert.deepStrictEqual(
                  Arr.map(res.violations, (v) => [v.code, v.detail]),
                  [["missing-job-permissions", "job.build"]]
                );
                assert.isFalse(res.accepted);
                return;
              }
              if (Arr.contains(WITHIN_CAP[cap], effective)) {
                seen.add(`${source}:bounded`);
                assert.isTrue(res.accepted, JSON.stringify(res.violations));
                return;
              }
              seen.add(`${source}:exceeds`);
              assert.isFalse(res.accepted);
              assert.isTrue(
                Arr.every(
                  res.violations,
                  (v) =>
                    v.code === "permission-escalation" &&
                    Str.startsWith("job.build:")(v.detail ?? "")
                ),
                JSON.stringify(res.violations)
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.sameMembers(
          [...seen],
          [
            "indeterminate",
            "inherited:bounded",
            "inherited:exceeds",
            "explicit:bounded",
            "explicit:exceeds",
          ]
        );
      }),
    30_000
  );

  it.effect(
    "contract-lock never lets an alternate YAML spelling of a job key escape its permission cap",
    () =>
      Effect.gen(function* () {
        const manifest = yield* Effect.fromResult(
          C.makeContractLockManifest({
            workflows: [
              {
                id: "spelled",
                path: ".github/workflows/spelled.yml",
                maxPermissions: { contents: "write" },
                jobMaxPermissions: { build: { contents: "read" } },
                requireExplicitWorkflowPermissions: false,
                requireExplicitJobPermissions: false,
                requirePinnedActionShas: true,
              },
            ],
          })
        );
        const codesOf = (yaml: string) =>
          Arr.map(
            C.evaluateContractLock({
              manifest,
              workflows: { ".github/workflows/spelled.yml": yaml },
            }).violations,
            (v) => v.code
          );
        const spellingCases = [
          ...Arr.map(EQUIVALENT_JOB_KEYS, (key) => ({
            kind: "equivalent" as const,
            key,
            label: key,
          })),
          ...Arr.map(AMBIGUOUS_JOB_KEYS, (key) => ({
            kind: "ambiguous" as const,
            key,
            label: key,
          })),
          ...Arr.map(UNSUPPORTED_ESCAPES, (ch) => ({
            kind: "escape" as const,
            ch,
            label: `escape:${ch}`,
          })),
          ...Arr.map(AMBIGUOUS_DOCUMENT_NAMES, (name) => ({
            kind: "document" as const,
            name,
            label: name,
          })),
        ];
        assert.strictEqual(spellingCases.length, 119);
        const seen = new Set<string>();
        const baseSeed = 0xc0a7_e5c5;
        const completedPairs = new Set<string>();
        const allVerdict = yield* exhaustive({
          axes: { index: Arr.range(0, spellingCases.length - 1) },
          prop: ({ index }) =>
            Effect.gen(function* () {
              const entry = spellingCases[index];
              assert.isDefined(entry, String(index));
              let completed = 0;
              const verdict = yield* checkTape({
                seed: (baseSeed + index * 13) >>> 0,
                runs: 13,
                gen: (t) => ({
                  at: t.int(0, 5),
                  stepTag: `ok${String(t.int(1, 9999))}`,
                }),
                prop: ({ at: randomAt, stepTag }) =>
                  Effect.sync(() => {
                    const body = Str.replace(
                      "echo ok",
                      `echo ${stepTag}`
                    )(CAPPED_JOB_BODY);
                    if (entry.kind === "equivalent") {
                      assert.deepStrictEqual(
                        codesOf(
                          `permissions:\n  contents: write\njobs:\n  ${entry.key}\n${body}`
                        ),
                        ["permission-escalation"]
                      );
                    } else if (entry.kind === "ambiguous") {
                      assert.deepStrictEqual(
                        codesOf(
                          `permissions:\n  contents: write\njobs:\n  ${entry.key}\n${body}`
                        ),
                        ["workflow-parse-error"]
                      );
                    } else if (entry.kind === "escape") {
                      const at = completed < 6 ? completed : randomAt;
                      const key = `"${Str.slice(0, at)("build")}\\${entry.ch}${Str.slice(at)("build")}":`;
                      assert.deepStrictEqual(
                        codesOf(
                          `permissions:\n  contents: write\njobs:\n  ${key}\n${body}`
                        ),
                        ["workflow-parse-error"]
                      );
                      completedPairs.add(`${entry.ch}:${String(at)}`);
                    } else {
                      const source = AMBIGUOUS_DOCUMENTS[entry.name](
                        `jobs:\n  build:\n    permissions: { contents: read }\n${body}`
                      );
                      assert.deepStrictEqual(codesOf(source), [
                        "workflow-parse-error",
                      ]);
                    }
                    completed += 1;
                    seen.add(entry.label);
                  }),
              });
              assert.strictEqual(
                verdict._tag,
                "Passed",
                JSON.stringify(verdict)
              );
              assert.strictEqual(completed, 13, entry.label);
            }),
        });
        assert.strictEqual(
          allVerdict._tag,
          "Passed",
          JSON.stringify(allVerdict)
        );
        assert.sameMembers(
          [...completedPairs],
          Arr.flatMap(UNSUPPORTED_ESCAPES, (ch) =>
            Arr.map([0, 1, 2, 3, 4, 5], (at) => `${ch}:${String(at)}`)
          )
        );
        assert.sameMembers(
          [...seen],
          [
            ...EQUIVALENT_JOB_KEYS,
            ...AMBIGUOUS_JOB_KEYS,
            ...Arr.map(UNSUPPORTED_ESCAPES, (ch) => `escape:${ch}`),
            ...AMBIGUOUS_DOCUMENT_NAMES,
          ]
        );
      }),
    30_000
  );
};
