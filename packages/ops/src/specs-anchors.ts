import { spawnSync } from "node:child_process";
import { lstatSync, readFileSync } from "node:fs";
import { join } from "node:path";

import {
  canonicalJson,
  CoverageManifest,
  MutationBreak,
  parseStrictJson,
  parseWorkflowYaml,
  sha256Digest,
} from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as R from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  referenceProblems,
  Test,
  type Reference,
} from "./specs-anchors-tests.ts";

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

interface RetirementRange {
  readonly from: number;
  readonly to: number;
}
export type Retirement =
  | {
      readonly suite: string;
      readonly from: number;
      readonly to: number;
      readonly digest: string;
    }
  | {
      readonly suite: string;
      readonly ranges: ReadonlyArray<RetirementRange>;
      readonly digest: string;
    };
const APPROVED_RETIREMENTS: ReadonlyArray<Retirement> = [
  {
    suite: "mbt packages/ops/src/contract-lock-self.mbt.test.ts",
    from: 25,
    to: 28,
    digest:
      "sha256:c47c518076505e29286a1c9e4cb4b51424bd434435e1969f5a42f5daa5d024be",
  },
  {
    suite: "mbt packages/ops/src/specs-anchors.mbt.test.ts",
    from: 39,
    to: 46,
    digest:
      "sha256:4eeda6b1bab2be97791dd23c93ac23fec93654db516abab13bc42c17ef3a6ebf",
  },
  {
    suite: "mbt packages/ops/src/kcheck-gate.mbt.test.ts",
    from: 0,
    to: 24,
    digest:
      "sha256:f6f927abb349f6c98239d13f5413f5b6d04a207699ef885b32b2a9842f1287d2",
  },
  {
    suite: "mbt packages/core/src/realize/counterexample-replay.mbt.test.ts",
    from: 0,
    to: 6,
    digest:
      "sha256:16d4bd4858287a08433d7e9691a86e36a25da2feb5681539167d254b1e64e577",
  },
  {
    suite: "mbt packages/core/src/witness/transcript-binding.mbt.test.ts",
    from: 0,
    to: 6,
    digest:
      "sha256:972227f4f32b5e2950fdcaf1c22af4316c1c94e7911505f15b99b3016fd0c296",
  },
  {
    suite: "mbt packages/core/src/verifier/zygote-staging.mbt.test.ts",
    from: 0,
    to: 5,
    digest:
      "sha256:74ca8cdfb0bb9c9d14c66a1962a5df671400efa6479911c2b8ad602806c7414f",
  },
  {
    suite: "mbt packages/core/src/verifier/lean-ts-conformance.mbt.test.ts",
    from: 4,
    to: 6,
    digest:
      "sha256:84385acdff8d1c1331a6b13758bdafe8d441ffa57a50f0c59cecfaf30e094a88",
  },
  {
    suite: "mbt packages/core/src/realize/proc-staging.mbt.test.ts",
    from: 10,
    to: 11,
    digest:
      "sha256:05167a5dc6ae60b8df55704ce9fd56c3bfdf0a378f0505e787ea7071546eab4f",
  },
  {
    suite: "mbt packages/cli/src/check-math-paths.mbt.test.ts",
    from: 7,
    to: 9,
    digest:
      "sha256:bfcacd175be11c5b5989b74b26200d4fae87e181063aa180e5adec8f66c5e95f",
  },
  {
    suite: "mbt packages/ops/src/kcheck-realize-2.mbt.test.ts",
    from: 5,
    to: 6,
    digest:
      "sha256:515d98a1ccb0ab79217ed2ee652bc3f47041d44346eea9e7271c7a8885cde674",
  },
  {
    suite: "mbt packages/ops/src/kcheck-realize-3.mbt.test.ts",
    from: 9,
    to: 10,
    digest:
      "sha256:39945df1698cdb8f025de9fd3500b95a6afa9551090f82fb1e5da3ea1fd07a62",
  },
  {
    suite: "mbt packages/ops/src/kcheck-realize-4.mbt.test.ts",
    from: 9,
    to: 10,
    digest:
      "sha256:bfb62558b88b7a9fdbc1fd6e2453ffe262b39db865b04957a40f46b7212e9c7f",
  },
  {
    suite: "mbt packages/ops/src/kcheck-realize-5.mbt.test.ts",
    from: 5,
    to: 6,
    digest:
      "sha256:94d77fd98da6393f644a9cb1adaedeb6ffedf24bb2580ab389a6704dc644ea79",
  },
  {
    suite: "mbt packages/ops/src/kcheck-realize-6.mbt.test.ts",
    from: 5,
    to: 6,
    digest:
      "sha256:10e20ff9691a1a33bc33b16906995f88e371bdffbfbf36996b9f273037c5583e",
  },
  {
    suite: "mbt packages/ops/src/driver-catch-guard-3.mbt.test.ts",
    from: 21,
    to: 22,
    digest:
      "sha256:aab36c7d3d5760f3fb131ed7ad4c70f02e57bca6a0f5b78b97a9b9205fe555a8",
  },
  {
    suite: "mbt packages/ops/src/driver-catch-guard-2.mbt.test.ts",
    ranges: [
      { from: 0, to: 1 },
      { from: 15, to: 19 },
    ],
    digest:
      "sha256:c3a072e3540744761660586a9ffc50d9f88670a7c5ec65f45c60037dee8b70bb",
  },
  {
    suite: "mbt packages/ops/src/driver-catch-guard-4.mbt.test.ts",
    ranges: [
      { from: 16, to: 17 },
      { from: 21, to: 22 },
    ],
    digest:
      "sha256:b9e48ba4708bf9cd1071ea44ffee37956283dcee078380cc37c9b86a8d898947",
  },
  {
    suite: "mbt packages/ops/src/eager-import-guard.mbt.test.ts",
    from: 52,
    to: 53,
    digest:
      "sha256:bb3a8fcffe16c9eda4910152057dc8676dbc04292a67c48ec3106f0485c3ecce",
  },
  {
    suite: "mbt packages/core/src/verifier/meta-compare-2.mbt.test.ts",
    from: 1,
    to: 3,
    digest:
      "sha256:a41b4a309a0ccb45e40ffe67268dc03de9732d62d4f0ad67c62357f84e9ed4d9",
  },
  {
    suite: "mbt packages/cli/src/policy-check-integration.mbt.test.ts",
    from: 1,
    to: 2,
    digest:
      "sha256:31b21713df0bdaa7845198b5da5ea84092b98807bc9da93866585a6f6df4e8c9",
  },
  {
    suite:
      "mbt packages/core/src/verifier/kcheck-conformance-mutants.mbt.test.ts",
    from: 5,
    to: 10,
    digest:
      "sha256:6312633994507734b6ff3aa279ca014f80101af345b2aae56f7421db995baa1e",
  },
  {
    suite: "mbt packages/core/src/verifier/choice-target.mbt.test.ts",
    from: 2,
    to: 4,
    digest:
      "sha256:4ff7eed033af35d2854e25c7f55f2a194f7d99d2d9813c03c956e6d9f5336ef7",
  },
  {
    suite: "mbt packages/core/src/verifier/axiom-closure.mbt.test.ts",
    from: 2,
    to: 4,
    digest:
      "sha256:00034756f1eb545acc86451bfca689af6217626e13c6d5ed66a3248ba72947fa",
  },
  {
    suite: "mbt packages/core/src/verifier/olean-reuse.mbt.test.ts",
    from: 2,
    to: 3,
    digest:
      "sha256:d3ed81b763be54b224c882ba40c1f606002522292646e5c8fa7faf17d8b6981e",
  },
  {
    suite: "mbt packages/core/src/verifier/choice-spec.mbt.test.ts",
    from: 2,
    to: 4,
    digest:
      "sha256:db548c43fd05e9bb65b74c3c0f615c1d1991adca12149cf397ddd139311deda7",
  },
  {
    suite: "mbt packages/core/src/verifier/statement-closure.mbt.test.ts",
    from: 2,
    to: 4,
    digest:
      "sha256:33e92b1d27b3fd0027f69552fee4c403404ead0295e0a2e6c35fc8795bc77af7",
  },
  {
    suite: "mbt packages/cli/src/verify-refusal-3.mbt.test.ts",
    from: 1,
    to: 2,
    digest:
      "sha256:ea55572f3c20ad547cc6c4ac8efc5b05e15b05d52cb58526f66e3add4f197206",
  },
  {
    suite: "mbt packages/core/src/verifier/meta-compare.mbt.test.ts",
    from: 2,
    to: 3,
    digest:
      "sha256:ccc5caf513d9439b9e9747a7466e07c78ab5e84a806c27bbaeb03699036818f4",
  },
  {
    suite: "mbt packages/core/src/verifier/meta-provenance.mbt.test.ts",
    from: 1,
    to: 2,
    digest:
      "sha256:9b1854a796ff604b28612f6a0c6f2b53e1af3df36d2684caeef58ca240b2d878",
  },
  {
    suite: "mbt packages/core/src/witness/zero-magic-constant.mbt.test.ts",
    from: 79,
    to: 157,
    digest:
      "sha256:80a1da3728455e8173841f9cae329f60c6ef3f85c2e5c328d10d90ad6e269324",
  },
  {
    suite: "mbt packages/ops/src/specs-anchors.mbt.test.ts",
    from: 22,
    to: 43,
    digest:
      "sha256:efc7397d34af0a43a23be52fa1b8e406164d1ca58bd7250ce9a3950fdc372566",
  },
  {
    suite:
      "mbt packages/core/src/contract/reconciliation-convergence-seam.mbt.test.ts",
    from: 33,
    to: 65,
    digest:
      "sha256:eefd2e768cef6b037e1a99c933c267067ccaa4b79feecdae55bcdf283d2d35f5",
  },
  {
    suite: "mbt packages/cli/src/base-statements.mbt.test.ts",
    from: 1,
    to: 2,
    digest:
      "sha256:5d06f8433fbc125c8d947fecc650c2247942f7f1b50f0a277ef7741f84177d16",
  },
  {
    suite: "mbt packages/core/src/verifier/olean-boundary.mbt.test.ts",
    from: 2,
    to: 4,
    digest:
      "sha256:740582d4e66844c1a11724b5a0951a536d8e80f7b1a3693c46632c534f9cb7e6",
  },
  {
    suite: "mbt packages/core/src/witness/zero-magic-constant.mbt.test.ts",
    from: 40,
    to: 79,
    digest:
      "sha256:f010625d1a1febd0ac078518996f63a90754fe732a6c197203927c23f721a6c3",
  },
  {
    suite:
      "mbt packages/core/src/verifier/kcheck-conformance-2-mutants.mbt.test.ts",
    from: 3,
    to: 5,
    digest:
      "sha256:871caa866d72eb45265686126c6658fa8e38bfb16ece86534180c7f91e667c93",
  },
  {
    suite: "mbt packages/core/src/verifier/choice-spec-2.mbt.test.ts",
    from: 1,
    to: 3,
    digest:
      "sha256:451747199c20540ee9e3622ff2fe1c585bf759f3a2a82f1fe133f4ff526b9583",
  },
  {
    suite: "mbt packages/core/src/witness/obligation-tautology-2.mbt.test.ts",
    from: 40,
    to: 79,
    digest:
      "sha256:684623209feba567fc34f58e9ad1c2344b6bfce5eff53c898edd2ebc00a5a0c8",
  },
  {
    suite:
      "mbt packages/core/src/verifier/kcheck-conformance-mutants.mbt.test.ts",
    from: 3,
    to: 5,
    digest:
      "sha256:30d32e937e960d770ad5d2a9dec2c3ba8917684a2089f94b833011db4d8895ac",
  },
  {
    suite:
      "mbt packages/core/src/verifier/kcheck-conformance-2-mutants.mbt.test.ts",
    from: 2,
    to: 3,
    digest:
      "sha256:4ffbf28af9b2bd67c9553487358bc35b2011575fb207233d16fb1a9a2e24c335",
  },
  {
    suite: "mbt packages/core/src/verifier/decidable-audit.mbt.test.ts",
    from: 2,
    to: 3,
    digest:
      "sha256:08cd470353a0583ca31cb878c50e8d74ce870e30bd6a2846902c53901406b628",
  },
  {
    suite: "mbt packages/core/src/verifier/kcheck-session-mutants.mbt.test.ts",
    from: 8,
    to: 16,
    digest:
      "sha256:3d792dcfa435394f518aa4753d25a1418ade90cd58a69df0971788efe6de8bfb",
  },
  {
    suite: "mbt packages/core/src/contract/shell-scan.mbt.test.ts",
    from: 43,
    to: 85,
    digest:
      "sha256:ee6f89de916d53cba55edb27f508e4797fe45c468c6240cacbb9d3f55e45041b",
  },
  {
    suite: "mbt packages/core/src/verifier/statement-closure-2.mbt.test.ts",
    from: 1,
    to: 2,
    digest:
      "sha256:cea0f9a229f306f04f1d56784e4f3bc191c225079adc01fdc1458ecc6b8d042d",
  },
  {
    suite:
      "mbt packages/core/src/contract/adversarial-seam-harness.mbt.test.ts",
    from: 42,
    to: 84,
    digest:
      "sha256:644525eab792370256104ad76e30ca23b84c7256879f08be7e51ba7566f0b969",
  },
  {
    suite: "mbt packages/core/src/verifier/axiom-closure-2.mbt.test.ts",
    from: 2,
    to: 3,
    digest:
      "sha256:e780005f592a00b4b88f1f08deb4fa7a93ddb49dfb3081f0d644cd56073c13e3",
  },
  {
    suite: "mbt packages/core/src/verifier/anti-theater-mint-2.mbt.test.ts",
    from: 1,
    to: 2,
    digest:
      "sha256:f10a28b45527baa2d41387e98ebf4524174e2b6eff9639783d4c34d07a7f0d67",
  },
  {
    suite: "mbt packages/core/src/verifier/decidable-audit.mbt.test.ts",
    from: 1,
    to: 2,
    digest:
      "sha256:1f36dea064249d5eb916653cc881f68cb4b591aaa95b9289915506f9a23a0640",
  },
  {
    suite: "mbt packages/core/src/verifier/meta-compare.mbt.test.ts",
    from: 1,
    to: 2,
    digest:
      "sha256:2321a9aff82d9a4853a5095267be5ac39b1c8bc3ce8436cd92c3f4b2c1d43812",
  },
  {
    suite: "mbt packages/core/src/verifier/module-graph.mbt.test.ts",
    from: 2,
    to: 3,
    digest:
      "sha256:10fe2ea6f50da5b3d7d5b44cd0b3cdfe50edab1f65e1801bc91e08fa18a2777d",
  },
  {
    suite: "mbt packages/core/src/verifier/kcheck-arena-mutants.mbt.test.ts",
    from: 5,
    to: 10,
    digest:
      "sha256:5dee902dfee000d5ba6320c931516fc9c6cfbe4a41984ce7279105f21b81747c",
  },
  {
    suite:
      "mbt packages/core/src/verifier/kcheck-conformance-mutants.mbt.test.ts",
    from: 2,
    to: 3,
    digest:
      "sha256:a9546266b8f25928f323bfc7c49a37bb715be2cc013f953cdf36f93e274b99e4",
  },
  {
    suite: "mbt packages/ops/src/dogfood-statements.mbt.test.ts",
    from: 0,
    to: 31,
    digest:
      "sha256:51f011923feccd3b17201f2b96bf052c2357ce4c0aacac57098a5573190188c1",
  },
  {
    suite: "mbt packages/ops/src/dogfood-statements-2.mbt.test.ts",
    from: 0,
    to: 1,
    digest:
      "sha256:6a863a2283bd46a377b0cd6f8a4ebd876ccde7bbf50aa208c1b86bc76cae61c8",
  },
  {
    suite: "mbt packages/core/src/contract/seam-manifest-ratchet.mbt.test.ts",
    from: 0,
    to: 208,
    digest:
      "sha256:a2728cc070a2a9672558036b88882b05f7c09d108e4df33aa0bcd3f9bb8a8f41",
  },
  {
    suite: "mbt packages/cli/src/seam-manifest-gate.mbt.test.ts",
    from: 0,
    to: 10,
    digest:
      "sha256:2ffeab89f6bc315126e288079df2527ec98c912f390a1c9658d8c44ee5d8621f",
  },
  {
    suite: "mbt packages/cli/src/planted-fault-gate.mbt.test.ts",
    from: 6,
    to: 10,
    digest:
      "sha256:c2b379cdbd8b5a7bcffb5959c39fe625e3e89f895248698912fea2667ad6e875",
  },
  {
    suite: "mbt packages/cli/src/check-declared-checks.mbt.test.ts",
    from: 1,
    to: 2,
    digest:
      "sha256:706a076cbc214cec9ec01440969a33ad21dfd03543a3837a4504debbc5e07a49",
  },
  {
    suite: "mbt packages/cli/src/strict-zero.mbt.test.ts",
    from: 16,
    to: 17,
    digest:
      "sha256:58857c37ef5b2c7064ac3aa25fdbe0f353be32c0daa8d52c59070efe844b02d3",
  },
  {
    suite:
      "mbt packages/core/src/contract/adversarial-seam-harness.mbt.test.ts",
    from: 27,
    to: 30,
    digest:
      "sha256:c552f12dc1050ec3ceb4c9b4a214db8a410889b2b812309a1bf479606b6cc4c0",
  },
  {
    suite: "mbt packages/core/src/contract/targeted-mutation.mbt.test.ts",
    from: 1,
    to: 2,
    digest:
      "sha256:ac5bab1dc4dd9941a3c1dacae2ee73cefb9df62ad77cdda3e45ac7e7c26a37af",
  },
];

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
const requiredProjects = (root: string) =>
  Result.gen(function* () {
    const bytes = yield* readTarget({ root, file: workflow });
    const yaml = yield* Result.mapError(
      parseWorkflowYaml(bytes.toString("utf8")),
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
interface Collection {
  readonly files: ReadonlyArray<string>;
  readonly configs: ReadonlyArray<{
    readonly file: string;
    readonly config: string;
  }>;
  readonly twins: ReadonlyArray<string>;
  readonly projects: ReadonlyArray<string>;
}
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

interface Manifest {
  readonly configs?: Collection["configs"];
  readonly suites: Suites;
  readonly specs: NonNullable<CoverageManifest["specs"]>;
}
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
  Result.gen(function* () {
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
            requiredProjects(root),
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
