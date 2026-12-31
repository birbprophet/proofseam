import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import { casesOf, it } from "../../core/src/split-suite.fake.ts";
import * as LeanServices from "../../core/src/verifier/lean-services.fake.ts";
import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import {
  runCli,
  VerifyAssayReport,
  VerifyImmutabilityRefusal,
  VerifyRefusal,
} from "./index.ts";

const TIMEOUT = 180_000;
const ZERO = `sha256:${Str.repeat(64)("0")}`;
const REFUSALS = [
  { why: "absent module", args: ["Nope"], says: "Nope" },
  { why: "absent module shown", args: ["Nope", "--show"], says: "Nope" },
  {
    why: "absent module under Assay",
    args: ["Nope", "--check-emitters"],
    says: "Nope",
  },
  {
    why: "malformed pin",
    args: ["Fact", "--spec-hash", "sha256:zz"],
    says: "invalid spec hash pin",
  },
  {
    why: "wrong pin",
    args: ["Fact", "--spec-hash", ZERO],
    says: ZERO,
  },
  { why: "empty module", args: ["Empty"], says: "audited 0 theorems" },
] as const;
const REFUSAL_PARTS = ["immutability", "assay-leaky", "assay-fact"] as const;
const KEPT_PARTS = casesOf(REFUSAL_PARTS);
const ASSAY_MODULES = {
  "assay-leaky": "Leaky",
  "assay-fact": "Fact",
} as const satisfies Record<
  Exclude<(typeof REFUSAL_PARTS)[number], "immutability">,
  "Leaky" | "Fact"
>;
const REFUSAL_SUITE_PARTS = {
  "verify-refusal.mbt.test.ts": ["immutability", "assay-leaky", "assay-fact"],
  "verify-refusal-3.mbt.test.ts": ["assay-leaky", "assay-fact"],
  "verify-refusal-4.mbt.test.ts": ["assay-fact"],
} as const satisfies Record<
  string,
  Arr.NonEmptyReadonlyArray<(typeof REFUSAL_PARTS)[number]>
>;

it.live(
  "every verify refusal is one JSON document under --json and text otherwise",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const root = "formal/lean";
        const plantFact = (target: string) => {
          putFile(target)(
            `${root}/lakefile.toml`,
            'name = "demo"\n\n[[lean_lib]]\nname = "Fact"\n'
          );
          putFile(target)(`${root}/Fact.lean`, "theorem fact : 1 = 1 := rfl\n");
          putFile(target)(`${root}/Empty.lean`, "def one : Nat := 1\n");
        };
        plantFact(dir);
        const refusalPairs = Arr.flatMap(REFUSALS, (refusal) =>
          Arr.map([false, true] as const, (json) => ({ refusal, json }))
        );
        const secondKinds = ["none", "good", "bad"] as const;
        const [refusalEntries, rootEntries] = yield* Effect.all(
          [
            Effect.forEach(
              refusalPairs,
              ({ refusal, json }) =>
                Effect.map(
                  runCli([
                    "verify",
                    ...refusal.args,
                    "--project",
                    root,
                    "--cwd",
                    dir,
                    ...(json ? ["--json"] : []),
                  ]),
                  (result) =>
                    [`${refusal.why}:${String(json)}`, result] as const
                ),
              { concurrency: 4 }
            ),
            Effect.forEach(
              secondKinds,
              (second) =>
                withConsumer((rootDir) =>
                  Effect.gen(function* () {
                    plantFact(rootDir);
                    const extra = "proofs/lean";
                    putFile(rootDir)(
                      `${extra}/lakefile.toml`,
                      'name = "more"\n\n[[lean_lib]]\nname = "More"\n'
                    );
                    putFile(rootDir)(
                      `${extra}/More.lean`,
                      second === "bad"
                        ? "theorem more : 1 = 2 := by sorry\n"
                        : "theorem more : 2 = 2 := rfl\n"
                    );
                    putFile(rootDir)(
                      "proofseam.json",
                      JSON.stringify({
                        version: 1,
                        verifier: {
                          leanRoots: second === "none" ? [root] : [root, extra],
                        },
                      })
                    );
                    return [
                      second,
                      yield* runCli(["check", "--cwd", rootDir]),
                    ] as const;
                  })
                ),
              { concurrency: 3 }
            ),
          ],
          { concurrency: 2 }
        );
        const completedRefusals: Array<string> = [];
        const completedRoots: Array<string> = [];
        const refusalMap = new Map(refusalEntries);
        const rootMap = new Map(rootEntries);
        const verdict = yield* exhaustive({
          axes: { refusal: REFUSALS, json: [false, true] },
          prop: ({ refusal, json }) =>
            Effect.gen(function* () {
              const result = refusalMap.get(`${refusal.why}:${String(json)}`);
              assert.isDefined(result, refusal.why);
              assert.strictEqual(result.exitCode, 2, refusal.why);
              if (!json) {
                assert.match(result.output, /^verify: /u, refusal.why);
                assert.include(result.output, refusal.says, refusal.why);
              } else {
                const report = yield* S.decodeEffect(
                  S.fromJsonString(VerifyRefusal)
                )(result.output, { onExcessProperty: "error" });
                assert.strictEqual(report.moduleName, refusal.args[0]);
                assert.include(report.error.message, refusal.says, refusal.why);
              }
              completedRefusals.push(`${refusal.why}:${String(json)}`);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        assert.sameMembers(
          completedRefusals,
          Arr.flatMap(
            [
              "absent module",
              "absent module shown",
              "absent module under Assay",
              "malformed pin",
              "wrong pin",
              "empty module",
            ],
            (why) => [`${why}:false`, `${why}:true`]
          )
        );
        const roots = yield* exhaustive({
          axes: { second: secondKinds },
          prop: ({ second }) =>
            Effect.sync(() => {
              const result = rootMap.get(second);
              assert.isDefined(result, second);
              assert.strictEqual(
                result.exitCode,
                second === "bad" ? 2 : 0,
                result.output
              );
              assert.deepStrictEqual(result.check?.ran, ["verifier"]);
              if (second === "good") {
                const [tier] = result.check?.tiers ?? [];
                assert.include(tier?.summary, "Fact: 1 theorems");
                assert.include(tier?.summary, "More: 1 theorems");
              }
              completedRoots.push(second);
            }),
        });
        assert.strictEqual(roots._tag, "Passed", JSON.stringify(roots));
        assert.sameMembers(completedRoots, ["none", "good", "bad"]);
      })
    ).pipe(Effect.provide(LeanServices.layer)),
  TIMEOUT
);

const DRIFTS = [
  "deleted",
  "missing receipt",
  "missing statements",
  "malformed pin",
] as const;
const Contract = S.fromJsonString(
  S.Struct({
    ok: S.Literal(false),
    error: S.Struct({
      code: S.Literal("refused"),
      message: S.NonEmptyString,
    }),
  })
);

it.live(
  "a refusal that carries a verdict or an Assay report still states ok false and why",
  ({ task }) =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const part = path.basename(task.file.filepath);
        const scheduled = new Map<
          string,
          Arr.NonEmptyReadonlyArray<(typeof REFUSAL_PARTS)[number]>
        >(Rec.toEntries(REFUSAL_SUITE_PARTS)).get(part);
        assert.isDefined(scheduled, part);
        assert.isNotEmpty(scheduled, part);
        assert.deepStrictEqual(KEPT_PARTS, scheduled, part);
        const expectedAssays = Arr.flatMap(scheduled, (key) =>
          key === "immutability" ? [] : [ASSAY_MODULES[key]]
        );
        assert.isNotEmpty(expectedAssays, part);
        const expectImmutability = Arr.contains(scheduled, "immutability");
        let completedImmutability = false;
        const completedAssays = new Set<"Leaky" | "Fact">();
        const put = putFile(dir);
        put(
          "lean/Leaky.lean",
          "def leaky (flag : Bool) : Nat := if flag then 1 else 2\n\ntheorem leaky_pos (flag : Bool) : leaky flag > 0 := by\n  cases flag <;> decide\n"
        );
        put(
          "lean/Fact.lean",
          "theorem fact : 1 = 1 := rfl\n\ntheorem more : 2 = 2 := rfl\n"
        );
        const verifyIn = (
          cwd: string,
          moduleName: string,
          flags: ReadonlyArray<string>
        ) =>
          runCli(["verify", moduleName, "--cwd", cwd, "--json", ...flags]).pipe(
            Effect.result,
            Effect.map((result) => {
              assert(Result.isSuccess(result), JSON.stringify(result));
              return result.success;
            })
          );
        const refused = (output: string, says: string) =>
          Effect.map(S.decodeEffect(Contract)(output), ({ error }) => {
            assert.include(error.message, says);
          });
        const runImmutability = Arr.contains(KEPT_PARTS, "immutability");
        const assayModules = Arr.flatMap(
          [
            ["assay-leaky", "Leaky"],
            ["assay-fact", "Fact"],
          ] as const,
          ([key, mod]) => (Arr.contains(KEPT_PARTS, key) ? [mod] : [])
        );
        const immutability = runImmutability
          ? Effect.gen(function* () {
              const [base, shown] = yield* Effect.all(
                [verifyIn(dir, "Fact", []), verifyIn(dir, "Fact", ["--show"])],
                { concurrency: 2 }
              );
              const [receipt] = yield* S.decodeEffect(
                S.fromJsonString(S.Array(S.Unknown))
              )(base.output);
              const baseJson = JSON.stringify(receipt);
              put("base.json", baseJson);
              put("statements.json", shown.output);
              const keptFlags = [
                "--base-receipt",
                path.join(dir, "base.json"),
                "--base-statements",
                path.join(dir, "statements.json"),
              ];
              return yield* withConsumer((driftDir) =>
                Effect.gen(function* () {
                  const putDrift = putFile(driftDir);
                  putDrift("lean/Fact.lean", "theorem fact : 1 = 1 := rfl\n");
                  putDrift("base.json", baseJson);
                  putDrift("statements.json", shown.output);
                  const dFile = (name: string) => path.join(driftDir, name);
                  const dFlags = [
                    "--base-receipt",
                    dFile("base.json"),
                    "--base-statements",
                    dFile("statements.json"),
                  ];
                  const driftArgs = {
                    deleted: [dFlags, "[theorem-deleted]"] as const,
                    "missing receipt": [
                      ["--base-receipt", dFile("absent.json")],
                      "[missing-receipt]",
                    ] as const,
                    "missing statements": [
                      [
                        "--base-receipt",
                        dFile("base.json"),
                        "--base-statements",
                        dFile("absent.json"),
                      ],
                      "[missing-receipt]",
                    ] as const,
                    "malformed pin": [
                      [...dFlags, "--patch-digest", "bad"],
                      "patch",
                    ] as const,
                  };
                  const [kept, driftEntries] = yield* Effect.all(
                    [
                      verifyIn(dir, "Fact", keptFlags),
                      Effect.forEach(
                        DRIFTS,
                        (drift) =>
                          Effect.map(
                            verifyIn(driftDir, "Fact", driftArgs[drift][0]),
                            (result) =>
                              [drift, result, driftArgs[drift][1]] as const
                          ),
                        { concurrency: 4 }
                      ),
                    ],
                    { concurrency: 2 }
                  );
                  assert.strictEqual(kept.exitCode, 0, kept.output);
                  const driftMap = new Map(
                    Arr.map(
                      driftEntries,
                      ([drift, result, says]) =>
                        [drift, { result, says }] as const
                    )
                  );
                  const completedDrifts: Array<string> = [];
                  const drifts = yield* exhaustive({
                    axes: { drift: DRIFTS },
                    prop: ({ drift }) =>
                      Effect.gen(function* () {
                        const entry = driftMap.get(drift);
                        assert.isDefined(entry, drift);
                        const { result, says } = entry;
                        assert.strictEqual(result.exitCode, 2, drift);
                        yield* refused(result.output, says);
                        const verdict = yield* S.decodeEffect(
                          S.fromJsonString(VerifyImmutabilityRefusal)
                        )(result.output, { onExcessProperty: "error" });
                        assert.isAbove(verdict.violations.length, 0, drift);
                        completedDrifts.push(drift);
                      }),
                  });
                  assert.strictEqual(
                    drifts._tag,
                    "Passed",
                    JSON.stringify(drifts)
                  );
                  assert.sameMembers(completedDrifts, [
                    "deleted",
                    "missing receipt",
                    "missing statements",
                    "malformed pin",
                  ]);
                  completedImmutability = true;
                })
              );
            })
          : Effect.void;
        const assays = Effect.gen(function* () {
          assert.isTrue(Arr.isReadonlyArrayNonEmpty(assayModules), part);
          const assayEntries = yield* Effect.forEach(
            assayModules,
            (moduleName) =>
              Effect.map(
                verifyIn(dir, moduleName, [
                  "--check-emitters",
                  "--assay-samples",
                  "20",
                ]),
                (result) => [moduleName, result] as const
              ),
            { concurrency: 2 }
          );
          const assayMap = new Map(assayEntries);
          const checkAssay = (moduleName: "Leaky" | "Fact") =>
            Effect.gen(function* () {
              const result = assayMap.get(moduleName);
              assert.isDefined(result, moduleName);
              assert.strictEqual(result.exitCode, 2, result.output);
              yield* refused(
                result.output,
                moduleName === "Leaky" ? "leaky=vacuous" : "no eligible"
              );
              const report = yield* S.decodeEffect(
                S.fromJsonString(VerifyAssayReport)
              )(result.output, { onExcessProperty: "error" });
              assert.strictEqual(
                report.assay.length,
                moduleName === "Leaky" ? 1 : 0
              );
              completedAssays.add(moduleName);
            });
          if (assayModules.length === 1) {
            const only = assayModules[0];
            assert.isDefined(only, part);
            yield* checkAssay(only);
          } else {
            const verdict = yield* exhaustive({
              axes: { moduleName: assayModules },
              prop: ({ moduleName }) => checkAssay(moduleName),
            });
            assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          }
        });
        yield* Effect.all([immutability, assays], { concurrency: 2 });
        assert.strictEqual(completedImmutability, expectImmutability, part);
        assert.sameMembers([...completedAssays], expectedAssays, part);
      })
    ).pipe(Effect.provide(LeanServices.layer)),
  TIMEOUT
);
