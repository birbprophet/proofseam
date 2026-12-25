import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Effect from "effect/Effect";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import { it } from "../../core/src/split-suite.fake.ts";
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

it.live(
  "every verify refusal is one JSON document under --json and text otherwise",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const root = "formal/lean";
        putFile(dir)(
          `${root}/lakefile.toml`,
          'name = "demo"\n\n[[lean_lib]]\nname = "Fact"\n'
        );
        putFile(dir)(`${root}/Fact.lean`, "theorem fact : 1 = 1 := rfl\n");
        putFile(dir)(`${root}/Empty.lean`, "def one : Nat := 1\n");
        const verdict = yield* exhaustive({
          axes: { refusal: REFUSALS, json: [false, true] },
          prop: ({ refusal, json }) =>
            Effect.gen(function* () {
              const result = yield* runCli([
                "verify",
                ...refusal.args,
                "--project",
                root,
                "--cwd",
                dir,
                ...(json ? ["--json"] : []),
              ]);
              assert.strictEqual(result.exitCode, 2, refusal.why);
              if (!json) {
                assert.match(result.output, /^verify: /u, refusal.why);
                assert.include(result.output, refusal.says, refusal.why);
                return;
              }
              const report = yield* S.decodeEffect(
                S.fromJsonString(VerifyRefusal)
              )(result.output, { onExcessProperty: "error" });
              assert.strictEqual(report.moduleName, refusal.args[0]);
              assert.include(report.error.message, refusal.says, refusal.why);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const roots = yield* exhaustive({
          axes: { second: ["none", "good", "bad"] as const },
          prop: ({ second }) =>
            Effect.gen(function* () {
              const extra = "proofs/lean";
              putFile(dir)(
                `${extra}/lakefile.toml`,
                'name = "more"\n\n[[lean_lib]]\nname = "More"\n'
              );
              putFile(dir)(
                `${extra}/More.lean`,
                second === "bad"
                  ? "theorem more : 1 = 2 := by sorry\n"
                  : "theorem more : 2 = 2 := rfl\n"
              );
              putFile(dir)(
                "proofseam.json",
                JSON.stringify({
                  version: 1,
                  verifier: {
                    leanRoots: second === "none" ? [root] : [root, extra],
                  },
                })
              );
              const result = yield* runCli(["check", "--cwd", dir]);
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
            }),
        });
        assert.strictEqual(roots._tag, "Passed", JSON.stringify(roots));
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
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const put = putFile(dir);
        const file = (name: string) => path.join(dir, name);
        put(
          "lean/Leaky.lean",
          "def leaky (flag : Bool) : Nat := if flag then 1 else 2\n\ntheorem leaky_pos (flag : Bool) : leaky flag > 0 := by\n  cases flag <;> decide\n"
        );
        put(
          "lean/Fact.lean",
          "theorem fact : 1 = 1 := rfl\n\ntheorem more : 2 = 2 := rfl\n"
        );
        const verify = (moduleName: string, flags: ReadonlyArray<string>) =>
          runCli(["verify", moduleName, "--cwd", dir, "--json", ...flags]);
        const refused = (output: string, says: string) =>
          Effect.map(S.decodeEffect(Contract)(output), ({ error }) => {
            assert.include(error.message, says);
          });
        const base = yield* verify("Fact", []);
        const shown = yield* verify("Fact", ["--show"]);
        const [receipt] = yield* S.decodeEffect(
          S.fromJsonString(S.Array(S.Unknown))
        )(base.output);
        put("base.json", JSON.stringify(receipt));
        put("statements.json", shown.output);
        const flags = [
          "--base-receipt",
          file("base.json"),
          "--base-statements",
          file("statements.json"),
        ];
        const kept = yield* verify("Fact", flags);
        assert.strictEqual(kept.exitCode, 0, kept.output);
        put("lean/Fact.lean", "theorem fact : 1 = 1 := rfl\n");
        const drifts = yield* exhaustive({
          axes: { drift: DRIFTS },
          prop: ({ drift }) =>
            Effect.gen(function* () {
              const [args, says] = {
                deleted: [flags, "[theorem-deleted]"] as const,
                "missing receipt": [
                  ["--base-receipt", file("absent.json")],
                  "[missing-receipt]",
                ] as const,
                "missing statements": [
                  [
                    "--base-receipt",
                    file("base.json"),
                    "--base-statements",
                    file("absent.json"),
                  ],
                  "[missing-receipt]",
                ] as const,
                "malformed pin": [
                  [...flags, "--patch-digest", "bad"],
                  "patch",
                ] as const,
              }[drift];
              const result = yield* verify("Fact", args);
              assert.strictEqual(result.exitCode, 2, drift);
              yield* refused(result.output, says);
              const verdict = yield* S.decodeEffect(
                S.fromJsonString(VerifyImmutabilityRefusal)
              )(result.output, { onExcessProperty: "error" });
              assert.isAbove(verdict.violations.length, 0, drift);
            }),
        });
        assert.strictEqual(drifts._tag, "Passed", JSON.stringify(drifts));
        const assays = yield* exhaustive({
          axes: { moduleName: ["Leaky", "Fact"] as const },
          prop: ({ moduleName }) =>
            Effect.gen(function* () {
              const result = yield* verify(moduleName, [
                "--check-emitters",
                "--assay-samples",
                "20",
              ]);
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
            }),
        });
        assert.strictEqual(assays._tag, "Passed", JSON.stringify(assays));
      })
    ).pipe(Effect.provide(LeanServices.layer)),
  TIMEOUT
);
