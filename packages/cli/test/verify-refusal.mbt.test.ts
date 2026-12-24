import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { runCli, VerifyRefusal } from "../src/index.ts";
import { putFile, withConsumer } from "./consumer-harness.ts";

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
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);
