import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as S from "effect/Schema";

import * as Cli from "../src/index.ts";

const withTempWorkspace = <A, E, R>(
  prefix: string,
  use: (dir: string) => Effect.Effect<A, E, R>
) =>
  Effect.scoped(
    Effect.gen(function* () {
      const dir = yield* Effect.acquireRelease(
        Effect.sync(() =>
          fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), prefix)))
        ),
        (d) => Effect.sync(() => fs.rmSync(d, { recursive: true, force: true }))
      );
      return yield* use(dir);
    })
  );

const writeFile = (dir: string, rel: string, content: string) => {
  const full = path.join(dir, rel);
  fs.mkdirSync(path.dirname(full), { recursive: true });
  fs.writeFileSync(full, content);
};

it.live(
  "exercises real Lean + real sandbox Assay verify acceptance, refusal, unioned targets, and backward-compatible JSON",
  () =>
    withTempWorkspace("cli-assay-int-", (dir) =>
      Effect.gen(function* () {
        const offsets: Array<number> = [];
        const tapeVerdict = yield* checkTape({
          seed: 0xc11_e001,
          runs: 4,
          gen: (t) => t.int(1, 10),
          prop: (n) =>
            Effect.sync(() => {
              offsets.push(n);
            }),
        });
        assert.strictEqual(
          tapeVerdict._tag,
          "Passed",
          JSON.stringify(tapeVerdict)
        );
        const offset = offsets[0] ?? 1;
        writeFile(
          dir,
          "lean/GoodMod.lean",
          `def goodEmit (x : Nat) : Nat := x + ${offset}

theorem goodEmit_spec (x : Nat) : goodEmit x = x + ${offset} := rfl
`
        );
        writeFile(
          dir,
          "lean/MixedMod.lean",
          `def goodEmit (x : Nat) : Nat := x + ${offset}

def leakyEmit (flag : Bool) : Nat :=
  if flag then 1 else 2

theorem goodEmit_spec (x : Nat) : goodEmit x = x + ${offset} := rfl

theorem leakyEmit_pos (flag : Bool) : leakyEmit flag > 0 := by
  cases flag <;> decide
`
        );

        const defaultRes = yield* Cli.runCli([
          "verify",
          "GoodMod",
          "--cwd",
          dir,
          "--json",
        ]).pipe(Effect.provide(NodeServices.layer));
        assert.strictEqual(defaultRes.exitCode, 0);
        const defaultParsed = yield* S.decodeEffect(
          S.fromJsonString(S.Array(C.VerificationReceipt))
        )(defaultRes.output);
        assert.isTrue(Arr.isArray(defaultParsed));
        assert.strictEqual(defaultParsed.length, 1);
        assert.strictEqual(defaultParsed[0]?.moduleName, "GoodMod");

        const passRes = yield* Cli.runCli([
          "verify",
          "GoodMod",
          "--cwd",
          dir,
          "--check-emitters",
          "--assay-samples",
          "40",
          "--json",
        ]).pipe(Effect.provide(NodeServices.layer));
        assert.strictEqual(passRes.exitCode, 0, passRes.output);
        const passParsed = yield* S.decodeEffect(
          S.fromJsonString(Cli.VerifyAssayReport)
        )(passRes.output);
        assert.isTrue(passParsed.ok);
        assert.deepStrictEqual(passParsed.targets, ["goodEmit"]);
        assert.strictEqual(passParsed.assay.length, 1);
        assert.strictEqual(passParsed.assay[0]?.verdict, "sound");

        const failRes = yield* Cli.runCli([
          "verify",
          "MixedMod",
          "--cwd",
          dir,
          "--assay",
          "goodEmit",
          "--check-emitters",
          "--assay-samples",
          "40",
          "--json",
        ]).pipe(Effect.provide(NodeServices.layer));
        assert.strictEqual(failRes.exitCode, 2, failRes.output);
        const failParsed = yield* S.decodeEffect(
          S.fromJsonString(Cli.VerifyAssayReport)
        )(failRes.output);
        assert.isFalse(failParsed.ok);
        assert.deepStrictEqual(failParsed.targets, ["goodEmit", "leakyEmit"]);
        const leaky = Arr.findFirst(
          failParsed.assay,
          (r) => r.target === "leakyEmit"
        );
        assert.strictEqual(leaky._tag, "Some");
        if (leaky._tag === "Some") {
          assert.strictEqual(leaky.value.verdict, "vacuous");
          assert.isAbove(leaky.value.holes, 0);
        }
      })
    ),
  120_000
);
