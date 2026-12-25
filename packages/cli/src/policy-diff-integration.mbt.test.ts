import { execFileSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as S from "effect/Schema";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import * as LeanServices from "../../core/src/verifier/lean-services.fake.ts";
import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import { runCli } from "./index.ts";

const TIMEOUT = 180_000;
const elan = process.env.ELAN_HOME;
const LEAN = path.join(
  elan !== undefined && elan !== "" ? elan : path.join(os.homedir(), ".elan"),
  V.KERNEL_PIN.elanBinDir,
  "lean"
);
const Verdict = S.fromJsonString(V.StatementImmutabilityVerdict);
const Receipts = S.fromJsonString(S.Array(C.VerificationReceipt));

const DEP =
  "theorem Dep.pos (n : Nat) (h : 0 < n) : 0 < n + 1 := Nat.lt_succ_of_lt h\n";
const mainWith = (proof: string) =>
  `import Dep\ntheorem Main.ok (n : Nat) (h : 0 < n) : 0 < n + 1 := ${proof}\n`;
const POLICY_RUNS = {
  same: [[], []],
  weaker: [
    ["--sandbox", "auto", "--max-tcb-loc", "2201"],
    ["budget-raised", "policy-weakened"],
  ],
} as const;
const POLICY_KEYS = ["same", "weaker"] as const satisfies ReadonlyArray<
  keyof typeof POLICY_RUNS
>;

it.live(
  "diffs a module over pinned reused oleans and names every raised budget and weakened policy",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const put = putFile(dir);
        put("ext/Dep.lean", DEP);
        yield* Effect.sync(() =>
          execFileSync(LEAN, ["-j1", "-o", "Dep.olean", "Dep.lean"], {
            cwd: path.join(dir, "ext"),
            env: { PATH: path.dirname(LEAN) },
          })
        );
        put("lean/Main.lean", mainWith("Dep.pos n h"));
        const pinned = (flags: ReadonlyArray<string>) =>
          runCli([
            "verify",
            "Main",
            "--cwd",
            dir,
            "--json",
            "--olean-dir",
            "ext",
            "--reuse-oleans",
            "--lean-dep",
            `Dep=${pin}`,
            ...flags,
          ]);
        const olean = C.sha256Digest(
          fs.readFileSync(path.join(dir, "ext", "Dep.olean"))
        );
        const pin = C.sha256Digest(`olean:Dep\0${olean}`);
        const { base, shown } = yield* Effect.all(
          { base: pinned([]), shown: pinned(["--show"]) },
          { concurrency: 2 }
        );
        assert.strictEqual(base.exitCode, 0, base.output);
        assert.strictEqual(shown.exitCode, 0, shown.output);
        const [receipt] = yield* S.decodeEffect(Receipts)(base.output);
        assert.deepStrictEqual(receipt?.policy?.leanDeps, [
          { root: "Dep", sha256: pin, meta: false },
        ]);
        put("base.json", base.output);
        put("statements.json", shown.output);
        put(
          "lean/Main.lean",
          mainWith("Nat.lt_succ_of_lt (Dep.pos n h |> fun _ => h)")
        );
        const diffs = yield* Effect.forEach(
          POLICY_KEYS,
          (key) =>
            pinned([
              "--base-receipt",
              path.join(dir, "base.json"),
              "--base-statements",
              path.join(dir, "statements.json"),
              ...POLICY_RUNS[key][0],
            ]),
          { concurrency: 2 }
        );
        const verdict = yield* exhaustive({
          axes: { index: Arr.range(0, POLICY_KEYS.length - 1) },
          prop: ({ index }) =>
            Effect.gen(function* () {
              const expected = POLICY_RUNS[POLICY_KEYS[index] ?? "same"][1];
              const result = diffs[index] ?? base;
              const judged = yield* S.decodeEffect(Verdict)(result.output);
              assert.sameMembers(
                Arr.map(judged.violations, (v) => v.code),
                [...expected],
                result.output
              );
              assert.strictEqual(
                result.exitCode,
                expected.length === 0 ? 0 : 2,
                result.output
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(LeanServices.layer)),
  TIMEOUT
);
