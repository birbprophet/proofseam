import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

const DRIVER_CACHE = V.makeLeanDriverCache();
const EXHAUSTING_DEPTH = 18;

const familySource = (depth: number, root: number) =>
  `theorem cond_same (b : Bool) (a : Type 1) : cond b a a = a := by
  cases b <;> rfl

def Fam (_ : Nat) : cond (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun _ ih k => Bool.rec (motive := fun _ => Bool) false (ih (2 * k + 1)) (ih (2 * k))) ${depth} ${root}) Type Type := by
  rw [cond_same]
  exact Nat
`;

const auditFamily = (depth: number, root: number) =>
  Effect.scoped(
    Effect.gen(function* () {
      const dir = yield* Effect.acquireRelease(
        Effect.sync(() =>
          fs.realpathSync(
            fs.mkdtempSync(path.join(os.tmpdir(), "type-def-budget-"))
          )
        ),
        (d) => Effect.sync(() => fs.rmSync(d, { recursive: true, force: true }))
      );
      fs.writeFileSync(
        path.join(dir, "Family.lean"),
        familySource(depth, root)
      );
      return yield* Effect.result(
        V.runStrictLeanAudit({
          config: {
            projectDir: dir,
            workspaceDir: dir,
            sandboxMode: "strict",
            driverCache: DRIVER_CACHE,
          },
          request: {
            moduleName: "Family",
            specHash: "unpinned",
            sourcePath: "Family.lean",
          },
        }).pipe(Effect.provide(NodeServices.layer))
      );
    })
  );

it.live(
  "fails the audit closed when type-family classification exhausts its budget",
  () =>
    Effect.gen(function* () {
      const samples: Array<{ readonly depth: number; readonly root: number }> =
        [];
      const verdict = yield* checkTape({
        seed: 0xa55a_1204,
        runs: 8,
        gen: (t) => ({ depth: t.int(1, 8), root: t.int(1, 9) }),
        prop: (sample) =>
          Effect.sync(() => {
            samples.push(sample);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      const picked = samples[0] ?? { depth: 2, root: 1 };
      const [resolved, exhausted] = yield* Effect.all(
        [
          auditFamily(picked.depth, picked.root),
          auditFamily(EXHAUSTING_DEPTH, picked.root),
        ],
        { concurrency: 2 }
      );
      assert.isTrue(Result.isSuccess(resolved));
      if (Result.isSuccess(resolved)) {
        const family = Arr.findFirst(
          resolved.success.elaboratedDefs ?? [],
          (d) => d.name === "Fam"
        );
        assert.strictEqual(family._tag, "Some");
        if (family._tag === "Some") assert.isTrue(family.value.isType);
      }
      assert.isTrue(Result.isFailure(exhausted));
      if (Result.isFailure(exhausted)) {
        assert.isTrue(
          Str.includes("audit failed")(exhausted.failure.message),
          exhausted.failure.message
        );
        assert.isTrue(
          Str.includes("heartbeats")(exhausted.failure.message),
          exhausted.failure.message
        );
      }
    }),
  120_000
);
