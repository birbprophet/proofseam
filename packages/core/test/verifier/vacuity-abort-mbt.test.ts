import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Context from "effect/Context";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";
import * as Result from "effect/Result";

const auditSource = Effect.fnUntraced(function* (source: string) {
  const dir = yield* Effect.acquireRelease(
    Effect.sync(() =>
      fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "vacuity-abort-")))
    ),
    (d) => Effect.sync(() => fs.rmSync(d, { recursive: true, force: true }))
  );
  fs.writeFileSync(path.join(dir, "Sample.lean"), `${source}\n`);
  const services = yield* Layer.build(
    V.makeLean4VerifierLayer({
      projectDir: dir,
      workspaceDir: dir,
      sandboxMode: "auto",
    }).pipe(Layer.provide(NodeServices.layer))
  );
  return yield* Context.get(services, V.VerifierBackend).auditModule({
    moduleName: "Sample",
    specHash: "unpinned",
    sourcePath: "Sample.lean",
  });
});

const DOUBLINGS = [2, 10] as const;

it.live(
  "splitting a refuted claim aborts the audit when instance search exhausts its budget",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { doublings: DOUBLINGS },
        prop: ({ doublings }) =>
          Effect.scoped(
            Effect.gen(function* () {
              const nested = Arr.makeBy(
                doublings,
                (k) =>
                  `abbrev d${String(k + 1)} (x : Nat) : Nat := d${String(k)} (d${String(k)} x)`
              );
              const result = yield* Effect.result(
                auditSource(
                  Arr.join(
                    [
                      "abbrev d0 (x : Nat) : Nat := x + 0",
                      ...nested,
                      `inductive Claim (x : Nat) : Prop\n  | mk (i : Fin (d${String(doublings)} (x + 1))) (a : x < x) : Claim x`,
                      "theorem t (x : Nat) : ¬ Claim x := fun ⟨_, a⟩ => Nat.lt_irrefl x a",
                    ],
                    "\n"
                  )
                )
              );
              const label = String(doublings);
              if (Result.isSuccess(result)) {
                assert.isBelow(doublings, 10, label);
                assert.deepStrictEqual(result.success.vacuousTheorems, []);
              } else {
                assert.strictEqual(doublings, 10, result.failure.message);
                assert.match(
                  result.failure.message,
                  /maximum recursion depth/u,
                  label
                );
              }
            })
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  60_000
);
