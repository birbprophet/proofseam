import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { withRoot } from "../staged-harness.ts";

const SECRET = "independent-kernel-signing-secret";
const checker = (kernelId: string) => ({
  kind: "wasm" as const,
  kernelId,
  kernelFamily: kernelId,
  replay: () => Effect.succeed("accept" as const),
});

it.live(
  "signs the audited parent with the configured key and emits an untagged receipt without one",
  () =>
    Effect.gen(function* () {
      const cache = yield* Effect.acquireRelease(
        Effect.sync(() => V.makeLeanDriverCache()),
        (c) => Effect.sync(() => c.dispose())
      );
      const verdict = yield* exhaustive({
        axes: { keyed: [false, true] as const },
        prop: ({ keyed }) =>
          withRoot((dir) =>
            Effect.gen(function* () {
              fs.writeFileSync(
                path.join(dir, "Mod.lean"),
                "theorem Mod.t : 1 + 1 = 2 := rfl\n"
              );
              const receipt = yield* Effect.flatMap(
                V.VerifierBackend,
                (backend) =>
                  backend.verifyModule({
                    moduleName: "Mod",
                    specHash: "unpinned",
                    sourcePath: "Mod.lean",
                  })
              ).pipe(
                Effect.provide(
                  V.makeIndependentKernelVerifierLayer({
                    projectDir: dir,
                    workspaceDir: dir,
                    sandboxMode: "strict",
                    driverCache: cache,
                    checkers: [checker("a"), checker("b")],
                    ...(keyed ? { receiptHmacKey: SECRET } : {}),
                  })
                )
              );
              assert.strictEqual(receipt.backend, "independent-kernel");
              assert.strictEqual(receipt.theoremCount, 1);
              const checked = C.verifyReceiptHmac(receipt, SECRET);
              if (keyed)
                assert.deepStrictEqual(checked, Result.succeed(receipt));
              else assert.deepStrictEqual(checked, Result.fail("missing-hmac"));
            })
          ),
      });
      assert.strictEqual(verdict.runs, 2);
    }).pipe(Effect.scoped, Effect.provide(NodeServices.layer)),
  120_000
);
