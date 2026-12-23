import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";
import * as Result from "effect/Result";

import { rel, settled, TIMEOUT, withFixture } from "./olean-harness.ts";
import { replayReuse } from "./olean-reuse-harness.ts";

it.live(
  "reuses real prebuilt oleans only under a matching pin and never uses bytes swapped after hashing",
  () =>
    withFixture({
      deps: ["honest", "swapped"],
      run: (root, cache) =>
        Effect.gen(function* () {
          const { dir, honest, pin } = yield* replayReuse({
            root,
            cache,
            pins: ["root", "both"],
          });
          const audited = yield* settled(
            Effect.flatMap(V.VerifierBackend, (backend) =>
              backend.auditModule({
                moduleName: "Main",
                specHash: "unpinned",
                sourcePath: "Main.lean",
              })
            ).pipe(
              Effect.provide(
                V.makeLean4VerifierLayer({
                  projectDir: dir,
                  workspaceDir: dir,
                  driverCache: cache,
                  leanPaths: [honest],
                  leanDeps: [{ root: "Dep", sha256: pin }],
                }).pipe(Layer.provide(NodeServices.layer))
              ),
              Effect.result
            )
          );
          const report = yield* Effect.fromResult(audited);
          assert.deepStrictEqual(
            report.reusedOleans,
            Arr.map(["Dep", "Dep.Base"], (moduleName) => ({
              moduleName,
              sha256: C.sha256Digest(
                fs.readFileSync(
                  path.join(honest, rel({ m: moduleName, ext: "olean" }))
                )
              ),
            }))
          );
          assert.isTrue(
            Result.isSuccess(V.extractAssumptionsFromAuditReport({ report }))
          );
        }),
    }),
  TIMEOUT
);
