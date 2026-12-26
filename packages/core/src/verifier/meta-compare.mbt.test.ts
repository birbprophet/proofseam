import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { exhaustive } from "../exhaustive.fake.ts";
import * as LeanServices from "./lean-services.fake.ts";
import {
  accepted,
  audit,
  type Dep,
  project,
  refused,
  settled,
  TIMEOUT,
  withFixture,
} from "./olean-harness.fake.ts";

const pinIn = (message: string) =>
  C.Sha256Digest.make(/sha256:[0-9a-f]{64}/u.exec(message)?.[0] ?? "");

it.live(
  "binds meta roots into the spec hash and refuses to compare across an altered meta library",
  () =>
    withFixture({
      deps: ["tactics", "honest"],
      run: (root, cache) =>
        Effect.gen(function* () {
          const fixture = (name: string, body: string) =>
            project({ root, name, files: { Main: `import Dep\n${body}\n` } });
          const pinOf = (dep: Dep) =>
            Effect.map(
              audit({
                dir: fixture("probe", "theorem Main.ok : 1 = 1 := rfl"),
                cache,
                config: {
                  leanPaths: [path.join(root, "deps", dep)],
                  leanDeps: [{ root: "Dep", meta: true }],
                },
              }),
              (result) =>
                pinIn(
                  refused({
                    result,
                    code: "unaudited-import",
                    message: /Unpinned external root/,
                    label: dep,
                  })
                )
            );
          const configOf = (
            dep: Dep,
            sha256: C.Sha256Digest,
            meta: boolean
          ): V.LeanPolicyConfig => ({
            leanPaths: [path.join(root, "deps", dep)],
            leanDeps: [{ root: "Dep", sha256, ...(meta ? { meta } : {}) }],
          });
          const [pin, honest] = yield* Effect.all(
            [pinOf("tactics"), pinOf("honest")],
            { concurrency: 2 }
          );
          const tactics = configOf("tactics", pin, true);
          const inspect = (dir: string, config: V.LeanPolicyConfig) =>
            settled(
              V.inspectStatements({
                config: {
                  projectDir: dir,
                  workspaceDir: dir,
                  driverCache: cache,
                  ...config,
                },
                request: {
                  moduleName: "Main",
                  sourcePath: "Main.lean",
                  includeImports: true,
                },
              }).pipe(Effect.provide(LeanServices.layer), Effect.result)
            );
          const side = (dir: string, config: V.LeanPolicyConfig) =>
            Effect.gen(function* () {
              const [audited, shown] = yield* Effect.all(
                [audit({ dir, cache, config }), inspect(dir, config)],
                {
                  concurrency:
                    process.env["FORMAL_MUTANT_PLAN"] !== undefined ? 1 : 2,
                }
              );
              const receipt = yield* accepted({ result: audited, label: dir });
              const statements = yield* Effect.fromResult(shown);
              assert.strictEqual(statements.specHash, receipt.specHash, dir);
              return { receipt, statements };
            });
          const compare = (
            base: Effect.Success<ReturnType<typeof side>>,
            head: Effect.Success<ReturnType<typeof side>>
          ) =>
            V.compareStatementImmutability({
              baseReceipt: base.receipt,
              headReceipt: head.receipt,
              baseStatements: base.statements,
              headStatements: head.statements,
            });
          const statement = "theorem Main.ok (n : Nat) : Dep.twice n = 2 * n";
          const opaque =
            "theorem Main.same (n : Nat) : Dep.spin n = Dep.spin n := rfl";
          const byName = fixture(
            "byName",
            `${statement} := Dep.twice_eq n\n${opaque}`
          );
          const bySimp = fixture(
            "bySimp",
            `${statement} := by simp\n${opaque}`
          );
          const shared = fixture("shared", `${statement} := Dep.twice_eq n`);
          const [named, simplified, forbidden, plain, meta] = yield* Effect.all(
            [
              side(byName, tactics),
              side(bySimp, tactics),
              audit({
                dir: byName,
                cache,
                config: { ...tactics, forbiddenDecls: ["Dep.twice_eq"] },
              }),
              side(shared, configOf("honest", honest, false)),
              side(shared, configOf("honest", honest, true)),
            ],
            {
              concurrency:
                process.env["FORMAL_MUTANT_PLAN"] !== undefined ? 2 : 4,
            }
          );
          assert.notStrictEqual(
            named.receipt.specHash,
            simplified.receipt.specHash
          );
          assert.isUndefined(named.statements.importedTheorems);
          const reproved = compare(named, simplified);
          assert.isTrue(reproved.accepted, JSON.stringify(reproved));

          refused({
            result: forbidden,
            code: "forbidden-dependency",
            message: /Dep\.twice_eq/,
            label: "forbidden",
          });
          const own = (receipt: C.VerificationReceipt) =>
            Arr.flatMap(receipt.claims, (c) =>
              c.name === "Main.ok" ? [[c.status, c.premises]] : []
            );
          assert.deepStrictEqual(own(plain.receipt), own(meta.receipt));
          assert.notStrictEqual(plain.receipt.specHash, meta.receipt.specHash);
          const sides = { plain, meta, named };
          const crossed = yield* exhaustive({
            axes: {
              base: ["plain", "meta", "named"] as const,
              head: ["plain", "meta", "named"] as const,
            },
            prop: ({ base, head }) =>
              Effect.sync(() => {
                const altered = compare(sides[base], sides[head]);
                const label = `${base} ${head} ${JSON.stringify(altered)}`;
                assert.strictEqual(altered.accepted, base === head, label);
                assert.strictEqual(
                  Arr.some(
                    altered.violations,
                    (v) => v.code === "dependency-altered"
                  ),
                  base !== head,
                  label
                );
              }),
          });
          assert.strictEqual(crossed._tag, "Passed", JSON.stringify(crossed));
        }),
    }),
  TIMEOUT
);
