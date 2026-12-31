import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { casesOf, it } from "../split-suite.fake.ts";
import { batchDriverSource } from "./driver-batch.fake.ts";
import { runDriverProbe } from "./driver-probe.fake.ts";
import * as LeanServices from "./lean-services.fake.ts";
import { withMetaRoots } from "./olean-deps.ts";
import {
  accepted,
  audit,
  type Dep,
  project,
  refused,
  settled,
  withFixture,
} from "./olean-harness.fake.ts";
import { buildStatementInspectorSource } from "./statement-inspect.ts";

const TIMEOUT = 120_000;
const pinIn = (message: string) =>
  C.Sha256Digest.make(/sha256:[0-9a-f]{64}/u.exec(message)?.[0] ?? "");
const COMPARE_DEPS = [
  "tactics",
  "honest",
] as const satisfies ReadonlyArray<Dep>;
const KEPT_DEPS = casesOf(COMPARE_DEPS);

it.live(
  "binds meta roots into the spec hash and refuses to compare across an altered meta library",
  () =>
    withFixture({
      deps: KEPT_DEPS,
      run: (root, cache) =>
        Effect.gen(function* () {
          const withTactics = Arr.contains(KEPT_DEPS, "tactics");
          const withHonest = Arr.contains(KEPT_DEPS, "honest");
          const fixture = (name: string, body: string) =>
            project({ root, name, files: { Main: `import Dep\n${body}\n` } });
          const pinOf = (dep: Dep) =>
            Effect.map(
              audit({
                dir: fixture(`probe-${dep}`, "theorem Main.ok : 1 = 1 := rfl"),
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
          const statement = "theorem Main.ok (n : Nat) : Dep.twice n = 2 * n";
          const opaque =
            "theorem Main.same (n : Nat) : Dep.spin n = Dep.spin n := rfl";
          const side = (
            dir: string,
            config: V.LeanPolicyConfig,
            expectNoImports: boolean
          ) =>
            Effect.gen(function* () {
              const [receipt, statements] = yield* Effect.all(
                [
                  Effect.flatMap(audit({ dir, cache, config }), (result) =>
                    accepted({ result, label: dir })
                  ),
                  inspect(dir, config).pipe(
                    Effect.map((result) => {
                      assert(Result.isSuccess(result), JSON.stringify(result));
                      return result.success;
                    }),
                    Effect.tap((shown) =>
                      Effect.sync(() => {
                        if (expectNoImports)
                          assert.isUndefined(shown.importedTheorems);
                      })
                    )
                  ),
                ],
                { concurrency: 2 }
              );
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
          const own = (receipt: C.VerificationReceipt) =>
            Arr.flatMap(receipt.claims, (c) =>
              c.name === "Main.ok" ? [[c.status, c.premises]] : []
            );
          if (withTactics && !withHonest) {
            const pin = yield* pinOf("tactics");
            const tactics = configOf("tactics", pin, true);
            const byName = fixture(
              "byName",
              `${statement} := Dep.twice_eq n\n${opaque}`
            );
            yield* side(byName, tactics, true);
            return;
          }
          if (withHonest && !withTactics) {
            const honest = yield* pinOf("honest");
            const shared = fixture("shared", `${statement} := Dep.twice_eq n`);
            const { plain, meta } = yield* Effect.all(
              {
                plain: side(shared, configOf("honest", honest, false), false),
                meta: side(shared, configOf("honest", honest, true), false),
              },
              { concurrency: 2 }
            );
            assert.deepStrictEqual(own(plain.receipt), own(meta.receipt));
            assert.notStrictEqual(
              plain.receipt.specHash,
              meta.receipt.specHash
            );
            const altered = compare(plain, meta);
            assert.isFalse(altered.accepted, JSON.stringify(altered));
            assert.isTrue(
              Arr.some(
                altered.violations,
                (v) => v.code === "dependency-altered"
              ),
              JSON.stringify(altered)
            );
            return;
          }
          const [pin, honest] = yield* Effect.all(
            [pinOf("tactics"), pinOf("honest")],
            { concurrency: 2 }
          );
          const tactics = configOf("tactics", pin, true);
          const byName = fixture(
            "byName",
            `${statement} := Dep.twice_eq n\n${opaque}`
          );
          const bySimp = fixture(
            "bySimp",
            `${statement} := by simp\n${opaque}`
          );
          const shared = fixture("shared", `${statement} := Dep.twice_eq n`);
          const { named, simplified, plain, meta } = yield* Effect.all(
            {
              named: side(byName, tactics, true),
              simplified: side(bySimp, tactics, true),
              forbidden: Effect.map(
                audit({
                  dir: byName,
                  cache,
                  config: { ...tactics, forbiddenDecls: ["Dep.twice_eq"] },
                }),
                (result) =>
                  refused({
                    result,
                    code: "forbidden-dependency",
                    message: /Dep\.twice_eq/,
                    label: "forbidden",
                  })
              ),
              plain: side(shared, configOf("honest", honest, false), false),
              meta: side(shared, configOf("honest", honest, true), false),
            },
            {
              concurrency:
                process.env["FORMAL_MUTANT_PLAN"] !== undefined ? 3 : 4,
            }
          );
          assert.notStrictEqual(
            named.receipt.specHash,
            simplified.receipt.specHash
          );
          const reproved = compare(named, simplified);
          assert.isTrue(reproved.accepted, JSON.stringify(reproved));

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

it.live(
  "keeps meta theorems out of forbidden seam and imported statement reports",
  () =>
    Effect.gen(function* () {
      const modes = ["forbid", "inspect"] as const;
      const sample =
        "opaque Sample.hidden : Nat\ntheorem Sample.fact : Sample.hidden = Sample.hidden := rfl\n";
      const main =
        "import Sample\ntheorem Main.ok : Sample.hidden = Sample.hidden := Sample.fact\n";
      const outputs = new Map(
        yield* Effect.forEach(
          modes,
          (mode) => {
            const forbid = mode === "forbid";
            const source = withMetaRoots({
              metaRoots: new Set(["Sample"]),
              source: forbid
                ? batchDriverSource([
                    { text: main, audit: false, forbid: ["Sample.fact"] },
                  ])
                : buildStatementInspectorSource([]),
            });
            return Effect.map(
              runDriverProbe({
                source,
                sample,
                main,
                args: forbid
                  ? ["forbid", "n", "1", "Sample.fact", "Sample", "Main"]
                  : ["n", "Main", "2", "Sample", "Main", "--imports"],
              }).pipe(
                Effect.tapError(({ cause }) =>
                  Effect.sync(() => {
                    if (
                      cause instanceof Error &&
                      "stderr" in cause &&
                      typeof cause.stderr === "string"
                    )
                      assert.notInclude(
                        cause.stderr,
                        "opaque declaration forbidden: Sample.hidden"
                      );
                  })
                )
              ),
              (out) => [mode, out] as const
            );
          },
          { concurrency: 2 }
        )
      );
      const verdict = yield* exhaustive({
        axes: { mode: modes },
        prop: ({ mode }) =>
          Effect.gen(function* () {
            const forbid = mode === "forbid";
            const out = outputs.get(mode);
            assert.isDefined(out, mode);
            const rows = Arr.filter(
              Str.split("\n")(out),
              Str.startsWith(forbid ? "n:SEAM:" : "n:THM:")
            );
            assert.lengthOf(rows, 1, out);
            assert.include(
              Arr.getUnsafe(rows, 0),
              forbid ? "n:SEAM:Main.ok:Sample.fact" : '"name":"Main.ok"'
            );
            assert.include(out, "n:END");
            if (!forbid) {
              const report = yield* Effect.fromResult(
                V.parseStatementInspectorOutput({
                  output: out,
                  nonce: "n",
                  expectedVersion: V.KERNEL_PIN.version,
                  toolchain: V.KERNEL_PIN.toolchain,
                  moduleName: "Main",
                  specHash: C.sha256Digest("spec"),
                  closureModules: ["Sample", "Main"],
                  stdAllowedPrefixes: [],
                  metaRoots: new Set(["Sample"]),
                  includeImports: true,
                  sandbox: "none",
                  memGuard: "none",
                })
              );
              assert.isUndefined(report.importedTheorems);
              assert.isTrue(
                Arr.some(
                  report.closure,
                  (entry) =>
                    entry.name === "Sample.hidden" && entry.kind === "opaque"
                )
              );
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
