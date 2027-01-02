import { execFile } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";
import { promisify } from "node:util";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Semaphore from "effect/Semaphore";
import * as Str from "effect/String";

import type { VerificationReceipt } from "../contract/receipt/verification.ts";
import { type Sha256Digest, sha256Digest } from "../contract/text.ts";
import { exhaustive } from "../exhaustive.fake.ts";
import { casesOf, it } from "../split-suite.fake.ts";
import { withTempProject, writeLeanFile } from "./assay-harness.fake.ts";
import { batchDriverSource, LEAN } from "./driver-batch.fake.ts";
import { inspectStatements } from "./lean-audit/inspect.ts";
import * as LeanServices from "./lean-services.fake.ts";
import { reusedOleanDigest, withMetaRoots } from "./olean-deps.ts";
import {
  accepted,
  audit,
  compile,
  type Dep,
  project,
  refused,
  rel,
  settled,
  withFixture,
} from "./olean-harness.fake.ts";
import { compareStatementImmutability } from "./statement-immutability.ts";
import { buildStatementInspectorSource } from "./statement-inspect/driver.ts";
import { parseStatementInspectorOutput } from "./statement-inspect/output.ts";
import { KERNEL_PIN, type LeanPolicyConfig } from "./types.ts";

const TIMEOUT = 120_000;
const exec = promisify(execFile);
const COMPARE_DEPS = [
  "tactics",
  "honest",
] as const satisfies ReadonlyArray<Dep>;
const DEP_MODULES = {
  tactics: ["Dep", "Dep.Syntax"],
  honest: ["Dep", "Dep.Base"],
} as const satisfies Record<
  (typeof COMPARE_DEPS)[number],
  ReadonlyArray<string>
>;
const KEPT_DEPS = casesOf(COMPARE_DEPS);
const REGISTER_COMPARE =
  KEPT_DEPS.length === 1 || process.env["FORMAL_MUTANT_PLAN"] === undefined;
const compareIt = {
  live: (...args: Parameters<typeof it.live>): void => {
    if (!REGISTER_COMPARE) return;
    it.live(...args);
  },
};
const pinOf = (root: string, dep: (typeof COMPARE_DEPS)[number]) => {
  const dir = path.join(root, "deps", dep);
  return reusedOleanDigest(
    Arr.map(DEP_MODULES[dep], (moduleName) => ({
      moduleName,
      sha256: sha256Digest(
        fs.readFileSync(path.join(dir, rel({ m: moduleName, ext: "olean" })))
      ),
    }))
  );
};

compareIt.live(
  "binds meta roots into the spec hash and refuses to compare across an altered meta library",
  () =>
    withFixture({
      deps: [],
      run: (root, cache) =>
        Effect.gen(function* () {
          const withTactics = Arr.contains(KEPT_DEPS, "tactics");
          const withHonest = Arr.contains(KEPT_DEPS, "honest");
          const fixture = (name: string, body: string) =>
            project({ root, name, files: { Main: `import Dep\n${body}\n` } });
          const configOf = (
            dep: Dep,
            sha256: Sha256Digest,
            meta: boolean
          ): LeanPolicyConfig => ({
            leanPaths: [path.join(root, "deps", dep)],
            leanDeps: [{ root: "Dep", sha256, ...(meta ? { meta } : {}) }],
          });
          const inspect = (dir: string, config: LeanPolicyConfig) =>
            settled(
              inspectStatements({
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
            config: LeanPolicyConfig,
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
                      assert(
                        Result.isSuccess(result),
                        Result.isFailure(result)
                          ? JSON.stringify(result)
                          : undefined
                      );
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
            compareStatementImmutability({
              baseReceipt: base.receipt,
              headReceipt: head.receipt,
              baseStatements: base.statements,
              headStatements: head.statements,
            });
          const own = (receipt: VerificationReceipt) =>
            Arr.flatMap(receipt.claims, (c) =>
              c.name === "Main.ok" ? [[c.status, c.premises]] : []
            );
          if (withTactics && !withHonest) {
            yield* compile({ root, dep: "tactics" });
            const tactics = configOf("tactics", pinOf(root, "tactics"), true);
            const byName = fixture(
              "byName",
              `${statement} := Dep.twice_eq n\n${opaque}`
            );
            yield* side(byName, tactics, true);
            return;
          }
          if (withHonest && !withTactics) {
            yield* compile({ root, dep: "honest" });
            const honest = pinOf(root, "honest");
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
            assert.isFalse(
              altered.accepted,
              altered.accepted ? JSON.stringify(altered) : undefined
            );
            const hasAltered = Arr.some(
              altered.violations,
              (v) => v.code === "dependency-altered"
            );
            assert.isTrue(
              hasAltered,
              hasAltered ? undefined : JSON.stringify(altered)
            );
            return;
          }
          const permits = yield* Semaphore.make(3);
          const runHonest = Effect.gen(function* () {
            yield* compile({ root, dep: "honest" });
            const honest = pinOf(root, "honest");
            const shared = fixture("shared", `${statement} := Dep.twice_eq n`);
            return yield* Effect.all(
              {
                plain: permits.withPermit(
                  side(shared, configOf("honest", honest, false), false)
                ),
                meta: permits.withPermit(
                  side(shared, configOf("honest", honest, true), false)
                ),
              },
              { concurrency: 2 }
            );
          });
          const runTactics = Effect.gen(function* () {
            yield* compile({ root, dep: "tactics" });
            const tactics = configOf("tactics", pinOf(root, "tactics"), true);
            const byName = fixture(
              "byName",
              `${statement} := Dep.twice_eq n\n${opaque}`
            );
            const bySimp = fixture(
              "bySimp",
              `${statement} := by simp\n${opaque}`
            );
            return yield* Effect.all(
              {
                named: permits.withPermit(side(byName, tactics, true)),
                simplified: permits.withPermit(side(bySimp, tactics, true)),
                forbidden: permits.withPermit(
                  Effect.map(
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
                  )
                ),
              },
              { concurrency: 3 }
            );
          });
          const [{ plain, meta }, { named, simplified }] = yield* Effect.all(
            [runHonest, runTactics],
            { concurrency: 2 }
          );
          assert.notStrictEqual(
            named.receipt.specHash,
            simplified.receipt.specHash
          );
          const reproved = compare(named, simplified);
          assert.isTrue(
            reproved.accepted,
            reproved.accepted ? undefined : JSON.stringify(reproved)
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
                const label = () =>
                  `${base} ${head} ${JSON.stringify(altered)}`;
                assert.strictEqual(
                  altered.accepted,
                  base === head,
                  altered.accepted === (base === head) ? undefined : label()
                );
                const hasAltered = Arr.some(
                  altered.violations,
                  (v) => v.code === "dependency-altered"
                );
                assert.strictEqual(
                  hasAltered,
                  base !== head,
                  hasAltered === (base !== head) ? undefined : label()
                );
              }),
          });
          assert.strictEqual(
            crossed._tag,
            "Passed",
            crossed._tag === "Passed" ? undefined : JSON.stringify(crossed)
          );
        }),
    }),
  TIMEOUT
);

it.live(
  "keeps meta theorems out of forbidden seam and imported statement reports",
  () =>
    withTempProject("meta-compare-probe-")((cwd) =>
      Effect.gen(function* () {
        const modes = ["forbid", "inspect"] as const;
        const sample =
          "opaque Sample.hidden : Nat\ntheorem Sample.fact : Sample.hidden = Sample.hidden := rfl\n";
        const main =
          "import Sample\ntheorem Main.ok : Sample.hidden = Sample.hidden := Sample.fact\n";
        writeLeanFile(cwd)("Sample.lean", sample);
        writeLeanFile(cwd)("Main.lean", main);
        yield* LeanServices.buildFixture({
          lean: LEAN,
          cwd,
          steps: [
            ["-o", "Sample.olean", "Sample.lean"],
            ["-o", "Main.olean", "Main.lean"],
          ],
        });
        const outputs = new Map(
          yield* Effect.forEach(
            modes,
            (mode) => {
              const forbid = mode === "forbid";
              const file = forbid ? "Forbid.lean" : "Inspect.lean";
              const source = withMetaRoots({
                metaRoots: new Set(["Sample"]),
                source: forbid
                  ? batchDriverSource([
                      { text: main, audit: false, forbid: ["Sample.fact"] },
                    ])
                  : buildStatementInspectorSource([]),
              });
              const args = forbid
                ? ["forbid", "n", "1", "Sample.fact", "Sample", "Main"]
                : ["n", "Main", "2", "Sample", "Main", "--imports"];
              writeLeanFile(cwd)(file, source);
              return Effect.tryPromise(() =>
                exec(
                  LEAN,
                  ["-j1", "-Dlinter.all=false", "--run", file, ...args],
                  {
                    cwd,
                    env: { PATH: path.dirname(LEAN), LEAN_PATH: "." },
                  }
                )
              ).pipe(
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
                ),
                Effect.map(({ stdout }) => [mode, stdout] as const)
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
                  parseStatementInspectorOutput({
                    output: out,
                    nonce: "n",
                    expectedVersion: KERNEL_PIN.version,
                    toolchain: KERNEL_PIN.toolchain,
                    moduleName: "Main",
                    specHash: sha256Digest("spec"),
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
        assert.strictEqual(
          verdict._tag,
          "Passed",
          verdict._tag === "Passed" ? undefined : JSON.stringify(verdict)
        );
      })
    ),
  TIMEOUT
);
