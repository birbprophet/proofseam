import * as fs from "node:fs";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { casesOf, it } from "../split-suite.fake.ts";
import * as LeanServices from "./lean-services.fake.ts";
import {
  accepted,
  audit,
  auditOnce,
  project,
  refused,
  rel,
  settled,
  withFixture,
} from "./olean-harness.fake.ts";

const TIMEOUT = 120_000;
const digestIn = (message: string) =>
  C.Sha256Digest.make(/sha256:[0-9a-f]{64}/u.exec(message)?.[0] ?? "");
const swapFile = (from: string, to: string) => {
  fs.copyFileSync(from, `${to}.next`);
  fs.renameSync(`${to}.next`, to);
};

const PINS = [
  "none",
  "root",
  "spec",
  "both",
  "wrongRoot",
  "wrongSpec",
] as const;
const SWAPS = ["none", "host", "staged"] as const;
const REFUSALS = {
  none: ["unaudited-import", /Unpinned external root Dep/],
  spec: ["unaudited-import", /Unpinned external root Dep/],
  wrongRoot: ["unaudited-import", /!= pinned/],
  wrongSpec: ["invalid-input", /spec hash .* != pinned/],
} as const;

const reuse = ({
  root,
  cache,
}: {
  readonly root: string;
  readonly cache: V.LeanDriverCache;
}) => {
  const dir = project({
    root,
    name: "reuse",
    files: {
      Main: "import Dep\ntheorem Main.ok : Dep.twice 3 = 6 := rfl\n",
    },
  });
  const honest = path.join(root, "deps", "honest");
  const leanDeps = [{ root: "Dep" }];
  const probe = (from: string) =>
    Effect.map(
      audit({ dir, cache, config: { leanPaths: [from], leanDeps } }),
      (result) =>
        digestIn(
          refused({
            result,
            code: "unaudited-import",
            message: /Unpinned external root Dep/,
            label: from,
          })
        )
    );
  return { dir, honest, probe };
};
const KEPT_PINS = casesOf(PINS);
const KEPT_SWAPS = casesOf(SWAPS);

it.live(
  "reuses real prebuilt oleans only under a matching pin and never uses bytes swapped after hashing",
  () =>
    withFixture({
      deps: ["honest", "swapped"],
      run: (root, cache) =>
        Effect.gen(function* () {
          const { dir, honest, probe } = reuse({ root, cache });
          const evil = path.join(root, "deps", "swapped", "Dep", "Base.olean");
          const [pin, wrong] = yield* Effect.all(
            [probe(honest), probe(path.join(root, "deps", "swapped"))],
            { concurrency: 2 }
          );
          assert.notStrictEqual(pin, wrong);
          const receipt = yield* accepted({
            result: yield* audit({
              dir,
              cache,
              config: {
                leanPaths: [honest],
                leanDeps: [{ root: "Dep", sha256: pin }],
              },
            }),
            label: "baseline",
          });
          assert.deepStrictEqual(
            Arr.map(receipt.claims, (c) => [c.name, c.status]),
            [
              ["Dep.four", "proven"],
              ["Dep.twice_eq", "proven"],
              ["Main.ok", "proven"],
            ]
          );
          for (const claim of receipt.claims)
            assert.include(
              claim.evidence,
              `; reused-oleans=2(${pin}); reused-loc=unmeasured`
            );
          assert.deepStrictEqual(
            [receipt.tcbLoc, receipt.deBruijnBudgetLoc],
            [2, 2200]
          );
          assert.isTrue(C.receiptDischargesAll(receipt));
          const pairs = Arr.flatMap(KEPT_PINS, (pinned) =>
            Arr.map(KEPT_SWAPS, (swap) => [pinned, swap] as const)
          );
          const runs = new Map(
            yield* Effect.forEach(
              pairs,
              ([pinned, swap]) =>
                Effect.gen(function* () {
                  const label = `${pinned} ${swap}`;
                  const ext = path.join(root, "deps", `${pinned}-${swap}`);
                  let swaps = 0;
                  const rootPin = {
                    none: {},
                    spec: {},
                    root: { sha256: pin },
                    both: { sha256: pin },
                    wrongSpec: { sha256: pin },
                    wrongRoot: { sha256: wrong },
                  }[pinned];
                  const deps = [{ root: "Dep", ...rootPin }];
                  const attempt = auditOnce({
                    dir,
                    cache,
                    config:
                      swap === "host"
                        ? { oleanDir: ext, reuseOleans: true, leanDeps: deps }
                        : { leanPaths: [ext], leanDeps: deps },
                    ...(pinned === "spec" || pinned === "both"
                      ? { specHash: C.Sha256Digest.make(receipt.specHash) }
                      : {}),
                    ...(pinned === "wrongSpec" ? { specHash: wrong } : {}),
                    beforeSpawn: (args) => {
                      if (swap === "none" || !args.includes("build")) return;
                      swaps += 1;
                      const at = args.indexOf("LEAN_PATH");
                      const staged = Str.split(path.delimiter)(
                        args[at + 1] ?? ""
                      )[1];
                      assert.include(staged, "ps-dep-");
                      swapFile(
                        evil,
                        path.join(
                          swap === "host" ? ext : (staged ?? ""),
                          "Dep",
                          "Base.olean"
                        )
                      );
                    },
                  });
                  const result = yield* settled(
                    Effect.suspend(() => {
                      swaps = 0;
                      fs.cpSync(honest, ext, { recursive: true });
                      return attempt;
                    })
                  );
                  return [label, { result, swaps }] as const;
                }),
              { concurrency: 4 }
            )
          );
          const verdict = yield* exhaustive({
            axes: { pinned: KEPT_PINS, swap: KEPT_SWAPS },
            prop: ({ pinned, swap }) =>
              Effect.gen(function* () {
                const label = `${pinned} ${swap}`;
                const entry = runs.get(label);
                assert.isDefined(entry, label);
                const { result, swaps } = entry;
                if (pinned !== "root" && pinned !== "both") {
                  const [code, message] = REFUSALS[pinned];
                  refused({ result, code, message, label });
                  assert.strictEqual(swaps, 0, label);
                  return;
                }
                assert.strictEqual(swaps, swap === "none" ? 0 : 1, label);
                if (swap === "staged")
                  refused({
                    result,
                    code: "spoofing",
                    message: /changed during verification: Dep\.Base/,
                    label,
                  });
                else
                  assert.deepStrictEqual(
                    yield* accepted({ result, label }),
                    receipt,
                    label
                  );
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        }),
    }),
  TIMEOUT
);

it.live(
  "reports the digest of every olean it reused",
  () =>
    withFixture({
      deps: ["honest", "swapped"],
      run: (root, cache) =>
        Effect.gen(function* () {
          const { dir, probe } = reuse({ root, cache });
          const libraries = ["honest", "swapped"] as const;
          const reports = new Map(
            yield* Effect.forEach(
              libraries,
              (library) =>
                Effect.gen(function* () {
                  const from = path.join(root, "deps", library);
                  const pin = yield* probe(from);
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
                          leanPaths: [from],
                          leanDeps: [{ root: "Dep", sha256: pin }],
                        }).pipe(Layer.provide(LeanServices.layer))
                      ),
                      Effect.result
                    )
                  );
                  return [library, yield* Effect.fromResult(audited)] as const;
                }),
              { concurrency: 2 }
            )
          );
          const verdict = yield* exhaustive({
            axes: { library: libraries },
            prop: ({ library }) =>
              Effect.sync(() => {
                const from = path.join(root, "deps", library);
                const report = reports.get(library);
                assert.isDefined(report, library);
                assert.deepStrictEqual(
                  report.reusedOleans,
                  Arr.map(["Dep", "Dep.Base"], (moduleName) => ({
                    moduleName,
                    sha256: C.sha256Digest(
                      fs.readFileSync(
                        path.join(from, rel({ m: moduleName, ext: "olean" }))
                      )
                    ),
                  }))
                );
                assert.isTrue(
                  Result.isSuccess(
                    V.extractAssumptionsFromAuditReport({ report })
                  )
                );
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        }),
    }),
  TIMEOUT
);
