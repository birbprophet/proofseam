import * as fs from "node:fs";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import type * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { casesOf, it } from "../split-suite.fake.ts";
import { driverSection } from "./driver-batch.fake.ts";
import { runDriverProbe } from "./driver-probe.fake.ts";
import { COMPANIONS, withMetaRoots } from "./olean-deps.ts";
import {
  accepted,
  audit,
  type Dep,
  project,
  refused,
  withFixture,
} from "./olean-harness.fake.ts";

const TIMEOUT = 120_000;
const DEPS = [
  "honest",
  "tactics",
  "modular",
  "metaprogram",
  "tampering",
  "gifted",
  "unproved",
] as const satisfies ReadonlyArray<Dep>;
type Refusal = readonly [V.VerifierDiagnosticCode, RegExp];
const PLAIN = {
  honest: undefined,
  tactics: ["olean-extension", /olean-extension Dep\.Syntax/],
  modular: ["unaudited-import", /Unexpected .* companion file of plain/],
  metaprogram: ["unaudited-import", /Unaudited external import: Lean/],
  tampering: ["olean-extension", /Lean\.regularInitAttr/],
  gifted: ["unaudited-import", /Unaudited external import: Lean/],
  unproved: ["unaudited-import", /Unaudited external import: Lean/],
} as const satisfies Record<(typeof DEPS)[number], Refusal | undefined>;
const META = {
  honest: undefined,
  tactics: undefined,
  modular: undefined,
  metaprogram: undefined,
  tampering: ["spoofing", /Unexpected or changed build output: Init/],
  gifted: ["unexpected-axiom", /Dep\.gift/],
  unproved: ["unexpected-axiom", /Library module Dep depends on sorryAx/],
} as const satisfies Record<(typeof DEPS)[number], Refusal | undefined>;
const USES = {
  tactics: "import Dep\ntheorem Main.ok : ⟪1⟫ = 2 := by finish\n",
  modular: "import Dep\ntheorem Main.ok : 2 + 2 = 4 := by finish\n",
  bare: "import Dep\ntheorem Main.ok : 1 = 1 := rfl\n",
} as const;
const pinIn = (message: string) =>
  C.Sha256Digest.make(/sha256:[0-9a-f]{64}/u.exec(message)?.[0] ?? "");

const attempting = ({
  root,
  cache,
}: {
  readonly root: string;
  readonly cache: V.LeanDriverCache;
}) => {
  const dirFor = (dep: Dep) => {
    const name = dep === "tactics" || dep === "modular" ? dep : "bare";
    return project({ root, name, files: { Main: USES[name] } });
  };
  const attempt = (
    dep: Dep,
    pin: Omit<V.LeanDependency, "root">,
    beforeSpawn?: (args: ReadonlyArray<string>) => void
  ) =>
    audit({
      dir: dirFor(dep),
      cache,
      config: {
        leanPaths: [path.join(root, "deps", dep)],
        leanDeps: [{ root: "Dep", ...pin }],
      },
      ...(beforeSpawn === undefined ? {} : { beforeSpawn }),
    });
  const pinned = (dep: Dep) =>
    Effect.map(attempt(dep, { meta: true }), (result) =>
      pinIn(
        refused({
          result,
          code: "unaudited-import",
          message: /Unpinned external root Dep/,
          label: dep,
        })
      )
    );
  return { attempt, pinned };
};
const KEPT = casesOf(DEPS);

it.live(
  "refuses a meta library whose companion files do not match its module header",
  () =>
    withFixture({
      deps: ["modular", "metaprogram"],
      run: (root, cache) =>
        Effect.gen(function* () {
          const { attempt } = attempting({ root, cache });
          const mismatchDeps = ["modular", "metaprogram"] as const;
          const mismatchRuns = new Map(
            yield* Effect.forEach(
              mismatchDeps,
              (dep) => {
                const dir = path.join(root, "deps", dep);
                for (const suffix of COMPANIONS)
                  if (dep === "modular")
                    fs.rmSync(path.join(dir, `Dep${suffix}`));
                  else fs.writeFileSync(path.join(dir, `Dep${suffix}`), "");
                return Effect.map(
                  attempt(dep, { meta: true }),
                  (result) => [dep, result] as const
                );
              },
              { concurrency: 2 }
            )
          );
          const mismatched = yield* exhaustive({
            axes: { dep: mismatchDeps },
            prop: ({ dep }) =>
              Effect.sync(() => {
                const result = mismatchRuns.get(dep);
                assert.isDefined(result, dep);
                refused({
                  result,
                  code: "olean-extension",
                  message: /companion files do not match the module header/,
                  label: dep,
                });
              }),
          });
          assert.strictEqual(
            mismatched._tag,
            "Passed",
            JSON.stringify(mismatched)
          );
        }),
    }),
  TIMEOUT
);

it.live(
  "refuses a meta library whose olean or companion changes after it was pinned",
  () =>
    withFixture({
      deps: ["modular"],
      run: (root, cache) =>
        Effect.gen(function* () {
          const { pinned } = attempting({ root, cache });
          const sha256 = yield* pinned("modular");
          const dir = project({
            root,
            name: "modular",
            files: { Main: USES.modular },
          });
          const suffixes = [".olean", ".ir"] as const;
          const places = ["host", "staged"] as const;
          const swapCases = Arr.flatMap(suffixes, (suffix) =>
            Arr.map(places, (place) => ({ suffix, place }))
          );
          const swapRuns = new Map(
            yield* Effect.forEach(
              swapCases,
              ({ suffix, place }) =>
                Effect.gen(function* () {
                  const label = `${place} ${suffix}`;
                  const depDir = path.join(
                    root,
                    "deps",
                    `modular-${place}-${Str.slice(1)(suffix)}`
                  );
                  fs.cpSync(path.join(root, "deps", "modular"), depDir, {
                    recursive: true,
                  });
                  const file = path.join(depDir, `Dep${suffix}`);
                  const honest = fs.readFileSync(file);
                  const flipped = Buffer.concat([honest, Buffer.from([0])]);
                  if (place === "host") fs.writeFileSync(file, flipped);
                  const result = yield* audit({
                    dir,
                    cache,
                    config: {
                      leanPaths: [depDir],
                      leanDeps: [{ root: "Dep", sha256, meta: true }],
                    },
                    beforeSpawn: (args) => {
                      if (place === "host" || !args.includes("build")) return;
                      const at = args.indexOf("LEAN_PATH") + 1;
                      const staged = path.join(
                        Str.split(path.delimiter)(args[at] ?? "")[1] ?? "",
                        `Dep${suffix}`
                      );
                      fs.rmSync(staged);
                      fs.writeFileSync(staged, flipped);
                    },
                  });
                  return [label, result] as const;
                }),
              {
                concurrency:
                  process.env["FORMAL_MUTANT_PLAN"] !== undefined ? 2 : 4,
              }
            )
          );
          const swapped = yield* exhaustive({
            axes: {
              suffix: suffixes,
              place: places,
            },
            prop: ({ suffix, place }) =>
              Effect.sync(() => {
                const label = `${place} ${suffix}`;
                const result = swapRuns.get(label);
                assert.isDefined(result, label);
                refused({
                  result,
                  code: place === "host" ? "unaudited-import" : "spoofing",
                  message:
                    place === "host"
                      ? /!= pinned/
                      : /External (?:olean|companion) changed during/,
                  label,
                });
              }),
          });
          assert.strictEqual(swapped._tag, "Passed", JSON.stringify(swapped));
        }),
    }),
  TIMEOUT
);

it.live(
  "admits a pinned library that runs code only as a declared meta root, and never runs it in the audit",
  () =>
    withFixture({
      deps: KEPT,
      run: (root, cache) =>
        Effect.gen(function* () {
          const { attempt } = attempting({ root, cache });
          const runs = new Map(
            yield* Effect.forEach(
              KEPT,
              (dep) =>
                Effect.gen(function* () {
                  const spawned: Array<string> = [];
                  const message = refused({
                    result: yield* attempt(dep, { meta: true }, (args) => {
                      if (args.includes("build")) spawned.push(dep);
                    }),
                    code: "unaudited-import",
                    message: /Unpinned external root Dep/,
                    label: dep,
                  });
                  assert.deepStrictEqual(spawned, [], dep);
                  const sha256 = pinIn(message);
                  const [meta, plain] = yield* Effect.all(
                    [
                      attempt(dep, { sha256, meta: true }),
                      attempt(dep, { sha256 }),
                    ],
                    {
                      concurrency:
                        KEPT.length === 1 ||
                        process.env["FORMAL_MUTANT_PLAN"] === undefined
                          ? 2
                          : 1,
                    }
                  );
                  return [dep, { sha256, meta, plain }] as const;
                }),
              {
                concurrency:
                  process.env["FORMAL_MUTANT_PLAN"] !== undefined ? 2 : 3,
              }
            )
          );
          const verdict = yield* exhaustive({
            axes: { dep: KEPT, kind: ["plain", "meta"] as const },
            prop: ({ dep, kind }) =>
              Effect.gen(function* () {
                const label = `${kind} ${dep}`;
                const run = runs.get(dep);
                assert.isDefined(run, label);
                const refusal = (kind === "plain" ? PLAIN : META)[dep];
                if (refusal !== undefined) {
                  const [code, message] = refusal;
                  refused({ result: run[kind], code, message, label });
                  return;
                }
                const receipt = yield* accepted({ result: run[kind], label });
                const own = Arr.filter(receipt.claims, (c) =>
                  Str.startsWith("Main.")(c.name)
                );
                assert.deepStrictEqual(
                  Arr.map(own, (c) => [c.name, c.status]),
                  [["Main.ok", "proven"]],
                  label
                );
                assert.strictEqual(
                  receipt.claims.length === own.length,
                  kind === "meta",
                  label
                );
                assert.isTrue(
                  Str.endsWith(
                    `(${run.sha256}); reused-loc=unmeasured${kind === "meta" ? `; meta-deps=Dep(${run.sha256})` : ""}`
                  )(own[0]?.evidence ?? ""),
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
  "strips executable entries only from modules under a declared meta root",
  () =>
    Effect.gen(function* () {
      const roots = ["Sample", "Other"] as const;
      const outputs = new Map(
        yield* Effect.forEach(
          roots,
          (root) => {
            const source = withMetaRoots({
              metaRoots: new Set([root]),
              source: Arr.join(
                [
                  driverSection([
                    "import Lean.Elab.Frontend",
                    "def derivedClasses",
                  ]),
                  "open Lean Elab",
                  driverSection(["def metaRoots", "def finalizeAudit"]),
                  `def entries (s : ImportState) : IO (Array Name) := do
  let some m := ((import_state% Lean.ImportState.moduleNameMap) s)[\`Sample]?
    | throw (IO.userError "missing Sample")
  return ((import_state% Lean.ImportedModule.parts) m).flatMap fun (d, _) => d.entries.map Prod.fst
def main : IO Unit := do
  initSearchPath (← findSysroot)
  let (_, loaded) ← withImporting <| (importModulesCore #[{module := \`Sample, importAll := true}]).run
  let before ← entries loaded
  let after ← entries (withoutLibraryCode loaded)
  IO.println (before.any fun n => (\`Lean.IR).isPrefixOf n)
  IO.println (after.any fun n => (\`Lean.IR).isPrefixOf n)
  IO.println (before == after)`,
                ],
                "\n"
              ),
            });
            return Effect.map(
              runDriverProbe({
                source,
                sample: "def double (n : Nat) : Nat := n + n\n",
              }),
              (out) => [root, out] as const
            );
          },
          { concurrency: 2 }
        )
      );
      const verdict = yield* exhaustive({
        axes: { root: roots },
        prop: ({ root }) =>
          Effect.sync(() => {
            const out = outputs.get(root);
            assert.isDefined(out, root);
            assert.deepStrictEqual(
              Str.split("\n")(Str.trim(out)),
              ["true", String(root !== "Sample"), String(root !== "Sample")],
              root
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
