import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { scanClosure } from "./lean-audit.ts";

const NO_LEAN = "/nonexistent/lake";

const removeDir = (dir: string) =>
  Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }));

it.live(
  "refuses supplied external dependency options that no module imports",
  () =>
    Effect.acquireUseRelease(
      Effect.sync(() => {
        const dir = fs.realpathSync(
          fs.mkdtempSync(path.join(os.tmpdir(), "assay-flags-"))
        );
        fs.writeFileSync(
          path.join(dir, "Plain.lean"),
          "def emit (x : Nat) : Nat := x\n"
        );
        return dir;
      }),
      (dir) =>
        Effect.gen(function* () {
          const gate = (
            extra: Partial<V.Lean4VerifierConfig>,
            emission?: V.ModuleDefinitionHoleGateInput["emission"]
          ) =>
            V.runModuleDefinitionHoleGate({
              config: {
                projectDir: dir,
                workspaceDir: dir,
                lakeCommand: NO_LEAN,
                ...extra,
              },
              request: {
                moduleName: "Plain",
                specHash: "unpinned",
                sourcePath: "Plain.lean",
              },
              targets: ["emit"],
              emission,
            }).pipe(Effect.provide(NodeServices.layer), Effect.result);
          const verdict = yield* checkTape({
            seed: 0x185b_0003,
            runs: 40,
            gen: (t) => ({
              deps: t.int(0, 2),
              paths: t.int(0, 2),
              reuse: t.int(0, 1) === 1,
              emptyLists: t.int(0, 1) === 1,
            }),
            prop: ({ deps, paths, reuse, emptyLists }) =>
              Effect.gen(function* () {
                const leanPaths = Arr.map(Arr.range(1, 2), (i) =>
                  path.join(dir, `lib${String(i)}`)
                ).slice(0, paths);
                const leanDeps =
                  leanPaths.length > 0 || reuse
                    ? Arr.map(Arr.range(1, 2), (i) => ({
                        root: `Ext${String(i)}`,
                      })).slice(0, deps)
                    : [];
                const supplied =
                  leanPaths.length > 0 || leanDeps.length > 0 || reuse;
                const result = yield* gate({
                  ...(leanPaths.length > 0 || emptyLists ? { leanPaths } : {}),
                  ...(leanDeps.length > 0 || emptyLists ? { leanDeps } : {}),
                  ...(reuse ? { oleanDir: dir, reuseOleans: true } : {}),
                });
                assert.isTrue(Result.isFailure(result));
                if (Result.isFailure(result))
                  assert.strictEqual(
                    /supplied external dependency options/u.test(
                      result.failure.message
                    ),
                    supplied,
                    result.failure.message
                  );
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          const artifactDigest = C.sha256Digest("artifact");
          const emissions = yield* checkTape({
            seed: 0x185b_0007,
            runs: 40,
            gen: (t) => ({
              badEntry: t.int(0, 1) === 1,
              seed: t.pick([-1, -7, 0.5, 0, 3] as const) ?? 0,
            }),
            prop: ({ badEntry, seed }) =>
              Effect.gen(function* () {
                const result = yield* gate(
                  {},
                  { entry: badEntry ? "a) b" : "emit", seed, artifactDigest }
                );
                assert.isTrue(Result.isFailure(result));
                if (Result.isFailure(result))
                  assert.strictEqual(
                    result.failure.message === "Invalid emission request",
                    badEntry || seed < 0 || seed === 0.5,
                    result.failure.message
                  );
              }),
          });
          assert.strictEqual(
            emissions._tag,
            "Passed",
            JSON.stringify(emissions)
          );
        }),
      removeDir
    ),
  60_000
);

it.live(
  "schedules every parsed import in an earlier compile wave",
  () =>
    Effect.acquireUseRelease(
      Effect.sync(() =>
        fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "assay-waves-")))
      ),
      (dir) =>
        Effect.gen(function* () {
          const spellings = [
            (m: string) => `import ${m}\n`,
            (m: string) => `import /- dependency -/ ${m}\n`,
            (m: string) => `import /- a /- nested -/ b -/${m}\n`,
            (m: string) => `import -- import Absent\n  ${m}\n`,
            (m: string) => `import\n\n${m}\n`,
            (m: string) => `public import ${m}\n`,
            (m: string) => `import all /- whole -/ ${m}\n`,
            (m: string) => `/- lead -/import ${m} `,
          ] as const;
          const nameOf = (i: number) => (i === 0 ? "Main" : `Dep${String(i)}`);
          const used = new Set<number>();
          const verdict = yield* checkTape({
            seed: 0x185b_0011,
            runs: 200,
            gen: (t) => {
              const size = t.int(2, 7);
              return Arr.makeBy(size, (i) =>
                Arr.flatMap(Arr.range(i + 1, size), (j) =>
                  j < size &&
                  (j === i + 1 ? t.int(0, 3) > 0 : t.int(0, 2) === 0)
                    ? [{ to: j, spelling: t.int(0, spellings.length - 1) }]
                    : []
                )
              );
            },
            prop: (graph) =>
              Effect.sync(() => {
                Arr.forEach(graph, (edges, i) => {
                  const header = Arr.map(edges, ({ to, spelling }) => {
                    used.add(spelling);
                    return spellings[spelling]?.(nameOf(to)) ?? "";
                  });
                  fs.writeFileSync(
                    path.join(dir, `${nameOf(i)}.lean`),
                    `${Arr.join(header, "")}\n/- import ${nameOf(i)} -/\n`
                  );
                });
                const { closure, waves } = scanClosure({
                  c: { workspaceDir: dir },
                  dir,
                  req: {
                    moduleName: "Main",
                    specHash: "unpinned",
                    sourcePath: "Main.lean",
                  },
                });
                const depthOf = (i: number): number =>
                  Arr.reduce(graph[i] ?? [], 0, (deepest, { to }) =>
                    Math.max(deepest, depthOf(to) + 1)
                  );
                const reached = new Set<number>();
                const reach = (i: number): void => {
                  reached.add(i);
                  for (const { to } of graph[i] ?? []) reach(to);
                };
                reach(0);
                assert.sameMembers(Arr.flatten(waves), [...closure]);
                assert.sameMembers([...closure], Arr.map([...reached], nameOf));
                for (const i of reached)
                  assert.include(waves[depthOf(i)] ?? [], nameOf(i));
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          assert.strictEqual(used.size, spellings.length);
        }),
      removeDir
    ),
  60_000
);
