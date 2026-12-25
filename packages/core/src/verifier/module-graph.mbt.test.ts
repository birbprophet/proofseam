import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import type * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";

import { exhaustive } from "../exhaustive.fake.ts";
import {
  accepted,
  audit,
  project,
  refused,
  TIMEOUT,
  withFixture,
} from "./olean-harness.fake.ts";

const LEAVES = Arr.makeBy(5, (i) => `Graph.M${String(i)}`);
const GRAPH_CAP_MIB = 1_536;
const SHAPES = ["chain", "wide"] as const;
const IMPORTS = {
  chain: (i: number) => (i === 0 ? [] : LEAVES.slice(i - 1, i)),
  wide: () => [],
} as const;
const ROOTS = { chain: LEAVES.slice(-1), wide: LEAVES } as const;
const importing = (modules: ReadonlyArray<string>, body: string) =>
  Arr.join([...Arr.map(modules, (m) => `import ${m}`), body, ""], "\n");

it.live(
  "verifies module graphs under a memory cap that one long-lived worker would exceed",
  () =>
    withFixture({
      deps: [],
      run: (root, cache) =>
        Effect.gen(function* () {
          const verdict = yield* exhaustive({
            axes: { shape: SHAPES },
            prop: ({ shape }) =>
              Effect.gen(function* () {
                const leaves = Arr.map(
                  LEAVES,
                  (m, i) =>
                    [
                      m,
                      importing(
                        IMPORTS[shape](i),
                        `theorem ${m}.ok (n : Nat) : n + ${String(i)} = ${String(i)} + n := Nat.add_comm n ${String(i)}`
                      ),
                    ] as const
                );
                const dir = project({
                  root,
                  name: shape,
                  files: {
                    ...Rec.fromEntries(leaves),
                    Graph: importing(
                      ROOTS[shape],
                      "theorem Graph.ok : 1 = 1 := rfl"
                    ),
                    Main: importing(
                      ["Graph"],
                      "theorem Main.ok : 1 = 1 := rfl"
                    ),
                  },
                });
                const builds: Array<string> = [];
                const replays: Array<string> = [];
                const result = yield* audit({
                  dir,
                  cache,
                  memoryMaxMiB: GRAPH_CAP_MIB,
                  beforeSpawn: (args) => {
                    const last = args[args.length - 1] ?? "";
                    if (args.includes("build")) builds.push(last);
                    if (args.includes("replay")) replays.push(last);
                  },
                });
                const receipt = yield* accepted({ result, label: shape });
                assert.deepStrictEqual(
                  builds,
                  [...LEAVES, "Graph", "Main"],
                  shape
                );
                assert.deepStrictEqual(replays, ["Graph"], shape);
                assert.strictEqual(
                  receipt.theoremCount,
                  LEAVES.length + 2,
                  shape
                );
                assert.isTrue(
                  Arr.every(receipt.claims, (c) => c.status === "proven"),
                  shape
                );
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          const blamed = yield* exhaustive({
            axes: { broken: ["Graph", "Main"] as const },
            prop: ({ broken }) =>
              Effect.gen(function* () {
                const proof = (m: string) => (m === broken ? "id" : "rfl");
                refused({
                  result: yield* audit({
                    dir: project({
                      root,
                      name: `broken-${broken}`,
                      files: {
                        "Graph.M0": "theorem Graph.M0.ok : 1 = 1 := rfl\n",
                        Graph: `import Graph.M0\ntheorem Graph.ok : 1 = 1 := ${proof("Graph")}\n`,
                        Main: `import Graph\ntheorem Main.ok : 1 = 1 := ${proof("Main")}\n`,
                      },
                    }),
                    cache,
                  }),
                  code: "process-failed",
                  message:
                    broken === "Graph"
                      ? /lean build failed in Graph: /
                      : /lean build failed in Main: /,
                  label: broken,
                });
              }),
          });
          assert.strictEqual(blamed._tag, "Passed", JSON.stringify(blamed));
        }),
    }),
  TIMEOUT
);

it.live(
  "refuses a forged module whether or not it has submodules",
  () =>
    withFixture({
      deps: ["forgedParent", "forged"],
      run: (root, cache) =>
        Effect.gen(function* () {
          const verdict = yield* exhaustive({
            axes: { dep: ["forgedParent", "forged"] as const },
            prop: ({ dep }) =>
              Effect.gen(function* () {
                const parent = dep === "forgedParent";
                const dir = project({
                  root,
                  name: `use-${dep}`,
                  files: {
                    Main: importing(
                      parent ? ["Dep", "Dep.Child"] : ["Dep"],
                      "theorem Main.ok : 1 = 1 := rfl"
                    ),
                  },
                });
                const attempt = (pin: Omit<V.LeanDependency, "root">) =>
                  audit({
                    dir,
                    cache,
                    config: {
                      leanPaths: [path.join(root, "deps", dep)],
                      leanDeps: [{ root: "Dep", ...pin }],
                    },
                  });
                const message = refused({
                  result: yield* attempt({}),
                  code: "unaudited-import",
                  message: /Unpinned external root/,
                  label: dep,
                });
                const pin = /sha256:[0-9a-f]{64}/u.exec(message)?.[0] ?? "";
                refused({
                  result: yield* attempt({
                    sha256: C.Sha256Digest.make(pin),
                  }),
                  code: "process-failed",
                  message: parent
                    ? /kernel replay failed/
                    : /leanchecker failed: (?!Exited$)/,
                  label: dep,
                });
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        }),
    }),
  TIMEOUT
);
