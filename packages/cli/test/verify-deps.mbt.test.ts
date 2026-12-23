import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { runCli } from "../src/index.ts";
import { parseVerifyDeps } from "../src/verify-deps.ts";

const TIMEOUT = 60_000;
const HEX = Str.repeat(32)("ab");
const BUDGETS = [
  [undefined, undefined],
  ["1", 1],
  ["2200", 2200],
  ["5000", 5000],
  ["0", null],
  ["-1", null],
  ["1.5", null],
  ["1e3", null],
  ["0x10", null],
  [" 5", null],
  ["05", null],
  ["NaN", null],
  ["Infinity", null],
  ["9007199254740993", null],
] as const;
const DEPS = [
  ["Dep", { root: "Dep" }],
  [`Dep=sha256:${HEX}`, { root: "Dep", sha256: `sha256:${HEX}` }],
  ["Dep=", null],
  [`Dep=${HEX}`, null],
  [`Dep=sha256:${HEX}=`, null],
  ["Dep=sha256:AB", null],
] as const;

it.effect(
  "parses verify dependency options exactly or refuses them",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0x218_101,
        runs: 800,
        gen: (t) => ({
          budget: t.int(0, BUDGETS.length - 1),
          deps: Arr.makeBy(t.int(0, 2), () => t.int(0, DEPS.length - 1)),
          paths: Arr.makeBy(t.int(0, 2), (i) => `ext${String(i)}`),
          oleanDir: t.int(0, 1) === 1,
          reuseOleans: t.int(0, 1) === 1,
          show: t.int(0, 3) === 0,
        }),
        prop: ({ budget, deps, paths, oleanDir, reuseOleans, show }) =>
          Effect.sync(() => {
            const [raw, value] = BUDGETS[budget] ?? BUDGETS[0];
            const specs = Arr.map(deps, (d) => DEPS[d] ?? DEPS[0]);
            const external =
              paths.length + specs.length > 0 || oleanDir || reuseOleans;
            const faults = {
              show: show && external,
              pair: oleanDir !== reuseOleans,
              dep: Arr.some(specs, ([, want]) => want === null),
              budget: value === null,
            };
            const active = Arr.filter(
              ["show", "pair", "dep", "budget"] as const,
              (k) => faults[k]
            );
            seen.add(active.length === 0 ? "valid" : Arr.join(active, " "));
            const result = parseVerifyDeps({
              input: {
                leanPath: paths,
                leanDep: Arr.map(specs, ([text]) => text),
                oleanDir: oleanDir ? Option.some("out") : Option.none(),
                reuseOleans,
                maxTcbLoc: Option.fromUndefinedOr(raw),
              },
              cwd: "/work",
              show,
            });
            const label = JSON.stringify({ raw, specs, paths, active });
            assert.strictEqual(
              Result.isSuccess(result),
              active.length === 0,
              label
            );
            if (Result.isFailure(result)) return;
            assert.deepStrictEqual(
              result.success,
              {
                ...(paths.length === 0
                  ? {}
                  : {
                      leanPaths: Arr.map(paths, (p) => path.join("/work", p)),
                    }),
                ...(specs.length === 0
                  ? {}
                  : {
                      leanDeps: Arr.flatMap(specs, ([, want]) =>
                        want === null ? [] : [want]
                      ),
                    }),
                ...(oleanDir
                  ? { reuseOleans: true, oleanDir: "/work/out" }
                  : {}),
                ...(raw === undefined ? {} : { maxTcbLoc: value ?? 0 }),
              },
              label
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      for (const kind of ["valid", "show", "pair", "dep", "budget"])
        assert.isTrue(seen.has(kind), kind);
    }),
  TIMEOUT
);

const COMMANDS = {
  budget: [["--max-tcb-loc", "0"], /Invalid --max-tcb-loc: 0/],
  budgetSign: [["--max-tcb-loc", "-5"], /Invalid --max-tcb-loc: -5/],
  budgetMissing: [["--max-tcb-loc"], /Missing value: --max-tcb-loc/],
  pathMissing: [["--lean-path"], /Missing value: --lean-path/],
  digest: [["--lean-path", "x", "--lean-dep", "Dep=zz"], /Invalid --lean-dep/],
  reuseAlone: [["--reuse-oleans"], /must be used together/],
  dirAlone: [["--olean-dir", "x"], /must be used together/],
  show: [["--show", "--lean-path", "x"], /--show does not support/],
} as const;

it.effect(
  "rejects malformed verify dependency options as usage errors and documents them",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          command: [
            "budget",
            "budgetSign",
            "budgetMissing",
            "pathMissing",
            "digest",
            "reuseAlone",
            "dirAlone",
            "show",
          ] as const,
        },
        prop: ({ command }) =>
          Effect.gen(function* () {
            const [args, message] = COMMANDS[command];
            const result = yield* Effect.result(
              runCli(["verify", "Main", ...args])
            );
            assert.isTrue(Result.isFailure(result), command);
            if (Result.isSuccess(result)) return;
            assert.strictEqual(result.failure.code, "usage", command);
            assert.match(result.failure.message, message, command);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      const missing = yield* runCli([
        "verify",
        "Main",
        "--cwd",
        import.meta.dirname,
        "--project",
        ".",
        "--lean-path",
        "absent",
      ]);
      assert.strictEqual(missing.exitCode, 2);
      assert.include(
        missing.output,
        `does not exist: ${path.join(import.meta.dirname, "absent")}`
      );
      const help = yield* runCli(["verify", "--help"]);
      for (const flag of [
        "--lean-path",
        "--lean-dep",
        "--olean-dir",
        "--reuse-oleans",
        "--max-tcb-loc",
      ])
        assert.include(help.output, flag);
    }).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);
