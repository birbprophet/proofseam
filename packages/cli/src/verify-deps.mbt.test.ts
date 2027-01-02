import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import { runCli } from "./index.ts";
import { parseVerifyDeps } from "./verify-deps.ts";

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
      const runs = 4_000;
      let expectedSuccess = 0;
      let completedSuccess = 0;
      let expectedFailure = 0;
      let completedFailure = 0;
      const verdict = yield* checkTape({
        seed: 0x218_101,
        runs,
        gen: (t) => ({
          budget: t.int(0, BUDGETS.length - 1),
          deps: Arr.makeBy(t.int(0, 2), () => t.int(0, DEPS.length - 1)),
          metas: Arr.makeBy(t.int(0, 1), () => t.int(0, DEPS.length - 1)),
          paths: Arr.makeBy(t.int(0, 2), (i) => `ext${String(i)}`),
          oleanDir: t.int(0, 1) === 1,
          reuseOleans: t.int(0, 1) === 1,
          show: t.int(0, 3) === 0,
        }),
        prop: ({ budget, deps, metas, paths, oleanDir, reuseOleans, show }) =>
          Effect.sync(() => {
            const [raw, value] = BUDGETS[budget] ?? BUDGETS[0];
            const plain = Arr.map(deps, (d) => DEPS[d] ?? DEPS[0]);
            const meta = Arr.map(metas, (d) => DEPS[d] ?? DEPS[0]);
            const specs = [...plain, ...meta];
            const unpinned = Arr.some(
              specs,
              ([, want]) => want !== null && !("sha256" in want)
            );
            const faults = {
              show: show && unpinned,
              pair: oleanDir !== reuseOleans,
              dep: Arr.some(specs, ([, want]) => want === null),
              budget: value === null,
            };
            const active = Arr.filter(
              ["show", "pair", "dep", "budget"] as const,
              (k) => faults[k]
            );
            const isValid = active.length === 0;
            if (isValid) expectedSuccess += 1;
            else expectedFailure += 1;
            const result = parseVerifyDeps({
              input: {
                leanPath: paths,
                leanDep: Arr.map(plain, ([text]) => text),
                leanMetaDep: Arr.map(meta, ([text]) => text),
                oleanDir: oleanDir ? Option.some("out") : Option.none(),
                reuseOleans,
                maxTcbLoc: Option.fromUndefinedOr(raw),
              },
              cwd: "/work",
              show,
            });
            const label = JSON.stringify({ raw, specs, paths, active });
            assert.strictEqual(Result.isSuccess(result), isValid, label);
            if (Result.isSuccess(result)) {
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
                        leanDeps: [
                          ...Arr.flatMap(plain, ([, want]) =>
                            want === null ? [] : [want]
                          ),
                          ...Arr.flatMap(meta, ([, want]) =>
                            want === null ? [] : [{ ...want, meta: true }]
                          ),
                        ],
                      }),
                  ...(oleanDir
                    ? { reuseOleans: true, oleanDir: "/work/out" }
                    : {}),
                  ...(raw === undefined ? {} : { maxTcbLoc: value ?? 0 }),
                },
                label
              );
              completedSuccess += 1;
              seen.add("valid");
              if (show && specs.length > 0) seen.add("shown");
              if (meta.length > 0) seen.add("meta");
              if (paths.length > 0) seen.add("paths");
              if (oleanDir) seen.add("olean");
              if (raw !== undefined) seen.add("budgetValue");
            } else {
              completedFailure += 1;
              seen.add(Arr.join(active, " "));
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAbove(expectedSuccess, 0);
      assert.isAbove(expectedFailure, 0);
      assert.strictEqual(completedSuccess, expectedSuccess);
      assert.strictEqual(completedFailure, expectedFailure);
      assert.strictEqual(completedSuccess + completedFailure, runs);
      for (const kind of [
        "valid",
        "shown",
        "meta",
        "paths",
        "olean",
        "budgetValue",
        "show",
        "pair",
        "dep",
        "budget",
      ])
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
  metaDigest: [
    ["--lean-path", "x", "--lean-meta-dep", "Dep=zz"],
    /Invalid --lean-meta-dep digest/,
  ],
  metaMissing: [["--lean-meta-dep"], /Missing value: --lean-meta-dep/],
  metaShow: [
    ["--show", "--lean-path", "x", "--lean-meta-dep", "Dep"],
    /--show does not support unpinned/,
  ],
  reuseAlone: [["--reuse-oleans"], /must be used together/],
  dirAlone: [["--olean-dir", "x"], /must be used together/],
  show: [
    ["--show", "--lean-path", "x", "--lean-dep", "Dep"],
    /--show does not support unpinned/,
  ],
  forbidEmpty: [["--forbid-decl", "Seam.a,,b"], /Empty name in --forbid-decl/],
  forbidMissing: [["--forbid-decl"], /Missing value: --forbid-decl/],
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
            "metaDigest",
            "metaMissing",
            "metaShow",
            "reuseAlone",
            "dirAlone",
            "show",
            "forbidEmpty",
            "forbidMissing",
          ] as const,
        },
        prop: ({ command }) =>
          Effect.gen(function* () {
            const [args, message] = COMMANDS[command];
            const result = yield* Effect.result(
              runCli(["verify", "Main", ...args])
            );
            assert(Result.isFailure(result), command);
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
      const forbidden = yield* exhaustive({
        axes: {
          show: [false, true] as const,
          name: ["sorryAx", "Seam.a"] as const,
        },
        prop: ({ show, name }) =>
          Effect.gen(function* () {
            const label = `${String(show)} ${name}`;
            const result = yield* runCli([
              "verify",
              "Main",
              "--cwd",
              import.meta.dirname,
              "--project",
              ".",
              ...(show ? ["--show"] : []),
              "--forbid-decl",
              name,
            ]);
            assert.strictEqual(result.exitCode, 2, label);
            assert.strictEqual(
              Str.includes("Always refused")(result.output),
              name === "sorryAx",
              `${label} ${result.output}`
            );
          }),
      });
      assert.strictEqual(forbidden._tag, "Passed", JSON.stringify(forbidden));
      const help = yield* runCli(["verify", "--help"]);
      for (const flag of [
        "--lean-path",
        "--lean-dep",
        "--lean-meta-dep",
        "--olean-dir",
        "--reuse-oleans",
        "--max-tcb-loc",
        "--forbid-decl",
      ])
        assert.include(help.output, flag);
    }).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);
