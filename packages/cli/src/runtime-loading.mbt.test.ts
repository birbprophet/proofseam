import { execFileSync, spawnSync } from "node:child_process";
import * as fs from "node:fs";
import { registerHooks, syncBuiltinESMExports } from "node:module";
import * as path from "node:path";
import util from "node:util";

import { assert, it } from "@effect/vitest";
import { parseCliArgs } from "@milkenjoyer/formal/cli";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as Z3 from "z3-solver";
import { init, Z3_lbool } from "z3-solver";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import {
  delegateFormalCli,
  formalOptions,
  HELP,
  isFormalHelp,
} from "./formal-runner.ts";
import {
  cli,
  FORMAL_HELP_PREFIXES,
  FORMAL_HELP_SUFFIXES,
  nativeCommands,
  omitted,
  OPENTUI_PARTS,
  options,
  packedScenarios,
  probeLibrary,
  readInstalledPin,
  runtimeLoadingOps,
} from "./runtime-loading/fixtures.fake.ts";
import { checkVersion, recordedVersion, solverAbi } from "./runtime.ts";
import { makeZ3Runner } from "./stateful-drift.ts";
import { loadHost } from "./tui-host.ts";
import { prepareTerminal, ProofseamWatchTui } from "./tui.ts";

const { installPacked } = runtimeLoadingOps;

it.live(
  "formal help selection agrees with the installed parser across flag combinations",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          prefix: FORMAL_HELP_PREFIXES,
          suffix: FORMAL_HELP_SUFFIXES,
        },
        prop: ({ prefix, suffix }) =>
          Effect.sync(() => {
            const args = [...prefix, ...suffix];
            assert.strictEqual(
              isFormalHelp(args),
              parseCliArgs(args)._tag === "Help",
              JSON.stringify(args)
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.live("only explicit Z3 false establishes unsatisfiability", () =>
  Effect.gen(function* () {
    const api = yield* Effect.promise(() => init());
    const verdict = yield* exhaustive({
      axes: { status: [Z3_lbool.Z3_L_FALSE, Z3_lbool.Z3_L_UNDEF, -2, 2, 3] },
      prop: ({ status }) =>
        Effect.gen(function* () {
          const runner = makeZ3Runner(() =>
            Promise.resolve({
              ...api,
              Z3: {
                ...api.Z3,
                optimize_check: () => Promise.resolve(Number(status)),
              },
            })
          );
          const result = yield* Effect.result(
            runner("(assert false)", 1, 60_000, String)
          );
          if (status === Z3_lbool.Z3_L_FALSE)
            assert.deepStrictEqual(result, R.succeed(null));
          else {
            assert.isTrue(R.isFailure(result));
            if (R.isFailure(result))
              assert.include(result.failure, "Z3 unknown");
          }
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  })
);

it.live(
  "packed CLI runs lightweight commands and refuses missing formal",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const { consumer, name, version, bin } = installPacked(dir, new Set());
        for (const pkg of omitted)
          assert.isFalse(
            fs.existsSync(path.join(consumer, "node_modules", pkg))
          );
        putFile(consumer)("value.ts", "export const value = 1;\n");
        putFile(consumer)("specs.json", "{}");
        const shape = { x: { min: 0, max: 1 } };
        putFile(consumer)(
          "migration.json",
          JSON.stringify({
            kind: "migration",
            seamId: "example",
            base: shape,
            head: shape,
          })
        );
        putFile(consumer)(
          "keyed.json",
          JSON.stringify({
            kind: "keyed-isolation",
            seamId: "slim-keyed",
            initialState: { a: 1, b: 2 },
            steps: [{ targetKey: "a", event: {}, state: { a: 2, b: 2 } }],
          })
        );
        const verdict = yield* exhaustive({
          axes: {
            scenario: packedScenarios({ version, help: HELP }),
          },
          prop: ({ scenario }) =>
            Effect.sync(() => {
              const result = spawnSync(
                process.execPath,
                [
                  path.join("node_modules", name, bin.proofseam),
                  ...scenario.args,
                ],
                options(consumer)
              );
              assert.isUndefined(result.error);
              if (scenario.args[0] === "formal" && scenario.code === 0)
                assert.strictEqual(result.stdout, HELP);
              assert.strictEqual(result.status, scenario.code, result.stderr);
              assert.include(
                scenario.args[0] === "formal" && scenario.code === 1
                  ? result.stderr
                  : result.stdout,
                scenario.match
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        yield* probeLibrary({ consumer, name, includeTui: false });
      })
    ),
  { timeout: 120_000 }
);

it.live(
  "formal help documents the installed option grammar and short flag",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { flag: ["-h", "--help"] },
        prop: ({ flag }) =>
          Effect.sync(() => {
            const original = util.parseArgs;
            const parsed: unknown[] = [];
            try {
              util.parseArgs = (config) => {
                parsed.push(config?.options);
                return original(config);
              };
              syncBuiltinESMExports();
              assert.strictEqual(parseCliArgs([flag])._tag, "Help");
            } finally {
              util.parseArgs = original;
              syncBuiltinESMExports();
            }
            assert.deepStrictEqual(parsed, [formalOptions]);
            assert.strictEqual(formalOptions.help.short, "h");
            for (const key of Rec.keys(formalOptions))
              assert.include(HELP, `--${key}`);
            for (const text of [
              "-h, --help",
              "doctor",
              "FORMAL_SINCE",
              "scope checks",
              "run shard",
              "invariant mutation",
            ])
              assert.include(HELP, text);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.live("terminal modules resolve synchronously from the component", () =>
  Effect.gen(function* () {
    const verdict = yield* exhaustive({
      axes: { feature: ["vocabulary", "commands", "subscriptions"] as const },
      prop: ({ feature }) =>
        Effect.sync(() => {
          const loaded = R.try(prepareTerminal);
          assert.isTrue(R.isSuccess(loaded), String(R.getFailure(loaded)));
          if (R.isSuccess(loaded)) {
            assert.isDefined(loaded.success[feature]);
            assert.strictEqual(ProofseamWatchTui.elements?.name, "opentui");
          }
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  })
);

it.live(
  "terminal preflight rejects each failed binding before host startup",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { part: OPENTUI_PARTS },
        prop: ({ part }) =>
          Effect.promise(async () => {
            const request = `@effect/ui-opentui/${part}`;
            const hooks = registerHooks({
              resolve(specifier, context, next) {
                if (specifier === request)
                  throw new Error(`unavailable ${part}`);
                return next(specifier, context);
              },
            });
            try {
              const refusal = await loadHost().then(
                () => "",
                (cause: unknown) => String(cause)
              );
              assert.include(refusal, `unavailable ${part}`);
              assert.include(refusal, "npm install @effect/ui-opentui@");
            } finally {
              hooks.deregister();
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.live(
  "formal delegates restore the caller status across generated interleavings",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          initial: [0, 9],
          first: [0, 1, 2, undefined],
          second: [2, undefined, 0],
        },
        prop: ({ initial, first, second }) =>
          Effect.acquireUseRelease(
            Effect.sync(() => {
              const saved = process.exitCode;
              process.exitCode = initial;
              return saved;
            }),
            () =>
              Effect.gen(function* () {
                let active = 0;
                let peak = 0;
                const results = yield* Effect.all(
                  A.map([first, second], (status) =>
                    Effect.result(
                      delegateFormalCli(async () => {
                        active += 1;
                        peak = Math.max(peak, active);
                        await Promise.resolve();
                        if (status !== undefined) process.exitCode = status;
                        active -= 1;
                      })(["doctor"])
                    )
                  ),
                  { concurrency: "unbounded" }
                );
                assert.strictEqual(peak, 1);
                assert.strictEqual(process.exitCode, initial);
                assert.deepStrictEqual(
                  A.map(results, (r) =>
                    R.isSuccess(r) ? r.success : "refused"
                  ),
                  [first ?? "refused", second ?? "refused"]
                );
              }),
            (saved) =>
              Effect.sync(() => {
                process.exitCode = saved;
              })
          ),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.live("only the installed pins and documented solver ABI are accepted", () =>
  Effect.gen(function* () {
    const verdict = yield* exhaustive({
      axes: {
        pkg: [
          "@effect/ui-opentui",
          "@milkenjoyer/formal",
          "spock-cli",
          "z3-solver",
        ] as const,
        version: ["installed", "0.0.1", "99.0.0", "invalid"],
        flag: ["Z3_L_FALSE", "Z3_L_UNDEF", "Z3_L_TRUE"] as const,
        value: [-1, 0, 1, undefined, 2],
      },
      prop: ({ pkg, version, flag, value }) =>
        Effect.sync(() => {
          const pin = readInstalledPin(pkg);
          const found = version === "installed" ? pin : version;
          const checked = R.try(() => checkVersion(pkg)(found));
          assert.strictEqual(R.isSuccess(checked), found === pin);
          if (R.isFailure(checked)) {
            assert.include(String(checked.failure), found);
            assert.include(
              String(checked.failure),
              `npm install ${pkg}@${pin}`
            );
          }
          const result = R.try(() =>
            solverAbi({ ...Z3, Z3_lbool: { ...Z3_lbool, [flag]: value } })
          );
          assert.strictEqual(
            R.isSuccess(result),
            value === { Z3_L_FALSE: -1, Z3_L_UNDEF: 0, Z3_L_TRUE: 1 }[flag]
          );
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  })
);

it.live("native runtime records require each supported version", () =>
  Effect.gen(function* () {
    const verdict = yield* exhaustive({
      axes: {
        pkg: [
          "@milkenjoyer/formal",
          "spock-cli",
          "z3-solver",
          "@effect/ui-opentui",
        ] as const,
        record: [
          "installed",
          "absent",
          "empty",
          "old",
          "new",
          "malformed",
        ] as const,
      },
      prop: ({ pkg, record }) =>
        Effect.sync(() => {
          const pin = readInstalledPin(pkg);
          const values = {
            installed: pin,
            empty: "",
            old: "0.0.1",
            new: "99.0.0",
            malformed: 1,
          };
          const versions = record === "absent" ? {} : { [pkg]: values[record] };
          const result = R.try(() => recordedVersion(pkg)(versions));
          assert.strictEqual(R.isSuccess(result), record === "installed");
          if (R.isFailure(result))
            assert.include(String(result.failure), `npm install ${pkg}@${pin}`);
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  })
);

it.live(
  "standalone native commands match the packed CLI outside the installation",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const { consumer, name, bin, version } = installPacked(dir, omitted);
        const packed = path.join(consumer, "node_modules", name, bin.proofseam);
        const native = path.join(dir, "bin", "proofseam");
        const fixture = path.join(dir, "project");
        const put = putFile(fixture);
        put("specs.json", "{}");
        const shape = { x: { min: 0, max: 1 } };
        put(
          "m.json",
          JSON.stringify({
            kind: "migration",
            seamId: "example",
            base: shape,
            head: shape,
          })
        );
        execFileSync("git", ["init", "-q"], options(fixture));
        execFileSync("git", ["add", "specs.json", "m.json"], options(fixture));
        execFileSync(
          "bun",
          [path.join(cli, "../ops/src/compile-native.ts"), "--outfile", native],
          options(cli)
        );
        for (const folder of [fixture, path.dirname(native), dir])
          assert.isFalse(fs.existsSync(path.join(folder, "node_modules")));
        const verdict = yield* exhaustive({
          axes: { command: nativeCommands(version) },
          prop: ({ command }) =>
            Effect.sync(() => {
              const expected = spawnSync(
                process.execPath,
                [packed, ...command.args],
                options(fixture)
              );
              const actual = spawnSync(native, command.args, options(fixture));
              for (const result of [expected, actual]) {
                assert.isUndefined(result.error);
                assert.strictEqual(result.status, 0, result.stderr);
                assert.include(result.stdout + result.stderr, command.match);
              }
              assert.strictEqual(actual.stdout, expected.stdout);
              assert.strictEqual(actual.stderr, expected.stderr);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        yield* probeLibrary({ consumer, name, includeTui: true });
      })
    ),
  { timeout: 120_000 }
);
