import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import * as W from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { withConsumer } from "../consumer-harness.fake.ts";
import { runCli } from "../index.ts";
import { callMcpTool } from "../mcp.ts";
import {
  analyzeScopeOps,
  decodeAnalysis,
  disclosed,
  LOUD,
  LOUD_FILES,
  reportOf,
  SOURCES,
} from "./fixtures.fake.ts";

const { analyze, configure, disclosure, flags, plant } = analyzeScopeOps;

const INCLUDES = {
  absent: { globs: undefined, files: SOURCES },
  lib: {
    globs: ["lib/**"],
    files: ["lib/calc.ts", "lib/clock.ts", "lib/deep/id.ts"],
  },
  shallow: { globs: ["lib/*.ts"], files: ["lib/calc.ts", "lib/clock.ts"] },
  union: {
    globs: ["app/*", "lib/calc.ts"],
    files: ["app/ui.ts", "lib/calc.ts"],
  },
  typo: { globs: ["lib/**", "lbi/**"], files: [] },
} as const;
const EXCLUDES = {
  absent: { globs: undefined, files: [] },
  app: { globs: ["app/**"], files: ["app/ui.ts"] },
  loud: {
    globs: ["**/clock.ts", "**/id.ts"],
    files: ["lib/clock.ts", "lib/deep/id.ts"],
  },
  idle: { globs: ["none/**"], files: [] },
  all: { globs: ["**"], files: SOURCES },
} as const;
const INCLUDE_KEYS = ["absent", "lib", "shallow", "union", "typo"] as const;
const EXCLUDE_KEYS = ["absent", "app", "loud", "idle", "all"] as const;

export const registerScopeMatrixTests = () => {
  it.live(
    "flags, config, check, MCP, and the witness command scan the same files and refuse an empty scope",
    () =>
      withConsumer((dir) =>
        Effect.gen(function* () {
          const vias = [
            "flags",
            "config",
            "override",
            "mcp",
            "witness",
          ] as const;
          const completedMcpRefused = new Set<string>();
          const completedMcpAccepted = new Set<string>();
          const completedWitnessRefused = new Set<string>();
          const completedWitnessAccepted = new Set<string>();
          const completedConfigCheckAccepted = new Set<string>();
          const completedCliRefused = new Set<string>();
          const completedCliAccepted = new Set<string>();
          const verdict = yield* exhaustive({
            axes: {
              include: INCLUDE_KEYS,
              exclude: EXCLUDE_KEYS,
              via: vias,
            },
            prop: ({ include, exclude, via }) =>
              Effect.gen(function* () {
                const key = `${include}:${exclude}:${via}`;
                const cwd = plant(dir);
                const [inc, exc] = [INCLUDES[include], EXCLUDES[exclude]];
                const scoped =
                  inc.globs !== undefined || exc.globs !== undefined;
                const files = Arr.filter(
                  Arr.fromIterable<string>(inc.files),
                  (f) => !Arr.some(exc.files, (x) => x === f)
                );
                const refused = include === "typo" || files.length === 0;
                const loud = Arr.filter(files, (f) => LOUD_FILES.includes(f));
                const scope = {
                  ...(inc.globs === undefined ? {} : { include: inc.globs }),
                  ...(exc.globs === undefined ? {} : { exclude: exc.globs }),
                };
                const args = [
                  ...flags("include", inc.globs),
                  ...flags("exclude", exc.globs),
                ];
                if (via === "mcp") {
                  const called = yield* Effect.fromResult(
                    yield* callMcpTool("proofseam_analyze", { cwd, ...scope })
                  );
                  assert.strictEqual(called.isError, refused);
                  if (!refused) {
                    assert.strictEqual(
                      called.structuredContent["scannedFiles"],
                      files.length
                    );
                    completedMcpAccepted.add(key);
                  } else {
                    completedMcpRefused.add(key);
                  }
                  return;
                }
                if (via === "witness") {
                  const ran = yield* Effect.result(
                    W.runCli(["analyze", "--cwd", cwd, ...args])
                  );
                  assert.strictEqual(Result.isFailure(ran), refused);
                  if (Result.isSuccess(ran)) {
                    assert.strictEqual(
                      ran.success.exitCode,
                      loud.length === 0 ? 0 : 2
                    );
                    const shown = disclosure(scope, files.length);
                    assert.deepStrictEqual(
                      disclosed(ran.success.output),
                      shown
                    );
                    for (const file of SOURCES)
                      assert.strictEqual(
                        Str.includes(` ${file}:`)(ran.success.output),
                        loud.includes(file),
                        ran.success.output
                      );
                    const json = yield* W.runCli([
                      "analyze",
                      "--json",
                      "--cwd",
                      cwd,
                      ...args,
                    ]);
                    assert.strictEqual(json.exitCode, ran.success.exitCode);
                    const analysis = yield* decodeAnalysis(json.output);
                    assert.strictEqual(analysis.ok, loud.length === 0);
                    assert.strictEqual(analysis.scannedFiles, files.length);
                    assert.deepStrictEqual(
                      analysis.scope,
                      scoped ? scope : undefined
                    );
                    assert.deepStrictEqual(
                      Arr.map(analysis.findings, (f) => f.file),
                      loud
                    );
                    assert.strictEqual(
                      Arr.join([analysis.message, ...shown], "\n"),
                      ran.success.output
                    );
                    completedWitnessAccepted.add(key);
                  } else {
                    completedWitnessRefused.add(key);
                  }
                  return;
                }
                if (via === "config") configure(cwd, scope);
                if (via === "override")
                  configure(cwd, {
                    ...(inc.globs === undefined
                      ? {}
                      : { include: ["none/**"] }),
                    ...(exc.globs === undefined ? {} : { exclude: ["**"] }),
                  });
                const ran = yield* analyze(cwd, via === "config" ? [] : args);
                if (via === "config") {
                  const check = yield* runCli(["check", "--cwd", cwd]);
                  const tier = Arr.findFirst(
                    check.check?.tiers ?? [],
                    (t) => t.tier === "witness"
                  );
                  assert.strictEqual(
                    tier._tag === "Some" ? tier.value.exitCode : -1,
                    refused ? 1 : Math.min(loud.length, 1) * 2,
                    check.output
                  );
                  if (!refused && tier._tag === "Some") {
                    const shown = disclosure(scope, files.length);
                    assert.deepStrictEqual(disclosed(check.output), shown);
                    assert.strictEqual(tier.value.note, shown[0]);
                    const analysis = yield* Schema.decodeUnknownEffect(
                      W.AnalysisReport
                    )(tier.value.report);
                    assert.strictEqual(analysis.scannedFiles, files.length);
                    assert.strictEqual(analysis.scope === undefined, !scoped);
                    const json = yield* runCli([
                      "check",
                      "--json",
                      "--cwd",
                      cwd,
                    ]);
                    for (const line of shown) assert.include(json.output, line);
                    completedConfigCheckAccepted.add(key);
                  }
                }
                if (refused) {
                  assert.isTrue(Result.isFailure(ran));
                  if (Result.isFailure(ran)) {
                    assert.strictEqual(ran.failure.code, "usage");
                    completedCliRefused.add(key);
                  }
                  return;
                }
                const report = yield* reportOf(ran);
                assert.strictEqual(report.scannedFiles, files.length);
                assert.deepStrictEqual(
                  Arr.map(report.findings, (f) => f.file),
                  loud
                );
                assert.strictEqual(report.ok, loud.length === 0);
                assert.deepStrictEqual(
                  report.scope,
                  scoped
                    ? {
                        ...(inc.globs === undefined
                          ? {}
                          : { include: [...inc.globs] }),
                        ...(exc.globs === undefined
                          ? {}
                          : { exclude: [...exc.globs] }),
                      }
                    : undefined
                );
                completedCliAccepted.add(key);
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          const allCells = Arr.flatMap(INCLUDE_KEYS, (include) =>
            Arr.flatMap(EXCLUDE_KEYS, (exclude) => {
              const files = Arr.filter(
                Arr.fromIterable<string>(INCLUDES[include].files),
                (f) => !Arr.some(EXCLUDES[exclude].files, (x) => x === f)
              );
              const refused = include === "typo" || files.length === 0;
              return Arr.map(vias, (via) => ({
                key: `${include}:${exclude}:${via}`,
                via,
                refused,
              }));
            })
          );
          const keysWhere = (pred: (c: (typeof allCells)[number]) => boolean) =>
            Arr.map(Arr.filter(allCells, pred), (c) => c.key);
          assert.sameMembers(
            [...completedMcpRefused],
            keysWhere((c) => c.via === "mcp" && c.refused)
          );
          assert.sameMembers(
            [...completedMcpAccepted],
            keysWhere((c) => c.via === "mcp" && !c.refused)
          );
          assert.sameMembers(
            [...completedWitnessRefused],
            keysWhere((c) => c.via === "witness" && c.refused)
          );
          assert.sameMembers(
            [...completedWitnessAccepted],
            keysWhere((c) => c.via === "witness" && !c.refused)
          );
          assert.sameMembers(
            [...completedConfigCheckAccepted],
            keysWhere((c) => c.via === "config" && !c.refused)
          );
          assert.sameMembers(
            [...completedCliRefused],
            keysWhere(
              (c) => c.via !== "mcp" && c.via !== "witness" && c.refused
            )
          );
          assert.sameMembers(
            [...completedCliAccepted],
            keysWhere(
              (c) => c.via !== "mcp" && c.via !== "witness" && !c.refused
            )
          );
        })
      ).pipe(Effect.provide(NodeServices.layer)),
    { timeout: 60_000 }
  );

  it.live(
    "check repeats globs and file names verbatim even when they read like timings",
    () =>
      withConsumer((dir) =>
        Effect.gen(function* () {
          const verdict = yield* exhaustive({
            axes: {
              verb: ["generated", "dir"] as const,
              time: ["2s", "150ms", "1.5 s", "7 ms"] as const,
              field: ["include", "exclude"] as const,
              loud: [false, true] as const,
            },
            prop: ({ verb, time, field, loud }) =>
              Effect.gen(function* () {
                const name = `${verb} in ${time}`;
                const file = `${name}/a in ${time}.ts`;
                const other = `kept in ${time}.ts`;
                const content = loud ? LOUD : "export const calm = 1;\n";
                const cwd = plant(dir, { [file]: content, [other]: content });
                const scope = { [field]: [`${name}/**`] };
                configure(cwd, scope);
                const direct = yield* W.runCli([
                  "analyze",
                  "--cwd",
                  cwd,
                  `--${field}`,
                  `${name}/**`,
                ]);
                const check = yield* runCli(["check", "--cwd", cwd]);
                const tier = yield* Effect.fromOption(
                  Arr.findFirst(
                    check.check?.tiers ?? [],
                    (t) => t.tier === "witness"
                  )
                );
                const shown = disclosure(scope, 1);
                assert.strictEqual(tier.ok, !loud);
                assert.strictEqual(tier.summary, direct.output);
                assert.strictEqual(tier.note, shown[0]);
                assert.deepStrictEqual(disclosed(check.output), shown);
                assert.strictEqual(
                  Str.includes(` ${field === "include" ? file : other}:1:`)(
                    check.output
                  ),
                  loud,
                  check.output
                );
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        })
      ).pipe(Effect.provide(NodeServices.layer)),
    { timeout: 60_000 }
  );

  it.live(
    "check repeats a refused glob or baseline path verbatim",
    () =>
      withConsumer((dir) =>
        Effect.gen(function* () {
          const verbs = ["generated", "dir"] as const;
          const times = ["2s", "150ms", "1.5 s", "7 ms"] as const;
          const tails = ["/**", "/b in 3s.ts"] as const;
          const fields = ["include", "baseline"] as const;
          const completedBaseline = new Set<string>();
          const completedInclude = new Set<string>();
          const verdict = yield* exhaustive({
            axes: {
              verb: verbs,
              time: times,
              tail: tails,
              field: fields,
            },
            prop: ({ verb, time, tail, field }) =>
              Effect.gen(function* () {
                const key = `${verb}:${time}:${tail}`;
                const named = `${verb} in ${time}${tail}`;
                const cwd = plant(dir);
                configure(cwd, {
                  [field]: field === "include" ? [named] : named,
                });
                const check = yield* runCli(["check", "--cwd", cwd]);
                const tier = yield* Effect.fromOption(
                  Arr.findFirst(
                    check.check?.tiers ?? [],
                    (t) => t.tier === "witness"
                  )
                );
                assert.strictEqual(tier.exitCode, 1);
                assert.isTrue(Str.endsWith(named)(tier.summary), tier.summary);
                assert.include(check.output, tier.summary);
                if (field === "baseline") {
                  completedBaseline.add(key);
                } else {
                  const direct = yield* Effect.flip(
                    W.runCli(["analyze", "--cwd", cwd, "--include", named])
                  );
                  assert.strictEqual(tier.summary, direct.message);
                  completedInclude.add(key);
                }
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          const expectedKeys = Arr.flatMap(verbs, (verb) =>
            Arr.flatMap(times, (time) =>
              Arr.map(tails, (tail) => `${verb}:${time}:${tail}`)
            )
          );
          assert.sameMembers([...completedBaseline], expectedKeys);
          assert.sameMembers([...completedInclude], expectedKeys);
        })
      ).pipe(Effect.provide(NodeServices.layer)),
    { timeout: 60_000 }
  );
};
