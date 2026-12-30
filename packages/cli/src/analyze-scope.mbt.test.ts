import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import { planSourceFixes, runAnalyzeReport } from "./analyze.ts";
import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import { AnalyzeReport, runCli } from "./index.ts";
import { callMcpTool } from "./mcp.ts";

const TIMEOUT = 60_000;
const BASELINE = "proofseam-baseline.json";
const CONFIG = "proofseam.json";
const LOUD = "export const stamp = () => Date.now();\n";
const FIXABLE = 'export const two = eval("1 + 1");\n';
const TREE = {
  "app/ui.ts": LOUD,
  "lib/calc.ts": "export const one = 1;\n",
  "lib/clock.ts": LOUD,
  "lib/deep/id.ts": "export const id = () => crypto.randomUUID();\n",
} as const;
const SOURCES = Rec.keys(TREE);
const LOUD_FILES = ["app/ui.ts", "lib/clock.ts", "lib/deep/id.ts"];

const plant = (dir: string, tree: Readonly<Record<string, string>> = TREE) => {
  const cwd = fs.mkdtempSync(path.join(dir, "case-"));
  for (const [file, content] of Rec.toEntries(tree))
    putFile(cwd)(file, content);
  return cwd;
};
const configure = (cwd: string, witness: unknown) => {
  putFile(cwd)(CONFIG, JSON.stringify({ version: 1, mode: "gate", witness }));
};
const flags = (name: string, globs: ReadonlyArray<string> | undefined) =>
  Arr.flatMap(globs ?? [], (glob) => [`--${name}`, glob]);
const decodeReport = Schema.decodeUnknownEffect(
  Schema.fromJsonString(AnalyzeReport)
);
const analyze = (cwd: string, args: ReadonlyArray<string>) =>
  Effect.result(runCli(["analyze", "--cwd", cwd, "--json", ...args]));
const reportOf = (ran: Effect.Success<ReturnType<typeof analyze>>) =>
  Effect.fromResult(ran).pipe(Effect.flatMap((r) => decodeReport(r.output)));
const decodeAnalysis = Schema.decodeUnknownEffect(
  Schema.fromJsonString(W.AnalysisReport)
);
const disclosure = (
  scope: {
    readonly include?: ReadonlyArray<string>;
    readonly exclude?: ReadonlyArray<string>;
  },
  count: number
) => {
  const parts = Arr.flatMap(["include", "exclude"] as const, (key) => {
    const globs = scope[key];
    return globs === undefined ? [] : [`${key} ${Arr.join(globs, ", ")}`];
  });
  return parts.length === 0
    ? []
    : [`Scanned ${count} file(s) in scope: ${Arr.join(parts, "; ")}`];
};
const disclosed = (output: string) =>
  Arr.filter(
    Arr.map(Str.split("\n")(output), Str.trim),
    Str.startsWith("Scanned ")
  );
const sealedFiles = (cwd: string) =>
  Arr.map(
    Schema.decodeSync(
      Schema.fromJsonString(
        Schema.Struct({
          entries: Schema.Array(Schema.Struct({ file: Schema.String })),
        })
      )
    )(fs.readFileSync(path.join(cwd, BASELINE), "utf8")).entries,
    (e) => e.file
  );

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

it.live(
  "flags, config, check, MCP, and the witness command scan the same files and refuse an empty scope",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            include: INCLUDE_KEYS,
            exclude: EXCLUDE_KEYS,
            via: ["flags", "config", "override", "mcp", "witness"] as const,
          },
          prop: ({ include, exclude, via }) =>
            Effect.gen(function* () {
              const cwd = plant(dir);
              const [inc, exc] = [INCLUDES[include], EXCLUDES[exclude]];
              const scoped = inc.globs !== undefined || exc.globs !== undefined;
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
                if (!refused)
                  assert.strictEqual(
                    called.structuredContent["scannedFiles"],
                    files.length
                  );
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
                  assert.deepStrictEqual(disclosed(ran.success.output), shown);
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
                }
                return;
              }
              if (via === "config") configure(cwd, scope);
              if (via === "override")
                configure(cwd, {
                  ...(inc.globs === undefined ? {} : { include: ["none/**"] }),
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
                  const json = yield* runCli(["check", "--json", "--cwd", cwd]);
                  for (const line of shown) assert.include(json.output, line);
                }
              }
              if (refused) {
                assert.isTrue(Result.isFailure(ran));
                if (Result.isFailure(ran))
                  assert.strictEqual(ran.failure.code, "usage");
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
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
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
  TIMEOUT
);

it.live(
  "check repeats a refused glob or baseline path verbatim",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            verb: ["generated", "dir"] as const,
            time: ["2s", "150ms", "1.5 s", "7 ms"] as const,
            tail: ["/**", "/b in 3s.ts"] as const,
            field: ["include", "baseline"] as const,
          },
          prop: ({ verb, time, tail, field }) =>
            Effect.gen(function* () {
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
              if (field === "baseline") return;
              const direct = yield* Effect.flip(
                W.runCli(["analyze", "--cwd", cwd, "--include", named])
              );
              assert.strictEqual(tier.summary, direct.message);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

it.live(
  "a scoped baseline update keeps out-of-scope entries and a refused scope writes nothing",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            tool: ["cli", "witness"] as const,
            fixed: ["app/ui.ts", "lib/clock.ts"] as const,
            scope: ["none", "lib", "app", "typo"] as const,
            action: ["update", "check", "init", "fix"] as const,
          },
          prop: ({ tool, fixed, scope, action }) =>
            Effect.gen(function* () {
              if (tool === "witness" && action === "fix") return;
              const cwd = plant(dir, {
                ...TREE,
                "lib/two.ts": FIXABLE,
                "app/two.ts": FIXABLE,
              });
              const all = [...LOUD_FILES, "app/two.ts", "lib/two.ts"].sort();
              const run = (args: ReadonlyArray<string>) =>
                tool === "cli"
                  ? Effect.option(runCli(["analyze", "--cwd", cwd, ...args]))
                  : Effect.option(W.runCli(["analyze", "--cwd", cwd, ...args]));
              if (action !== "init") {
                yield* run(["--baseline", "init"]);
                assert.deepStrictEqual(sealedFiles(cwd), all);
                putFile(cwd)(fixed, "export const calm = 1;\n");
              }
              const inScope = (file: string) =>
                scope === "none" || Str.startsWith(`${scope}/`)(file);
              const ran = yield* run([
                ...(action === "fix" ? ["--fix"] : []),
                ...(action === "update" || action === "init"
                  ? ["--baseline", action]
                  : []),
                ...(scope === "none" ? [] : ["--include", `${scope}/**`]),
              ]);
              const refused = scope === "typo";
              assert.strictEqual(Option.isNone(ran), refused);
              if (Option.isSome(ran)) {
                assert.strictEqual(ran.value.exitCode, 0, ran.value.output);
                assert.strictEqual(
                  disclosed(ran.value.output).length,
                  scope === "none" ? 0 : 1,
                  ran.value.output
                );
              }
              for (const file of ["app/two.ts", "lib/two.ts"])
                assert.strictEqual(
                  fs.readFileSync(path.join(cwd, file), "utf8") === FIXABLE,
                  action !== "fix" || !inScope(file)
                );
              if (action === "init") {
                assert.strictEqual(
                  fs.existsSync(path.join(cwd, BASELINE)),
                  !refused
                );
                if (!refused)
                  assert.deepStrictEqual(
                    sealedFiles(cwd),
                    Arr.filter(all, inScope)
                  );
                return;
              }
              assert.deepStrictEqual(
                sealedFiles(cwd),
                action === "update" && inScope(fixed)
                  ? Arr.filter(all, (f) => f !== fixed)
                  : all
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

it.live(
  "invalid globs and an invalid config are refused, and an excluded path never hides its other name",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            glob: ["../x/**", "/etc/**", "a/../b", "{a,b}", "a//b"] as const,
            field: ["include", "exclude"] as const,
            via: ["flag", "config", "mcp", "witness"] as const,
          },
          prop: ({ glob, field, via }) =>
            Effect.gen(function* () {
              const cwd = plant(dir);
              if (via === "mcp") {
                for (const globs of [[glob], []]) {
                  const called = yield* Effect.fromResult(
                    yield* callMcpTool("proofseam_analyze", {
                      cwd,
                      [field]: globs,
                    })
                  );
                  assert.isTrue(called.isError);
                }
                return;
              }
              if (via === "witness") {
                const ran = yield* Effect.result(
                  W.runCli(["analyze", "--cwd", cwd, `--${field}`, glob])
                );
                assert.isTrue(Result.isFailure(ran));
                return;
              }
              if (via === "config") configure(cwd, { [field]: [glob] });
              const ran = yield* analyze(
                cwd,
                via === "flag" ? [`--${field}`, glob] : ["--preview"]
              );
              assert.strictEqual(
                Result.isFailure(ran) ? ran.failure.code : "accepted",
                via === "flag" ? "usage" : "config"
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const stray = yield* Effect.result(
          W.runCli(["a.lean", "b.lean", "--include", "src/**"])
        );
        assert.include(
          Result.isFailure(stray) ? stray.failure.message : "",
          "need analyze"
        );

        const linked = plant(dir, { "real/clock.ts": LOUD });
        fs.mkdirSync(path.join(linked, "alias"));
        fs.symlinkSync("../real/clock.ts", path.join(linked, "alias/clock.ts"));
        for (const [name, shown] of [
          ["real", "alias/clock.ts"],
          ["alias", "real/clock.ts"],
        ] as const) {
          const report = yield* reportOf(
            yield* analyze(linked, ["--exclude", `${name}/**`])
          );
          assert.deepStrictEqual(
            Arr.map(report.findings, (f) => f.file),
            [shown]
          );
        }

        const shown = yield* runCli([
          "analyze",
          "--cwd",
          plant(dir),
          "--include",
          "lib/calc.ts",
          "--exclude",
          "app/**",
        ]);
        assert.include(
          shown.output,
          "Scanned 1 file(s) in scope: include lib/calc.ts; exclude app/**"
        );
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

it.live(
  "shared parse reuse preserves planSourceFixes, fails closed on mismatch, and invalidates rewritten files",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const cases = [
          {
            name: "pure-eval",
            source: 'export const two = eval("1 + 1");\n',
          },
          {
            name: "pure-function",
            source:
              'export const add = new Function("a", "b", "return a + b");\n',
          },
          {
            name: "jsx-in-js",
            source: 'export const view = () => <div data={eval("1 + 1")} />;\n',
          },
          {
            name: "broken",
            source: "export const broken = (;\n",
          },
        ] as const;
        const planVerdict = yield* exhaustive({
          axes: {
            ext: [
              ".ts",
              ".tsx",
              ".mts",
              ".cts",
              ".js",
              ".jsx",
              ".mjs",
              ".cjs",
            ] as const,
            item: cases,
          },
          prop: ({ ext, item }) =>
            Effect.sync(() => {
              const filename = `src/sample${ext}`;
              const parsed = W.parseJsSync({ filename, source: item.source });
              const fresh = planSourceFixes({ filename, source: item.source });
              const shared = planSourceFixes({
                filename,
                source: item.source,
                parsed,
              });
              assert.deepStrictEqual(shared, fresh);
              if (ext === ".js" && item.name === "jsx-in-js")
                assert.strictEqual(shared.length, 0);
            }),
        });
        assert.strictEqual(
          planVerdict._tag,
          "Passed",
          JSON.stringify(planVerdict)
        );

        const evalOne = 'export const x = eval("1");\n';
        const evalTwo = 'export const x = eval("2");\n';
        const parsedOne = W.parseJsSync({
          filename: "src/a.ts",
          source: evalOne,
        });
        const cloned = { ...parsedOne };
        const jsxSource =
          'export const view = () => <div data={eval("1 + 1")} />;\n';
        const jsxFallback = W.parseJsSync({
          filename: "src/view.jsx",
          source: jsxSource,
        });
        const mismatchVerdict = yield* exhaustive({
          axes: {
            mode: ["source", "clone", "jsx-fallback"] as const,
          },
          prop: ({ mode }) =>
            Effect.sync(() => {
              if (mode === "jsx-fallback") {
                assert.deepStrictEqual(
                  planSourceFixes({
                    filename: "src/view.js",
                    source: jsxSource,
                    parsed: jsxFallback,
                  }),
                  []
                );
                return;
              }
              const supplied = mode === "source" ? parsedOne : cloned;
              const got = planSourceFixes({
                filename: "src/a.ts",
                source: evalTwo,
                parsed: supplied,
              });
              assert.deepStrictEqual(
                got,
                planSourceFixes({ filename: "src/a.ts", source: evalTwo })
              );
              assert.strictEqual(got[0]?.replacement, "(2)");
            }),
        });
        assert.strictEqual(
          mismatchVerdict._tag,
          "Passed",
          JSON.stringify(mismatchVerdict)
        );

        const modeVerdict = yield* exhaustive({
          axes: { dryRun: [true, false] as const },
          prop: ({ dryRun }) =>
            Effect.gen(function* () {
              const cwd = fs.mkdtempSync(path.join(dir, "analyze-shared-"));
              putFile(cwd)(
                "src/math/fixable.ts",
                'export const two = eval("1 + 1");\n'
              );
              putFile(cwd)(
                "src/math/magic.ts",
                "export const fee = (amount: bigint) => (amount * 30n) / 10_000n;\n"
              );
              putFile(cwd)("src/app/nondet.ts", LOUD);
              putFile(cwd)(
                "src/app/jsx.js",
                "export const view = () => <div />;\n"
              );
              configure(cwd, { mathPaths: ["src/math/**"] });
              const res = yield* runAnalyzeReport({ cwd, fix: true, dryRun });
              assert.strictEqual(res.report.appliedFixes, dryRun ? 0 : 1);
              assert.strictEqual(res.report.fixes.length, 1);
              if (!dryRun) {
                assert.isFalse(
                  Arr.some(
                    res.report.findings,
                    (f) =>
                      f.file === "src/math/fixable.ts" &&
                      f.code === "PROOFSEAM_UNSAFE_CODE"
                  )
                );
                assert.isTrue(
                  Arr.some(
                    res.report.findings,
                    (f) =>
                      f.file === "src/math/fixable.ts" &&
                      f.code === "PROOFSEAM_MAGIC_CONSTANT"
                  )
                );
              }
            }),
        });
        assert.strictEqual(
          modeVerdict._tag,
          "Passed",
          JSON.stringify(modeVerdict)
        );
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

it.live(
  "both analyzers refuse exhausted obligations without creating or updating a matching baseline",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const file = "budget.mbt.test.ts";
        const header = 'import { assert } from "vitest";';
        const call =
          "checkTape({ gen: () => 1, prop: (x) => assert(x === x) });";
        const suffix =
          Str.repeat(6500)("void {};") + Str.repeat(6500)("false && 0;");
        const binding = (depth: number) =>
          "type F = ([," +
          Str.repeat(depth)("[") +
          "x" +
          Str.repeat(depth)("]") +
          "]: any) => void;\n" +
          header +
          "\n" +
          call;
        const cases = yield* exhaustive({
          axes: {
            tool: ["cli", "witness"] as const,
            variant: ["deep", "shallow", "flat", "cr"] as const,
          },
          prop: ({ tool, variant }) =>
            Effect.gen(function* () {
              const inputs = {
                deep: binding(1800),
                shallow: binding(3),
                flat:
                  'eval("1");\n' +
                  header +
                  "\n" +
                  call +
                  "\n1" +
                  Str.repeat(15000)("+1"),
                cr: Arr.join([header, call, call, suffix], "\r"),
              };
              const cwd = plant(dir, { [file]: inputs[variant] });
              const target = path.join(cwd, BASELINE);
              const args = ["analyze", "--cwd", cwd, "--baseline", "init"];
              const result =
                tool === "cli" ? yield* runCli(args) : yield* W.runCli(args);
              assert.strictEqual(
                result.exitCode,
                variant === "shallow" ? 0 : 2
              );
              assert.strictEqual(fs.existsSync(target), variant === "shallow");
              if (variant === "deep")
                assert.include(
                  result.output,
                  "Parser nesting limit 128 exceeded on line 1"
                );
              if (variant === "shallow") {
                const report =
                  tool === "cli"
                    ? yield* runAnalyzeReport({ cwd })
                    : yield* W.runAnalyze({ cwd });
                const findings =
                  "report" in report
                    ? report.report.findings
                    : report.analysis.findings;
                assert.deepStrictEqual(
                  Arr.map(findings, (f) => [f.code, f.line]),
                  [["PROOFSEAM_VACUOUS_OBLIGATION", 3]]
                );
              }
              if (variant === "flat") {
                assert.include(
                  result.output,
                  `PROOFSEAM_UNSAFE_CODE ${file}:1:`
                );
                assert.strictEqual(
                  Str.split(
                    result.output,
                    `PROOFSEAM_UNRESOLVED_OBLIGATION ${file}:1:`
                  ).length,
                  2
                );
              }
              if (variant === "cr") {
                for (const line of [2, 3])
                  assert.include(
                    result.output,
                    `PROOFSEAM_VACUOUS_OBLIGATION ${file}:${String(line)}:`
                  );
                assert.include(result.output, "work-limit budget exhausted");
              }
            }),
        });
        assert.strictEqual(cases._tag, "Passed", JSON.stringify(cases));
        const parser = yield* exhaustive({
          axes: {
            tool: ["cli", "witness"] as const,
            action: ["check", "update"] as const,
          },
          prop: ({ tool, action }) =>
            Effect.gen(function* () {
              const cwd = plant(dir, { [file]: "checkTape({" });
              const run = (mode: string) => {
                const args = ["analyze", "--cwd", cwd];
                if (mode !== "check") args.push("--baseline", mode);
                return tool === "cli" ? runCli(args) : W.runCli(args);
              };
              assert.strictEqual((yield* run("init")).exitCode, 0);
              assert.strictEqual((yield* run(action)).exitCode, 0);
              const target = path.join(cwd, BASELINE);
              const before = fs.readFileSync(target, "utf8");
              putFile(cwd)(
                file,
                "checkTape(" +
                  Str.repeat(20000)("(") +
                  "1" +
                  Str.repeat(20001)(")")
              );
              const result = yield* run(action);
              assert.strictEqual(result.exitCode, 2);
              assert.include(result.output, "PROOFSEAM_UNRESOLVED_OBLIGATION");
              assert.strictEqual(fs.readFileSync(target, "utf8"), before);
              for (const depth of [1800, 3500]) {
                putFile(cwd)(file, binding(depth));
                const refused = yield* run(action);
                assert.strictEqual(refused.exitCode, 2);
                assert.include(
                  refused.output,
                  "Parser nesting limit 128 exceeded on line 1"
                );
                assert.strictEqual(fs.readFileSync(target, "utf8"), before);
              }
            }),
        });
        assert.strictEqual(parser._tag, "Passed", JSON.stringify(parser));
        const code = "PROOFSEAM_UNRESOLVED_OBLIGATION";
        const source = Arr.join([header, call, suffix], "\n");
        const baseline = JSON.stringify(
          yield* Effect.fromResult(
            C.makeBaselineManifest([
              { file, codes: [code, "PROOFSEAM_VACUOUS_OBLIGATION"] },
            ])
          )
        );
        const verdict = yield* exhaustive({
          axes: {
            tool: ["cli", "witness"] as const,
            action: ["init", "check", "update", "missing"] as const,
          },
          prop: ({ tool, action }) =>
            Effect.gen(function* () {
              const cwd = plant(dir, { [file]: source });
              const target = path.join(cwd, BASELINE);
              const hasBaseline = action === "check" || action === "update";
              if (hasBaseline) putFile(cwd)(BASELINE, baseline);
              const mode = action === "missing" ? "update" : action;
              const baselineMode = mode === "check" ? undefined : mode;
              const result =
                tool === "cli"
                  ? yield* runAnalyzeReport({ cwd, baselineMode })
                  : yield* W.runAnalyze({ cwd, baselineMode });
              assert.strictEqual(result.exitCode, 2);
              const report =
                "report" in result ? result.report : result.analysis;
              assert.isFalse(report.ok);
              assert.deepStrictEqual(
                Arr.map(report.findings, (f) => f.code),
                [code, "PROOFSEAM_VACUOUS_OBLIGATION"]
              );
              assert.isTrue(report.findings[0]?.refusal);
              assert.include(
                report.findings[0].message,
                "work-limit budget exhausted"
              );
              if ("report" in result) {
                assert.isFalse(result.report.baseline.wrote);
                assert.deepStrictEqual(
                  result.report.regressions,
                  Arr.take(result.report.findings, 1)
                );
              }
              if (!hasBaseline) assert.isFalse(fs.existsSync(target));
              const args = ["analyze", "--cwd", cwd];
              if (mode !== "check") args.push("--baseline", mode);
              const text =
                tool === "cli" ? yield* runCli(args) : yield* W.runCli(args);
              assert.strictEqual(text.exitCode, 2);
              assert.strictEqual(report.findings[1]?.line, 2);
              for (const f of report.findings)
                assert.include(
                  text.output,
                  `${f.code} ${file}:${String(f.line)}: ${f.message}`
                );
              if (action === "missing")
                assert.include(text.output, "Baseline not found:");
              if (!hasBaseline) assert.isFalse(fs.existsSync(target));
              else
                assert.strictEqual(fs.readFileSync(target, "utf8"), baseline);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

it.live(
  "both analyzers trust successful parses and refuse hidden nesting on syntax errors",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const deep =
          "type F = ([," +
          Str.repeat(1800)("[") +
          "x" +
          Str.repeat(1800)("]") +
          "]: any) => void;\n" +
          'import { assert } from "vitest";\n' +
          "checkTape({ gen: () => 1, prop: (x) => assert(x === x) });";
        const verdict = yield* exhaustive({
          axes: {
            tool: ["cli", "witness"] as const,
            input: [
              {
                ext: "ts",
                source: "const a=[" + Str.repeat(128)("x < y,") + "0];",
                line: 0,
              },
              {
                ext: "js",
                source: "const x=<div>" + Str.repeat(150)("(") + "</div>",
                line: 0,
              },
              {
                ext: "ts",
                source:
                  "type F = " +
                  Str.repeat(129)("T<X,") +
                  "X" +
                  Str.repeat(129)(">") +
                  ";",
                line: 0,
              },
              { ext: "ts", source: "if (ok) /`/.test(s);\n" + deep, line: 2 },
              { ext: "ts", source: "#!/usr/bin/env node `\n" + deep, line: 2 },
              { ext: "cts", source: "<!--`\n" + deep, line: 2 },
              {
                ext: "js",
                source:
                  "const x=<div>{" +
                  Str.repeat(129)("(") +
                  "x" +
                  Str.repeat(129)(")") +
                  "}</div>; const broken = ;",
                line: 1,
              },
              {
                ext: "ts",
                source:
                  "const a=" +
                  Str.repeat(129)("[") +
                  "0" +
                  Str.repeat(129)("]") +
                  "; const broken = ;",
                line: 1,
              },
            ],
          },
          prop: ({ tool, input }) =>
            Effect.gen(function* () {
              const file = `budget.mbt.test.${input.ext}`;
              const cwd = plant(dir, { [file]: input.source });
              const target = path.join(cwd, BASELINE);
              const run = (mode: string) => {
                const args = ["analyze", "--cwd", cwd];
                if (mode !== "check") args.push("--baseline", mode);
                return tool === "cli" ? runCli(args) : W.runCli(args);
              };
              const init = yield* run("init");
              if (input.line === 0) {
                assert.strictEqual(init.exitCode, 0, init.output);
                assert.deepStrictEqual(sealedFiles(cwd), []);
                assert.strictEqual((yield* run("check")).exitCode, 0);
                return;
              }
              const expected = `Parser nesting limit 128 exceeded on line ${String(input.line)}`;
              assert.strictEqual(init.exitCode, 2);
              assert.include(init.output, expected);
              assert.isFalse(fs.existsSync(target));
              putFile(cwd)(file, "checkTape({");
              assert.strictEqual((yield* run("init")).exitCode, 0);
              for (const action of ["check", "update"])
                assert.strictEqual((yield* run(action)).exitCode, 0);
              const before = fs.readFileSync(target, "utf8");
              putFile(cwd)(file, input.source);
              for (const action of ["check", "update"]) {
                const result = yield* run(action);
                assert.strictEqual(result.exitCode, 2);
                assert.include(result.output, expected);
                assert.strictEqual(fs.readFileSync(target, "utf8"), before);
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);
