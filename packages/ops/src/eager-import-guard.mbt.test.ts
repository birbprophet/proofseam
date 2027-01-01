import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import { auditImports } from "./eager-import-guard/analyze.ts";
import { checkEagerImports } from "./eager-import-guard/check.ts";
import { KNOWN_DEBT, settle } from "./eager-import-guard/debt.ts";
import {
  BRIDGES,
  DEBRIS,
  EAGER,
  eagerFixtureOps,
  EXPORTS,
  FUTURE,
  HEAD,
  HOSTS,
  LAZY,
  reasons,
  reasonsOf,
  RUNNERS,
  SAME_LINE,
  SAMPLES,
  SINKS,
  USES,
} from "./eager-import-guard/fixtures.fake.ts";
import { parseProgram } from "./eager-import-guard/syntax.ts";

const { finding, graft } = eagerFixtureOps;
const ROOT = path.resolve(import.meta.dirname, "../../..");
const SCRIPT = "packages/ops/src/eager-import-guard.ts";

it.effect(
  "refuses every sink in every position that importing runs and allows it once deferred",
  () =>
    Effect.gen(function* () {
      const positions = [
        ...Arr.map(Rec.toEntries(EAGER), ([name, shape]) => ({
          name,
          shape,
          eager: true,
        })),
        ...Arr.map(Rec.toEntries(LAZY), ([name, shape]) => ({
          name,
          shape,
          eager: false,
        })),
      ];
      const verdict = yield* exhaustive({
        axes: { sink: Rec.keys(SINKS), position: positions },
        prop: ({ sink, position }) =>
          Effect.sync(() => {
            const [call, label] = SINKS[sink];
            const source = Str.replaceAll("@", call)(position.shape);
            const problems = reasons(source);
            const refusal = RUNNERS.has(position.name)
              ? /runs an effect through/u
              : `src/a.ts: uses ${label} during module evaluation`;
            if (position.eager)
              assert.isTrue(
                Arr.some(problems, (problem) =>
                  typeof refusal === "string"
                    ? problem === refusal
                    : refusal.test(problem)
                ),
                `${source}\n${Arr.join(problems, "\n")}`
              );
            else assert.deepStrictEqual(problems, [], source);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  { timeout: 60_000 }
);

it.effect(
  "separates module evaluation effects from the pure code beside them",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          sample: SAMPLES,
        },
        prop: ({ sample }) =>
          Effect.sync(() => {
            const problems = reasons(sample.source);
            if (sample.refused) assert.isNotEmpty(problems, sample.source);
            else assert.deepStrictEqual(problems, [], sample.source);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isNotEmpty(auditImports({ sources: new Map() }));
    }),
  { timeout: 60_000 }
);

it.effect(
  "follows a call through imports and re-exports to the module that performs it",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          exported: Rec.keys(EXPORTS),
          bridge: Rec.keys(BRIDGES),
          use: Rec.keys(USES),
        },
        prop: ({ exported, bridge, use }) =>
          Effect.sync(() => {
            const [shape, name] = EXPORTS[exported];
            const hop = BRIDGES[bridge](name);
            const problems = Arr.filter(
              reasonsOf({
                "src/a.ts": USES[use](hop.from, hop.name),
                "src/leaf.ts":
                  HEAD + Str.replaceAll("@", 'readFileSync("x")')(shape),
                ...hop.files,
              }),
              Str.startsWith("src/leaf.ts")
            );
            assert.deepStrictEqual(
              problems,
              use === "idle"
                ? []
                : ["src/leaf.ts: uses readFileSync during module evaluation"],
              JSON.stringify({ exported, bridge, use })
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  { timeout: 60_000 }
);

it.effect(
  "accepts recorded debt only at its exact count, entry module, file, and site",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          owed: [0, 1, 2, 3],
          seen: [0, 1, 2, 3],
          moved: ["none", "entry", "file", "offset"] as const,
        },
        prop: ({ owed, seen, moved }) =>
          Effect.sync(() => {
            const same = moved === "none";
            const findings = Arr.map(Arr.take([1, 2, 3], seen), (at) => ({
              ...finding(moved === "entry" ? "c.ts" : "a.ts", at),
              ...(moved === "file" ? { file: "d.ts" } : {}),
              ...(moved === "offset" ? { offset: 8 } : {}),
            }));
            const debt = new Map(
              owed === 0 ? [] : [["a.ts -> b.ts@7: uses x", owed] as const]
            );
            const problems = settle({ findings, debt });
            const exact = same ? owed === seen : owed === 0 && seen === 0;
            assert.strictEqual(problems.length === 0, exact);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      const shared = `const f = () => readFileSync("x");\n`;
      for (const calls of [1, 2, 3])
        assert.strictEqual(
          reasons(shared + Str.repeat(calls)("f();\n")).length,
          calls
        );
      assert.strictEqual(KNOWN_DEBT.size, 0);
      for (const [source, count] of SAME_LINE)
        assert.strictEqual(reasons(source).length, count, source);
    }),
  { timeout: 60_000 }
);

it.effect(
  "refuses a syntax kind it has not reviewed wherever the kind appears",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { kind: ["Identifier", ...FUTURE], host: Rec.keys(HOSTS) },
        prop: ({ kind, host }) =>
          Effect.sync(() => {
            const source = Str.replaceAll("@", "HOLE")(HOSTS[host]);
            const problems = Arr.map(
              auditImports({
                sources: new Map([["src/a.ts", `const HOLE = 1;\n${source}`]]),
                parseSource: (input) => {
                  const program = parseProgram(input);
                  return kind === "Identifier" ? program : graft(program, kind);
                },
              }),
              ({ reason }) => reason
            );
            if (kind === "Identifier") assert.deepStrictEqual(problems, []);
            else
              assert.include(
                problems,
                `contains the unreviewed syntax ${kind}`,
                source
              );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isNotEmpty(
        auditImports({
          sources: new Map([["src/a.tsx", "export const f = () => <a />;"]]),
        })
      );
    }),
  { timeout: 60_000 }
);

const Manifest = Schema.fromJsonString(
  Schema.Struct({
    guard: Schema.Struct({ steps: Schema.Array(Schema.Json) }),
  })
);

const runGuard = (args: ReadonlyArray<string>) =>
  spawnSync("bun", ["run", SCRIPT, ...args], { cwd: ROOT, encoding: "utf8" });

it.effect(
  "runs in the guard lane and fails on an effect or an unreadable file",
  () =>
    Effect.acquireUseRelease(
      Effect.sync(() =>
        fs.mkdtempSync(path.join(fs.realpathSync(os.tmpdir()), "eager-"))
      ),
      (dir) =>
        Effect.gen(function* () {
          const manifest = yield* Schema.decodeEffect(Manifest)(
            fs.readFileSync(path.join(ROOT, "toolchain.manifest.json"), "utf8")
          );
          assert.deepInclude(manifest.guard.steps, {
            name: "eager-import",
            cmd: "bun",
            args: ["run", SCRIPT],
          });
          const clean = runGuard([]);
          assert.strictEqual(clean.status, 0, clean.stdout + clean.stderr);

          const verdict = yield* exhaustive({
            axes: { waits: [true, false], debris: DEBRIS },
            prop: ({ waits, debris }) =>
              Effect.sync(() => {
                const src = path.join(dir, "packages/core/src");
                fs.rmSync(src, { recursive: true, force: true });
                fs.mkdirSync(src, { recursive: true });
                const file = path.join(src, "a.mts");
                fs.writeFileSync(
                  file,
                  (debris === "helper" ? 'import "./b.fake.ts";\n' : "") +
                    (waits ? "await 1;\n" : "export {};\n")
                );
                if (debris === "proof")
                  fs.writeFileSync(path.join(src, "b.mbt.test.ts"), "await 1;");
                if (debris === "helper")
                  fs.writeFileSync(path.join(src, "b.fake.ts"), "export {};");
                const extra = path.join(src, "b.ts");
                if (debris === "link") fs.symlinkSync(file, extra);
                if (debris === "bytes")
                  fs.writeFileSync(extra, Buffer.from([0xff]));
                const { exitCode, text } = checkEagerImports(dir);
                assert.strictEqual(
                  exitCode,
                  waits || !Arr.contains(["none", "proof"], debris) ? 1 : 0
                );
                const readable = !Arr.contains(["link", "bytes"], debris);
                assert.strictEqual(
                  Str.includes("cannot check")(text),
                  !readable
                );
                assert.strictEqual(
                  Str.includes("b.ts is not a regular file")(text),
                  debris === "link"
                );
                assert.strictEqual(
                  /src\/a\.mts:[12]: awaits/u.test(text),
                  readable && waits
                );
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          fs.rmSync(path.join(dir, "packages"), { recursive: true });
          assert.strictEqual(runGuard([dir]).status, 1);
        }),
      (dir) =>
        Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
    ),
  { timeout: 60_000 }
);
