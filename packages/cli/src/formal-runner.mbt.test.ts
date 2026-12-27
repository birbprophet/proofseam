import { execFileSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import * as Effect from "effect/Effect";
import { ChildProcess, ChildProcessSpawner } from "effect/process";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import {
  resolveProverEntry,
  runFormalCommand,
  withProver,
} from "./formal-runner.ts";
import { runCli } from "./index.ts";

const TIMEOUT = 120_000;
const MODULES = fileURLToPath(new URL("../node_modules", import.meta.url));

it.live(
  "formal and check run arithmetic proofs from the packaged prover entry",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        fs.symlinkSync(MODULES, path.join(dir, "node_modules"), "dir");
        const write = putFile(dir);
        write(".gitignore", "node_modules\n");
        write(
          "src/double.ts",
          `import * as S from "effect/Schema";
export const Small = S.Int.check(S.isBetween({ minimum: 0, maximum: 9 }));
export const double = (n: number) => n + n;
`
        );
        write(
          "src/double.proof.ts",
          `import { every } from "@milkenjoyer/formal/arithmetic";
import { double, Small } from "./double.ts";
export default every({
  inputs: { n: Small },
  holds: ({ n }) => double(n) === 2 * n,
});
`
        );
        const verdict = yield* exhaustive({
          axes: {
            surface: ["formal", "check"] as const,
            replace: ["n + 1", "2 * n"] as const,
          },
          prop: ({ surface, replace }) =>
            Effect.gen(function* () {
              write(
                "specs.json",
                JSON.stringify({
                  proofs: {
                    "src/double.proof.ts": {
                      kind: "every",
                      covers: ["src/double.ts"],
                      timeoutSeconds: 20,
                      breaks: [
                        { file: "src/double.ts", find: "n + n", replace },
                      ],
                    },
                  },
                })
              );
              execFileSync("git", ["init", "-q"], { cwd: dir });
              execFileSync("git", ["add", "-A"], { cwd: dir });
              const killed = replace === "n + 1";
              if (surface === "formal") {
                const code = yield* runFormalCommand({
                  argv: [],
                  cwd: path.join(dir, "src"),
                });
                assert.strictEqual(code, killed ? 0 : 1, replace);
                return;
              }
              const result = yield* runCli(["check", "--cwd", dir, "--json"]);
              assert.strictEqual(
                result.exitCode,
                killed ? 0 : 2,
                result.output
              );
              assert.include(result.output, "checked every one of 10 inputs");
            }).pipe(Effect.provide(NodeServices.layer)),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));

        const missingPkg = fs.mkdtempSync(path.join(dir, "missing-"));
        const missingEntry = path.join(missingPkg, "dist", "prover.ts");
        const missingTwin = path.join(missingPkg, "src/formal/prover.ts");
        putFile(missingPkg)("src/formal/prover.ts", "");

        const existingPkg = fs.mkdtempSync(path.join(dir, "existing-"));
        const existingEntry = path.join(existingPkg, "dist", "prover.ts");
        putFile(existingPkg)("dist/prover.ts", "");
        putFile(existingPkg)("src/formal/prover.ts", "");

        const otherEntry = path.join(missingPkg, "dist", "other.ts");

        const seen: Array<ChildProcess.Command> = [];
        const fakeSpawner = ChildProcessSpawner.make((command) => {
          seen.push(command);
          return Effect.interrupt;
        });

        yield* Effect.exit(
          withProver(
            Effect.flatMap(ChildProcessSpawner.ChildProcessSpawner, (s) =>
              s.spawn(
                ChildProcess.make("bun", [
                  missingEntry,
                  existingEntry,
                  otherEntry,
                ])
              )
            )
          ).pipe(
            Effect.scoped,
            Effect.provideService(
              ChildProcessSpawner.ChildProcessSpawner,
              fakeSpawner
            )
          )
        );
        yield* Effect.exit(
          withProver(
            Effect.flatMap(ChildProcessSpawner.ChildProcessSpawner, (s) =>
              s.spawn(ChildProcess.make("node", [missingEntry]))
            )
          ).pipe(
            Effect.scoped,
            Effect.provideService(
              ChildProcessSpawner.ChildProcessSpawner,
              fakeSpawner
            )
          )
        );

        assert.strictEqual(seen.length, 2);
        const [bunCmd, nodeCmd] = seen;
        if (
          bunCmd?._tag !== "StandardCommand" ||
          nodeCmd?._tag !== "StandardCommand"
        )
          assert.fail("expected two StandardCommand calls");
        assert.deepStrictEqual(bunCmd.args, [
          missingTwin,
          existingEntry,
          otherEntry,
        ]);
        assert.deepStrictEqual(nodeCmd.args, [missingEntry]);
      })
    ),
  TIMEOUT
);

it.live(
  "redirects only an absent dist prover that has a source twin",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            dist: [false, true],
            source: [false, true],
            name: ["prover.ts", "other.ts"] as const,
          },
          prop: ({ dist, source, name }) =>
            Effect.sync(() => {
              const pkg = fs.mkdtempSync(path.join(dir, "pkg-"));
              const entry = path.join(pkg, "dist", name);
              const twin = path.join(pkg, "src/formal/prover.ts");
              if (dist) putFile(pkg)(`dist/${name}`, "");
              if (source) putFile(pkg)("src/formal/prover.ts", "");
              assert.strictEqual(
                resolveProverEntry(entry),
                !dist && source && name === "prover.ts" ? twin : entry
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ),
  TIMEOUT
);
