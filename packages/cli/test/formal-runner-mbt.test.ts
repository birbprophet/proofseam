import { execFileSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import * as Effect from "effect/Effect";

import { exhaustive } from "../../core/test/exhaustive.ts";
import { resolveProverEntry, runFormalCommand } from "../src/formal-runner.ts";
import { runCli } from "../src/index.ts";
import { putFile, withConsumer } from "./consumer-harness.ts";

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
