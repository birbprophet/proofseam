import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import { runCli } from "./index.ts";

const FORMULAS = {
  clean: "export const fee = (amount: bigint, bps: bigint) => amount * bps;\n",
  magic: "export const fee = (amount: bigint) => amount * 30n;\n",
} as const;

it.live(
  "check refuses a magic constant wherever the chosen config declares math paths",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            source: ["clean", "magic"],
            declared: ["chosen", "default", "none"],
            file: ["proofseam.json", "ci/proofseam.json"],
            glob: ["src/math/**", "src/idle/**"],
          } as const,
          prop: ({ source, declared, file, glob }) =>
            Effect.gen(function* () {
              const cwd = fs.mkdtempSync(path.join(dir, "case-"));
              putFile(cwd)("src/math/fee.ts", FORMULAS[source]);
              const config = (on: boolean) =>
                JSON.stringify({
                  version: 1,
                  mode: "gate",
                  witness: on ? { mathPaths: [glob] } : {},
                });
              putFile(cwd)("proofseam.json", config(declared === "default"));
              putFile(cwd)(
                file,
                config(
                  declared === "chosen" ||
                    (declared === "default" && file === "proofseam.json")
                )
              );
              const active =
                declared === "chosen" ||
                (declared === "default" && file === "proofseam.json");
              const result = yield* runCli([
                "check",
                "--cwd",
                cwd,
                "--config",
                path.join(cwd, file),
                "--json",
              ]);
              const idle = active && glob === "src/idle/**";
              const refused = active && source === "magic" && !idle;
              assert.strictEqual(
                result.exitCode,
                idle || refused ? 2 : 0,
                result.output
              );
              const [tier] = result.check?.tiers ?? [];
              assert.strictEqual(tier?.tier, "witness");
              assert.strictEqual(tier?.ok, !idle && !refused);
              assert.strictEqual(
                Str.includes("PROOFSEAM_MAGIC_CONSTANT src/math/fee.ts")(
                  tier?.summary ?? ""
                ),
                refused,
                tier?.summary ?? ""
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
);

const REFUSAL = { check: 2, analyze: 1 } as const;
const SOURCES = {
  ts: FORMULAS.clean,
  rs: "pub fn fee(amount: u64, bps: u64) -> u64 {\n    amount * bps\n}\n",
} as const;

it.live(
  "no source file link leads check or analyze outside the root",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            command: ["check", "analyze"],
            math: [false, true],
            ext: ["ts", "rs"],
            target: ["inside", "above", "sibling", "chained", "device"],
          } as const,
          prop: ({ command, math, ext, target }) =>
            Effect.gen(function* () {
              const cwd = fs.mkdtempSync(path.join(dir, "case-"));
              const targets = {
                inside: path.join(cwd, `shared/fee.${ext}`),
                above: path.join(dir, `above.${ext}`),
                sibling: path.join(`${cwd}-other`, `fee.${ext}`),
                chained: path.join(dir, `above.${ext}`),
                device: "/dev/null",
              };
              const real = targets[target];
              if (target !== "device")
                putFile(path.dirname(real))(path.basename(real), SOURCES[ext]);
              const via = path.join(cwd, "shared/hop");
              fs.mkdirSync(path.join(cwd, "shared"), { recursive: true });
              if (target === "chained") fs.symlinkSync(real, via);
              fs.mkdirSync(path.join(cwd, "src/math"), { recursive: true });
              fs.symlinkSync(
                target === "chained" ? via : real,
                path.join(cwd, `src/math/fee.${ext}`)
              );
              putFile(cwd)(
                "proofseam.json",
                JSON.stringify({
                  version: 1,
                  mode: "gate",
                  witness: math ? { mathPaths: ["src/math/**"] } : {},
                })
              );
              const ran = yield* Effect.result(
                runCli([command, "--cwd", cwd, "--json"])
              );
              const refused = target !== "inside";
              const says = Result.match(ran, {
                onFailure: (e) => `${e.code}: ${e.message}`,
                onSuccess: (r) => r.output,
              });
              assert.strictEqual(
                Result.isSuccess(ran) ? ran.success.exitCode : 1,
                refused ? REFUSAL[command] : 0,
                says
              );
              assert.strictEqual(
                Str.includes(
                  `Symlinked file escapes root: src/math/fee.${ext}`
                )(says) ||
                  (target === "chained" &&
                    Str.includes("Symlinked file escapes root: shared/hop")(
                      says
                    )),
                refused,
                says
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
);

const ACTIVE = '"mathPaths":["src/math/**"]';
const CONFIGS = {
  unique: `{"version":1,"witness":{${ACTIVE}}}`,
  witnessLast: `{"version":1,"witness":{${ACTIVE}},"witness":{}}`,
  witnessFirst: `{"version":1,"witness":{},"witness":{${ACTIVE}}}`,
  witnessEscaped: `{"version":1,"witness":{${ACTIVE}},"witn\\u0065ss":{}}`,
  mathPathsLast: `{"version":1,"witness":{${ACTIVE},"mathPaths":[]}}`,
  mathPathsFirst: `{"version":1,"witness":{"mathPaths":[],${ACTIVE}}}`,
} as const;

it.live(
  "a repeated config key never switches the math gate off",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        putFile(dir)("src/math/fee.ts", FORMULAS.magic);
        const verdict = yield* exhaustive({
          axes: {
            command: ["check", "analyze"],
            name: [
              "unique",
              "witnessLast",
              "witnessFirst",
              "witnessEscaped",
              "mathPathsLast",
              "mathPathsFirst",
            ],
          } as const,
          prop: ({ command, name }) =>
            Effect.gen(function* () {
              putFile(dir)("proofseam.json", CONFIGS[name]);
              const ran = yield* Effect.result(runCli([command, "--cwd", dir]));
              if (name === "unique") {
                assert.isTrue(Result.isSuccess(ran));
                if (Result.isSuccess(ran))
                  assert.strictEqual(ran.success.exitCode, 2);
                return;
              }
              assert.isTrue(Result.isFailure(ran), name);
              if (Result.isFailure(ran)) {
                assert.strictEqual(ran.failure.code, "config");
                assert.match(ran.failure.message, /duplicate/iu);
                assert.include(
                  ran.failure.message,
                  Str.startsWith("witness")(name) ? "witness" : "mathPaths"
                );
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  60_000
);

const SKILL = path.resolve(
  import.meta.dirname,
  "../../../skills/proofseam/SKILL.md"
);

it.effect("every proofseam.json printed in the packed skill is accepted", () =>
  Effect.gen(function* () {
    const blocks = Arr.map(
      [...Str.matchAll(/```json\n(.*?)```/gsu)(fs.readFileSync(SKILL, "utf8"))],
      ([, block = ""]) => block
    );
    const configs = Arr.filter(blocks, Str.includes('"version": 1'));
    assert.isTrue(
      Arr.some(
        configs,
        (raw) =>
          Str.includes('"leanRoots"')(raw) &&
          Str.includes('"cdylib"')(raw) &&
          Str.includes('"mathPaths"')(raw)
      )
    );
    const faults = Arr.filter(
      blocks,
      Str.includes(C.FAULT_STRENGTH_DIFF_SCHEMA_VERSION)
    );
    assert.strictEqual(faults.length, 1);
    const verdict = yield* exhaustive({
      axes: { raw: [...configs, ...faults] },
      prop: (block) =>
        Effect.sync(() => {
          const accepted = Arr.contains(faults, block.raw)
            ? C.evaluateFaultStrengthDiffJson(block.raw).accepted
            : Result.isSuccess(C.decodeProofseamConfig(block.raw));
          assert.isTrue(accepted, block.raw);
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  })
);
