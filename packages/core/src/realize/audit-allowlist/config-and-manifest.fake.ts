import { assert } from "@effect/vitest";
import { decodeProofseamConfig } from "@proofseam/core/contract";
import { auditRustCrate } from "@proofseam/core/realize";
import { runCli } from "@proofseam/core/realize/cli";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import {
  DUP_CONFIGS,
  files,
  flag,
  FULL,
  REFUSED_ENTRIES,
  REFUSED_FLAGS,
  SHAPE,
  SHAPES,
  withReusableFixture,
} from "./fixtures.fake.ts";

export const runRefusesMalformedAllowlist = () =>
  Effect.gen(function* () {
    const configs = yield* exhaustive({
      axes: { entry: REFUSED_ENTRIES },
      prop: ({ entry }) =>
        Effect.sync(() => {
          const text = JSON.stringify({
            version: 1,
            realize: { crates: [{ path: "a", ...entry }] },
          });
          assert.isTrue(Result.isFailure(decodeProofseamConfig(text)), text);
        }),
    });
    assert.strictEqual(configs._tag, "Passed", JSON.stringify(configs));
    const config = JSON.stringify({
      version: 1,
      realize: { crates: [{ path: "a", ...FULL }] },
    });
    const flags = yield* withReusableFixture({
      prefix: "proofseam-fixture-",
      baseFiles: { ...files(SHAPE), "proofseam.json": config },
      use: ({ root }) =>
        exhaustive({
          axes: { args: REFUSED_FLAGS },
          prop: ({ args }) =>
            Effect.gen(function* () {
              const error = yield* Effect.flip(
                runCli(["audit", "--cwd", root, ...args])
              );
              assert.strictEqual(error.code, "usage", error.message);
            }),
        }),
    });
    assert.strictEqual(flags._tag, "Passed", JSON.stringify(flags));
  });

export const runRefusesDuplicateConfigKeys = () =>
  withReusableFixture({
    prefix: "proofseam-fixture-",
    baseFiles: { ...files(SHAPE), "req.json": "{}" },
    use: (fixture) =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            command: ["decode", "audit", "verify"] as const,
            name: [
              "unique",
              "realizeLast",
              "realizeFirst",
              "realizeEscaped",
              "cratesLast",
              "cratesFirst",
            ] as const,
          },
          prop: ({ command, name }) => {
            const raw = DUP_CONFIGS[name];
            if (command === "decode")
              return Effect.sync(() => {
                const dec = decodeProofseamConfig(raw);
                if (name === "unique")
                  assert.isTrue(Result.isSuccess(dec), name);
                else {
                  assert.isTrue(Result.isFailure(dec), name);
                  if (Result.isFailure(dec)) {
                    assert.match(dec.failure.message, /duplicate/iu);
                    assert.include(
                      dec.failure.message,
                      Str.startsWith("realize")(name) ? "realize" : "crates"
                    );
                  }
                }
              });
            fixture.writeFile("proofseam.json", raw);
            return Effect.gen(function* () {
              const args =
                command === "audit"
                  ? ["audit", "--cwd", fixture.root]
                  : [
                      "verify",
                      fixture.root,
                      "--request",
                      "req.json",
                      "--cwd",
                      fixture.root,
                    ];
              if (name === "unique") {
                if (command === "audit") {
                  const ok = yield* runCli(args);
                  assert.strictEqual(ok.exitCode, 0, ok.output);
                  assert.strictEqual(ok.audit?.crates[0]?.verdict, "rejected");
                } else {
                  const ran = yield* runCli(args);
                  assert.strictEqual(ran.verify?.outcome._tag, "Rejected");
                }
                return;
              }
              const error = yield* Effect.flip(runCli(args));
              assert.strictEqual(error.code, "config", error.message);
              assert.match(error.message, /duplicate/iu);
              assert.include(
                error.message,
                Str.startsWith("realize")(name) ? "realize" : "crates"
              );
            });
          },
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
  });

export const runManifestShapesRefused = () =>
  withReusableFixture({
    prefix: "proofseam-fixture-",
    baseFiles: files(SHAPE),
    use: (fixture) =>
      Effect.gen(function* () {
        for (const { pass, ...shape } of SHAPES) {
          for (const [rel, text] of Rec.toEntries(
            files({ ...SHAPE, ...shape })
          ))
            fixture.writeFile(rel, text);
          const verdict = yield* exhaustive({
            axes: { excludeCfgTest: flag },
            prop: ({ excludeCfgTest }) =>
              Effect.gen(function* () {
                const report = yield* auditRustCrate({
                  cwd: fixture.root,
                  crateDir: "a",
                  trimWorkspace: true,
                  excludeCfgTest,
                  allowlist: {
                    ...FULL,
                    allowedFeatures: ["bar", "baz", "default"],
                  },
                });
                assert.strictEqual(
                  report.verdict,
                  pass && (excludeCfgTest || shape.dev === undefined)
                    ? "pass"
                    : "rejected",
                  JSON.stringify([shape, excludeCfgTest, report.issues])
                );
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        }
      }),
  });
