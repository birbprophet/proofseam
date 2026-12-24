import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { runCli } from "../src/index.ts";
import { putFile, withConsumer } from "./consumer-harness.ts";

const TIMEOUT = 60_000;
const CLI_DIR = path.dirname(import.meta.dirname);

it.live(
  "a declared Lean project or crate list that is absent never passes check",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const verdict = yield* checkTape({
          seed: 0x257_0003,
          runs: 40,
          gen: (t) => ({
            roots: Arr.makeBy(
              t.int(0, 2),
              () => t.pick(["lean", "formal/lean", "a/b/", "./x"]) ?? "lean"
            ),
            verifier: t.int(0, 1) === 1,
            emptyRealize: t.int(0, 1) === 1,
            mode: t.pick(["advisory", "gate"] as const) ?? "gate",
          }),
          prop: ({ roots, verifier, emptyRealize, mode }) =>
            Effect.gen(function* () {
              const cwd = fs.mkdtempSync(path.join(dir, "case-"));
              putFile(cwd)(
                "proofseam.json",
                JSON.stringify({
                  version: 1,
                  mode,
                  ...(verifier
                    ? {
                        verifier:
                          roots.length === 0 ? {} : { leanRoots: roots },
                      }
                    : {}),
                  ...(emptyRealize ? { realize: { crates: [] } } : {}),
                })
              );
              const result = yield* runCli(["check", "--cwd", cwd]);
              assert.strictEqual(result.exitCode, 2, result.output);
              assert.isFalse(result.check?.ok);
              assert.deepStrictEqual(result.check.ran, [
                ...(emptyRealize ? ["realize" as const] : []),
                ...(verifier ? ["verifier" as const] : []),
              ]);
              if (verifier)
                for (const root of roots.length === 0 ? ["lean"] : roots)
                  assert.include(
                    result.output,
                    path.posix.join(root, "lakefile.toml")
                  );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

const manifest = (crateRoot: string) =>
  JSON.stringify({ crateManifest: { crateRoot } });

it.live(
  "realize verify fails check unless the request realizes the declared crate",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        putFile(dir)(
          "rust/seam/Cargo.toml",
          '[package]\nname = "seam"\nversion = "0.1.0"\nedition = "2021"\n'
        );
        putFile(dir)(
          "rust/seam/src/lib.rs",
          "#![no_std]\n#![forbid(unsafe_code)]\n\npub fn step(x: u32) -> u32 {\n    x\n}\n"
        );
        const verdict = yield* exhaustive({
          axes: {
            check: ["audit", "verify"] as const,
            request: ["absent", "other", "unrealized", "garbled"] as const,
            mode: ["advisory", "gate"] as const,
          },
          prop: ({ check, request, mode }) =>
            Effect.gen(function* () {
              const file = `requests/${request}.json`;
              if (request === "other") putFile(dir)(file, manifest("nope"));
              if (request === "unrealized")
                putFile(dir)(file, manifest("seam"));
              if (request === "garbled") putFile(dir)(file, "{");
              putFile(dir)(
                "proofseam.json",
                JSON.stringify({
                  version: 1,
                  mode,
                  realize: {
                    check,
                    crates: [
                      {
                        path: "rust/seam",
                        ...(check === "verify"
                          ? { workspace: "rust", request: file }
                          : {}),
                      },
                    ],
                  },
                })
              );
              const result = yield* runCli(["check", "--cwd", dir]);
              assert.strictEqual(
                result.exitCode,
                check === "audit" ? 0 : 2,
                result.output
              );
              if (check === "audit") return;
              const says = {
                absent: "not found",
                other: "does not name crate rust/seam",
                unrealized: "rejected at validate",
                garbled: "does not name crate rust/seam",
              }[request];
              assert.include(result.output, says);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

it.effect(
  "the config admits confined Lean roots and requests only in verify mode",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          check: [undefined, "audit", "verify"] as const,
          request: [undefined, "r.json", "../r.json"] as const,
          workspace: [undefined, "rust", "/rust"] as const,
          leanRoots: [undefined, ["lean"], [], ["../lean"], ["/lean"]] as const,
        },
        prop: ({ check, request, workspace, leanRoots }) =>
          Effect.sync(() => {
            const decoded = C.decodeProofseamConfig(
              JSON.stringify({
                version: 1,
                verifier: { leanRoots },
                realize: { check, crates: [{ path: "c", request, workspace }] },
              })
            );
            const verify = check === "verify";
            assert.strictEqual(
              Result.isSuccess(decoded),
              request === (verify ? "r.json" : undefined) &&
                (workspace === undefined || (verify && workspace === "rust")) &&
                (leanRoots === undefined || leanRoots[0] === "lean")
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "the published package copies every Assay project file the build needs",
  () =>
    Effect.gen(function* () {
      const config = fs.readFileSync(
        path.join(CLI_DIR, "vite.config.ts"),
        "utf8"
      );
      const verdict = yield* exhaustive({
        axes: {
          file: [
            "lakefile.toml",
            "lake-manifest.json",
            "lean-toolchain",
          ] as const,
        },
        prop: ({ file }) =>
          Effect.sync(() => {
            assert.include(
              config,
              `{ from: "../../lean/${file}", to: "dist/assay" }`
            );
            assert.isTrue(
              fs.existsSync(path.join(CLI_DIR, "../../lean", file))
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
