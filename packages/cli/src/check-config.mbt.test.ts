import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import {
  ProofseamConfig,
  ProofseamConfigJson,
  decodeProofseamConfig,
} from "./contract.ts";
import { leanLibRoots, runCli } from "./index.ts";

const TIMEOUT = 60_000;
const upTo = <A>(size: number, make: () => A): ReadonlyArray<A> =>
  size === 0 ? [] : Arr.makeBy(size, make);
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
            roots: upTo(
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
        const checks = ["audit", "verify"] as const;
        const requests = ["absent", "other", "unrealized", "garbled"] as const;
        const modes = ["advisory", "gate"] as const;
        const completedAudit = new Set<string>();
        const completedVerify = new Set<string>();
        const verdict = yield* exhaustive({
          axes: {
            check: checks,
            request: requests,
            mode: modes,
          },
          prop: ({ check, request, mode }) =>
            Effect.gen(function* () {
              const key = `${request}:${mode}`;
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
              if (check === "audit") {
                completedAudit.add(key);
              } else {
                const says = {
                  absent: "not found",
                  other: "does not name crate rust/seam",
                  unrealized: "rejected at validate",
                  garbled: "does not name crate rust/seam",
                }[request];
                assert.include(result.output, says);
                completedVerify.add(key);
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        const expectedPairs = Arr.flatMap(requests, (request) =>
          Arr.map(modes, (mode) => `${request}:${mode}`)
        );
        assert.sameMembers([...completedAudit], expectedPairs);
        assert.sameMembers([...completedVerify], expectedPairs);
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

it.effect(
  "the config admits confined Lean roots and requests only in verify mode",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0x257_0004,
        runs: 600,
        gen: (t) => ({
          check: t.pick([undefined, "audit", "verify"] as const),
          request: t.pick([undefined, "r.json", "r.json", "../r.json"]),
          workspace: t.pick([undefined, "rust", "/rust"]),
          leanRoots:
            t.int(0, 3) === 0
              ? undefined
              : upTo(t.int(0, 3), () => ({
                  absolute: t.int(0, 11) === 0,
                  segments: upTo(t.int(0, 11) === 0 ? 0 : t.int(1, 3), () =>
                    t.int(0, 11) === 0 ? ".." : `d-${String(t.int(0, 99))}`
                  ),
                })),
        }),
        prop: ({ check, request, workspace, leanRoots }) =>
          Effect.sync(() => {
            const decoded = C.decodeProofseamConfig(
              JSON.stringify({
                version: 1,
                verifier: {
                  leanRoots:
                    leanRoots === undefined
                      ? undefined
                      : Arr.map(
                          leanRoots,
                          (r) =>
                            `${r.absolute ? "/" : ""}${Arr.join(r.segments, "/")}`
                        ),
                },
                realize: { check, crates: [{ path: "c", request, workspace }] },
              })
            );
            const verify = check === "verify";
            const confined =
              leanRoots === undefined ||
              (leanRoots.length > 0 &&
                Arr.every(
                  leanRoots,
                  (r) =>
                    !r.absolute &&
                    r.segments.length > 0 &&
                    !Arr.contains(r.segments, "..")
                ));
            const admitted =
              request === (verify ? "r.json" : undefined) &&
              (workspace === undefined || (verify && workspace === "rust")) &&
              confined;
            seen.add(`${String(verify)} ${String(admitted)}`);
            assert.strictEqual(Result.isSuccess(decoded), admitted);
          }),
      });
      assert.strictEqual(seen.size, 4);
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

const MALFORMED_LIBS = [
  '[[lean_lib]]\nroots = ["Extra"]\n',
  "[[lean_lib]]\nname = 3\n",
  '[[lean_lib]]\nname = ""\n',
  '[[lean_lib]]\nname = "Extra "\n',
  '[[lean_lib]]\nname = "Bad..Root"\n',
  '[[lean_lib]]\nname = "Bad..Root"\nroots = ["Extra"]\n',
  '[[lean_lib]]\nname = "../Extra"\n',
  '[[lean_lib]]\nname = "Lean.Extra"\n',
  '[[lean_lib]]\nname = "Extra"\nroots = ["Extra", "Bad..Root"]\n',
  '[[lean_lib]]\nname = "Extra"\nroots = ["Extra", "Init"]\n',
  '[[lean_lib]]\nname = "Extra"\nroots = ["Extra", "Ex-tra"]\n',
  '[[lean_lib]]\nname = "Extra"\nroots = []\n',
  '[[lean_lib]]\nname = "Extra"\nroots = "Extra"\n',
  '[[lean_lib]]\nname = "Extra"\nroots = ["Extra", 3]\n',
  '[[lean_lib]]\nname = "Extra"\nroots = ["Extra", ""]\n',
] as const;
const MALFORMED_FILES = [
  "",
  "lean_lib = 3\n",
  'lean_lib = ["Good"]\n',
  '[lean_lib]\nname = "Good"\n',
  '[[lean_lib]\nname = "Good"\n',
  '[[lean_lib]]\nname = "Good"\nroots = ["Good", "Bad..Root"]\n',
] as const;
const GOOD_LIB = '[[lean_lib]]\nname = "Good"\n';

it.live(
  "one malformed library declaration refuses the whole Lean project",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const lakefiles = [
          ...Arr.flatMap(MALFORMED_LIBS, (bad) => [
            `${GOOD_LIB}${bad}`,
            `${bad}${GOOD_LIB}`,
          ]),
          ...MALFORMED_FILES,
        ];
        const verdict = yield* exhaustive({
          axes: {
            lakefile: lakefiles,
            layout: ["only", "second", "assay"] as const,
          },
          prop: ({ lakefile, layout }) =>
            Effect.gen(function* () {
              putFile(dir)("lean/lakefile.toml", lakefile);
              putFile(dir)("formal/lean/lakefile.toml", GOOD_LIB);
              putFile(dir)(
                "proofseam.json",
                JSON.stringify({
                  version: 1,
                  verifier: {
                    leanRoots:
                      layout === "second" ? ["formal/lean", "lean"] : ["lean"],
                    checkEmitters: layout === "assay",
                  },
                })
              );
              assert.deepStrictEqual(leanLibRoots(lakefile), [], lakefile);
              const result = yield* runCli(["check", "--cwd", dir]);
              assert.strictEqual(result.exitCode, 2, lakefile);
              const [tier] = result.check?.tiers ?? [];
              assert.strictEqual(tier?.exitCode, 1, lakefile);
              assert.match(
                tier?.summary ?? "",
                /^lean\/lakefile\.toml: [^\n]+$/u,
                lakefile
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.deepStrictEqual(
          leanLibRoots(
            `${GOOD_LIB}[[lean_lib]]\nname = "Extra"\nroots = ["A", "Good"]\n`
          ),
          ["Good", "A"]
        );
      })
    ).pipe(Effect.provide(NodeServices.layer)),
  TIMEOUT
);

it.effect(
  "published config fields and mapFields derive structs while direct decoding keeps prechecks",
  () =>
    Effect.gen(function* () {
      assert.isDefined(ProofseamConfig.fields);
      assert.isFunction(ProofseamConfig.mapFields);
      const copy = Schema.Struct({ ...ProofseamConfig.fields });
      const extended = ProofseamConfig.mapFields((fields) => ({
        ...fields,
        label: Schema.String,
      }));
      const verdict = yield* exhaustive({
        axes: {
          mode: [undefined, "gate", "advisory"] as const,
          label: ["one", "two"],
        },
        prop: ({ mode, label }) =>
          Effect.sync(() => {
            const input = {
              version: 1 as const,
              ...(mode === undefined ? {} : { mode }),
            };
            const decoded: ProofseamConfig = {
              version: 1,
              mode: mode ?? "advisory",
            };
            const mapped: typeof extended.Type = { ...decoded, label };
            const fromFields: Result.Result<
              ProofseamConfig,
              Schema.SchemaError
            > = Schema.decodeResult(copy)(input);
            const fromMap: Result.Result<
              ProofseamConfig & { readonly label: string },
              Schema.SchemaError
            > = Schema.decodeResult(extended)({ ...input, label });
            assert.deepStrictEqual(fromFields, Result.succeed(decoded));
            assert.deepStrictEqual(fromMap, Result.succeed(mapped));
            const forbidden = { ...input, prototype: true };
            const raw = JSON.stringify(forbidden);
            assert.isTrue(Result.isFailure(decodeProofseamConfig(raw)));
            assert.isTrue(
              Result.isFailure(Schema.decodeResult(ProofseamConfigJson)(raw))
            );
            assert.isTrue(
              Result.isFailure(Schema.decodeResult(ProofseamConfig)(forbidden))
            );
            assert.deepStrictEqual(
              Schema.decodeResult(copy)(forbidden),
              fromFields
            );
            assert.deepStrictEqual(
              Schema.decodeResult(extended)({ ...forbidden, label }),
              fromMap
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
