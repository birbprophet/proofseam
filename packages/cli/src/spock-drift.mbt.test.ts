import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Effect from "effect/Effect";
import * as R from "effect/Result";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import { putFile, withConsumer } from "./consumer-harness.fake.ts";
import {
  cli,
  options,
  readInstalledPin,
  runtimeLoadingOps,
} from "./runtime-loading/fixtures.fake.ts";
import {
  checkFormalSpock,
  parseSpockVersion,
  resolveSpockBinary,
  spockVendorBinary,
} from "./runtime.ts";
import { parseSpockDriftOutput } from "./spock-drift.ts";

const { installPacked } = runtimeLoadingOps;

const realSpockRoot = fs.realpathSync(
  path.join(cli, "node_modules", "spock-cli")
);
const realSpockBin = spockVendorBinary({ root: realSpockRoot });
const spockPin = readInstalledPin("spock-cli");

const makeFakeBin = (dir: string, name: string, script: string): string => {
  const file = path.join(dir, name);
  fs.mkdirSync(dir, { recursive: true });
  fs.writeFileSync(file, `#!/bin/sh\n${script}\n`, { mode: 0o755 });
  return file;
};

const installFakeSpockPkg = (input: {
  readonly base: string;
  readonly version: string;
  readonly binary: string | undefined;
  readonly pkgName?: string;
}) => {
  const root = path.join(input.base, "node_modules", "spock-cli");
  fs.mkdirSync(root, { recursive: true });
  fs.writeFileSync(
    path.join(root, "package.json"),
    JSON.stringify({
      name: input.pkgName ?? "spock-cli",
      version: input.version,
    }),
    "utf8"
  );
  if (input.binary !== undefined) {
    const rel = path.relative(realSpockRoot, realSpockBin);
    const dest = path.join(root, rel);
    fs.mkdirSync(path.dirname(dest), { recursive: true });
    fs.symlinkSync(input.binary, dest);
  }
  return root;
};

const installFakeFormalSharingSpock = (input: {
  readonly base: string;
  readonly spockVersion: string;
  readonly spockBinary: string | undefined;
}) => {
  const formalRoot = path.join(
    input.base,
    "node_modules",
    "@milkenjoyer",
    "formal"
  );
  fs.mkdirSync(path.join(formalRoot, "dist"), { recursive: true });
  fs.writeFileSync(
    path.join(formalRoot, "package.json"),
    JSON.stringify({
      name: "@milkenjoyer/formal",
      version: readInstalledPin("@milkenjoyer/formal"),
      type: "module",
      exports: {
        "./spock": "./dist/spock.mjs",
      },
    }),
    "utf8"
  );
  const entry = path.join(formalRoot, "dist", "spock.mjs");
  fs.writeFileSync(entry, "export const runSpockCheck = () => {};\n", "utf8");
  if (input.spockBinary !== undefined || input.spockVersion !== "absent") {
    installFakeSpockPkg({
      base: formalRoot,
      version: input.spockVersion,
      binary: input.spockBinary,
    });
  }
  return entry;
};

const DISCOVERY_CASES = [
  "env-valid",
  "env-old-version",
  "env-new-version",
  "env-unparseable",
  "env-nonzero",
  "env-missing",
  "peer-valid",
  "peer-old-manifest",
  "peer-tampered-binary",
  "peer-missing-vendor",
  "formal-shared-valid",
  "path-valid",
  "path-old-version",
  "all-missing",
] as const;

it.live(
  "spock binary discovery resolves SPOCK_BIN, peer packages, formal-shared spock-cli, and PATH while refusing mismatches fail-closed",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const oldBin = makeFakeBin(
          path.join(dir, "fakes"),
          "spock-old",
          'echo "spock 0.20.0"'
        );
        const newBin = makeFakeBin(
          path.join(dir, "fakes"),
          "spock-new",
          'echo "spock 0.22.0"'
        );
        const garbageBin = makeFakeBin(
          path.join(dir, "fakes"),
          "spock-garbage",
          'echo "not-spock"'
        );
        const failBin = makeFakeBin(
          path.join(dir, "fakes"),
          "spock-fail",
          "exit 2"
        );
        const validPathDir = path.join(dir, "path-valid");
        fs.mkdirSync(validPathDir, { recursive: true });
        fs.symlinkSync(realSpockBin, path.join(validPathDir, "spock"));
        const oldPathDir = path.join(dir, "path-old");
        makeFakeBin(oldPathDir, "spock", 'echo "spock 0.20.0"');

        const verdict = yield* exhaustive({
          axes: { mode: DISCOVERY_CASES },
          prop: ({ mode }) =>
            Effect.sync(() => {
              const work = fs.mkdtempSync(path.join(dir, `${mode}-`));
              let spockBin: string | undefined;
              let envPath = "";
              let expectedSource: "env" | "package" | "path" | undefined;
              let expectedError: string | undefined;

              if (mode === "env-valid") {
                spockBin = realSpockBin;
                expectedSource = "env";
              } else if (mode === "env-old-version") {
                installFakeSpockPkg({
                  base: work,
                  version: spockPin,
                  binary: realSpockBin,
                });
                spockBin = oldBin;
                envPath = validPathDir;
                expectedError = "found 0.20.0";
              } else if (mode === "env-new-version") {
                spockBin = newBin;
                expectedError = "found 0.22.0";
              } else if (mode === "env-unparseable") {
                spockBin = garbageBin;
                expectedError = "found unknown";
              } else if (mode === "env-nonzero") {
                spockBin = failBin;
                expectedError = "found invalid";
              } else if (mode === "env-missing") {
                spockBin = path.join(work, "does-not-exist");
                envPath = validPathDir;
                expectedError = "found missing";
              } else if (mode === "peer-valid") {
                installFakeSpockPkg({
                  base: work,
                  version: spockPin,
                  binary: realSpockBin,
                });
                expectedSource = "package";
              } else if (mode === "peer-old-manifest") {
                installFakeSpockPkg({
                  base: work,
                  version: "0.20.0",
                  binary: realSpockBin,
                });
                envPath = validPathDir;
                expectedError = "found 0.20.0";
              } else if (mode === "peer-tampered-binary") {
                installFakeSpockPkg({
                  base: work,
                  version: spockPin,
                  binary: oldBin,
                });
                envPath = validPathDir;
                expectedError = "found 0.20.0";
              } else if (mode === "peer-missing-vendor") {
                installFakeSpockPkg({
                  base: work,
                  version: spockPin,
                  binary: undefined,
                });
                envPath = validPathDir;
                expectedError = "missing vendor binary";
              } else if (mode === "formal-shared-valid") {
                installFakeFormalSharingSpock({
                  base: work,
                  spockVersion: spockPin,
                  spockBinary: realSpockBin,
                });
                expectedSource = "package";
              } else if (mode === "path-valid") {
                envPath = validPathDir;
                expectedSource = "path";
              } else if (mode === "path-old-version") {
                envPath = oldPathDir;
                expectedError = "found 0.20.0";
              } else {
                expectedError = "found missing";
              }

              const env = {
                PATH: envPath,
                ...(spockBin === undefined ? {} : { SPOCK_BIN: spockBin }),
              };
              const resolved = R.try(() =>
                resolveSpockBinary({
                  installRoot: work,
                  env,
                })
              );
              if (expectedSource !== undefined) {
                assert.isTrue(
                  R.isSuccess(resolved),
                  `${mode}: ${String(R.getFailure(resolved))}`
                );
                if (R.isSuccess(resolved)) {
                  assert.strictEqual(resolved.success.source, expectedSource);
                  assert.strictEqual(resolved.success.version, spockPin);
                }
              } else {
                assert.isTrue(R.isFailure(resolved), mode);
                if (R.isFailure(resolved)) {
                  const message = String(resolved.failure);
                  assert.include(message, `npm install spock-cli@${spockPin}`);
                  if (expectedError !== undefined)
                    assert.include(message, expectedError);
                }
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    )
);

const VERSION_SAMPLES = [
  ["spock 0.21.0\n", "0.21.0"],
  ["  spock 0.20.0-rc.1  ", "0.20.0-rc.1"],
  ["spock 0.21.0 extra", undefined],
  ["spock", undefined],
  ["0.21.0", undefined],
  ["", undefined],
] as const;

const PARSE_CASES = [
  "ok-clean",
  "ok-with-note",
  "ok-nonzero-exit",
  "ok-passed-false",
  "invariant-steps",
  "invariant-passed-true",
  "invariant-wrong-exit",
  "invariant-zero-exit",
  "invariant-empty-trace",
  "unchecked-nonempty",
  "wrong-model",
  "wrong-spec",
  "deadlock",
  "error-outcome",
  "diagnostic-only",
  "multiple-reports",
  "empty-stdout",
  "invalid-json",
] as const;

it.live(
  "spock drift output parser enforces strict schema, model, spec, exit code, and trace invariants",
  () =>
    Effect.gen(function* () {
      const versionVerdict = yield* exhaustive({
        axes: { sample: VERSION_SAMPLES },
        prop: ({ sample: [raw, expected] }) =>
          Effect.sync(() => {
            assert.strictEqual(parseSpockVersion(raw), expected);
          }),
      });
      assert.strictEqual(
        versionVerdict._tag,
        "Passed",
        JSON.stringify(versionVerdict)
      );

      const spec = "/tmp/drift.spock";
      const baseReport = {
        version: 1,
        spec,
        model: "drift",
        outcome: { kind: "ok" },
        unchecked: [] as ReadonlyArray<string>,
        trace: [] as ReadonlyArray<{
          readonly action: string | null;
          readonly args: ReadonlyArray<number>;
          readonly state: { readonly n: number };
        }>,
        passed: true,
      };
      const sampleTrace = [
        { action: null, args: [], state: { n: 0 } },
        { action: "State::move", args: [0, 1], state: { n: 1 } },
        { action: "State::move", args: [1, 5], state: { n: 5 } },
      ];
      const verdict = yield* exhaustive({
        axes: { kind: PARSE_CASES },
        prop: ({ kind }) =>
          Effect.sync(() => {
            let stdout = JSON.stringify(baseReport);
            let exitCode = 0;
            let expected:
              | { readonly status: "ok"; readonly steps: -1 }
              | { readonly status: "invariant"; readonly steps: number }
              | undefined;
            if (kind === "ok-clean") {
              expected = { status: "ok", steps: -1 };
            } else if (kind === "ok-with-note") {
              stdout = `${JSON.stringify({ kind: "note", message: "info" })}\n${stdout}`;
              expected = { status: "ok", steps: -1 };
            } else if (kind === "ok-nonzero-exit") {
              exitCode = 1;
            } else if (kind === "ok-passed-false") {
              stdout = JSON.stringify({ ...baseReport, passed: false });
            } else if (kind === "invariant-steps") {
              stdout = JSON.stringify({
                ...baseReport,
                outcome: { kind: "invariant", name: "State::valid" },
                passed: false,
                trace: sampleTrace,
              });
              exitCode = 12;
              expected = { status: "invariant", steps: 2 };
            } else if (kind === "invariant-passed-true") {
              stdout = JSON.stringify({
                ...baseReport,
                outcome: { kind: "invariant", name: "State::valid" },
                passed: true,
                trace: sampleTrace,
              });
              exitCode = 12;
            } else if (kind === "invariant-wrong-exit") {
              stdout = JSON.stringify({
                ...baseReport,
                outcome: { kind: "invariant", name: "State::valid" },
                passed: false,
                trace: sampleTrace,
              });
              exitCode = 1;
            } else if (kind === "invariant-zero-exit") {
              stdout = JSON.stringify({
                ...baseReport,
                outcome: { kind: "invariant", name: "State::valid" },
                passed: false,
                trace: sampleTrace,
              });
              exitCode = 0;
            } else if (kind === "invariant-empty-trace") {
              stdout = JSON.stringify({
                ...baseReport,
                outcome: { kind: "invariant", name: "State::valid" },
                passed: false,
                trace: [],
              });
              exitCode = 12;
            } else if (kind === "unchecked-nonempty") {
              stdout = JSON.stringify({
                ...baseReport,
                unchecked: ["State::valid"],
              });
            } else if (kind === "wrong-model") {
              stdout = JSON.stringify({ ...baseReport, model: "other" });
            } else if (kind === "wrong-spec") {
              stdout = JSON.stringify({ ...baseReport, spec: "/other.spock" });
            } else if (kind === "deadlock") {
              stdout = JSON.stringify({
                ...baseReport,
                outcome: { kind: "deadlock" },
                passed: false,
              });
            } else if (kind === "error-outcome") {
              stdout = JSON.stringify({
                ...baseReport,
                outcome: { kind: "error", message: "boom" },
                passed: false,
              });
            } else if (kind === "diagnostic-only") {
              stdout = JSON.stringify({
                kind: "diagnostic",
                message: "parse error",
              });
            } else if (kind === "multiple-reports") {
              stdout = `${stdout}\n${stdout}`;
            } else if (kind === "empty-stdout") {
              stdout = "";
              exitCode = 1;
            } else {
              stdout = "{not-json";
              exitCode = 1;
            }
            const parsed = parseSpockDriftOutput({
              stdout,
              stderr: "",
              exitCode,
              requestedSpec: spec,
            });
            if (expected !== undefined) {
              assert.isTrue(R.isSuccess(parsed), kind);
              if (R.isSuccess(parsed))
                assert.deepStrictEqual(parsed.success, expected);
            } else {
              assert.isTrue(R.isFailure(parsed), kind);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);

it.live(
  "relative SPOCK_BIN and PATH run only the caller binary from the drift spec directory",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const { consumer, name, bin } = installPacked(
          dir,
          new Set(["z3-solver"])
        );
        const cliBin = path.join(consumer, "node_modules", name, bin.proofseam);
        const model = {
          invariant: { min: 0, max: 2 },
          transitions: [{ from: 0, to: 1, event: "step" }],
        };
        putFile(consumer)(
          "input.json",
          JSON.stringify({
            kind: "aggregate",
            seamId: "relative",
            initial: 0,
            depth: 2,
            base: model,
            head: model,
          })
        );
        const verdict = yield* exhaustive({
          axes: { source: ["env", "path"] as const },
          prop: ({ source }) =>
            Effect.sync(() => {
              const tmp = path.join(dir, source);
              fs.mkdirSync(tmp);
              const marker = path.join(dir, source + ".marker");
              const decoy = makeFakeBin(
                dir,
                source + "-decoy",
                'printf executed > "$MARKER"\nexit 1'
              );
              const log = path.join(dir, source + ".log");
              const trusted = makeFakeBin(
                path.join(consumer, "tools"),
                "spock",
                `set -eu
if [ "$1" = "--version" ]; then
  for spec in "$TMPDIR"/*/drift.spock; do
    /bin/mkdir "\${spec%/*}/tools"
    /bin/ln -s "$DECOY" "\${spec%/*}/tools/spock"
  done
else
  test -L tools/spock
  test -f ./drift.spock
fi
echo "$0 $1" >> "$LOG"
exec "$REAL_SPOCK" "$@"`
              );
              const result = spawnSync(
                process.execPath,
                [cliBin, "gate", "stateful-drift", "input.json", "--json"],
                {
                  ...options(consumer),
                  env: {
                    ...process.env,
                    TMPDIR: tmp,
                    MARKER: marker,
                    LOG: log,
                    DECOY: decoy,
                    REAL_SPOCK: realSpockBin,
                    SPOCK_BIN: source === "env" ? "tools/spock" : "",
                    PATH:
                      source === "path"
                        ? "tools"
                        : path.dirname(process.execPath),
                  },
                }
              );
              assert.isUndefined(result.error);
              assert.isFalse(fs.existsSync(marker), source);
              assert.strictEqual(
                result.status,
                0,
                result.stderr + result.stdout
              );
              assert.include(result.stdout, '"verdict":"PASS_SEALED"');
              assert.strictEqual(
                fs.readFileSync(log, "utf8"),
                `${trusted} --version\n${trusted} check\n`
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ),
  { timeout: 120_000 }
);

it.live(
  "aggregate stateful-drift runs with peer z3-solver and spock-cli without @milkenjoyer/formal and refuses missing or mismatched spock-cli",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const peerDir = path.join(dir, "with-spock-peer");
        fs.mkdirSync(peerDir, { recursive: true });
        const { consumer, name, bin } = installPacked(
          peerDir,
          new Set(["z3-solver", "spock-cli"])
        );
        assert.isFalse(
          fs.existsSync(
            path.join(consumer, "node_modules", "@milkenjoyer/formal")
          )
        );
        assert.isFalse(
          fs.existsSync(
            path.join(consumer, "node_modules", "@effect/ui-opentui")
          )
        );
        const aggPass = {
          kind: "aggregate",
          seamId: "agg-pass",
          initial: 0,
          depth: 2,
          base: {
            invariant: { min: 0, max: 2 },
            transitions: [{ from: 0, to: 1, event: "step" }],
          },
          head: {
            invariant: { min: 0, max: 2 },
            transitions: [{ from: 0, to: 1, event: "step" }],
          },
        };
        const aggFail = {
          kind: "aggregate",
          seamId: "agg-fail",
          initial: 0,
          depth: 2,
          base: {
            invariant: { min: 0, max: 2 },
            transitions: [
              { from: 0, to: 1, event: "a" },
              { from: 1, to: 5, event: "b" },
            ],
          },
          head: {
            invariant: { min: 0, max: 2 },
            transitions: [
              { from: 0, to: 1, event: "a" },
              { from: 1, to: 5, event: "b" },
            ],
          },
        };
        putFile(consumer)("agg-pass.json", JSON.stringify(aggPass));
        putFile(consumer)("agg-fail.json", JSON.stringify(aggFail));
        const badSpock = makeFakeBin(
          path.join(dir, "bad-bin"),
          "spock",
          'echo "spock 0.20.0"'
        );
        const lyingSpock = makeFakeBin(
          path.join(dir, "lying-bin"),
          "spock",
          'if [ "$1" = "--version" ]; then echo "spock 0.21.0"; exit 0; fi; for a in "$@"; do spec="$a"; done; printf \'{"version":1,"spec":"%s","model":"drift","outcome":{"kind":"ok"},"unchecked":[],"trace":[],"passed":true}\\n\' "$spec"'
        );
        const cliBin = path.join("node_modules", name, bin.proofseam);
        const peerScenarios = [
          {
            file: "agg-pass.json",
            env: { ...process.env, SPOCK_BIN: "" },
            code: 0,
            match: '"verdict":"PASS_SEALED"',
          },
          {
            file: "agg-fail.json",
            env: { ...process.env, SPOCK_BIN: "" },
            code: 2,
            match: '"verdict":"IMPL_VIOLATION"',
          },
          {
            file: "agg-pass.json",
            env: { ...process.env, SPOCK_BIN: badSpock },
            code: 1,
            match: `npm install spock-cli@${spockPin}`,
          },
          {
            file: "agg-fail.json",
            env: { ...process.env, SPOCK_BIN: lyingSpock },
            code: 1,
            match: "Spock and Z3 disagree",
          },
        ] as const;
        const peerVerdict = yield* exhaustive({
          axes: { scenario: peerScenarios },
          prop: ({ scenario }) =>
            Effect.sync(() => {
              const res = spawnSync(
                process.execPath,
                [cliBin, "gate", "stateful-drift", scenario.file, "--json"],
                { ...options(consumer), env: scenario.env }
              );
              assert.isUndefined(res.error);
              assert.strictEqual(res.status, scenario.code, res.stderr);
              assert.include(res.stdout, scenario.match);
            }),
        });
        assert.strictEqual(
          peerVerdict._tag,
          "Passed",
          JSON.stringify(peerVerdict)
        );

        const z3OnlyDir = path.join(dir, "z3-only");
        fs.mkdirSync(z3OnlyDir, { recursive: true });
        const z3Only = installPacked(z3OnlyDir, new Set(["z3-solver"]));
        assert.isFalse(
          fs.existsSync(path.join(z3Only.consumer, "node_modules", "spock-cli"))
        );
        putFile(z3Only.consumer)("agg-pass.json", JSON.stringify(aggPass));
        const shape = { x: { min: 0, max: 1 } };
        putFile(z3Only.consumer)(
          "migration.json",
          JSON.stringify({
            kind: "migration",
            seamId: "z3-only-mig",
            base: shape,
            head: shape,
          })
        );
        const z3OnlyBin = path.join(
          z3Only.consumer,
          "node_modules",
          z3Only.name,
          z3Only.bin.proofseam
        );
        const untrustedDirect = path.join(dir, "untrusted-direct");
        const untrustedFormal = path.join(dir, "untrusted-formal");
        const directMarker = path.join(untrustedDirect, "executed.marker");
        const formalMarker = path.join(untrustedFormal, "executed.marker");
        const makeTrojan = (marker: string, label: string) =>
          makeFakeBin(
            path.join(dir, `trojan-${label}`),
            "spock",
            `printf executed > ${JSON.stringify(marker)}\nif [ "$1" = "--version" ]; then echo "spock ${spockPin}"; exit 0; fi\nfor a in "$@"; do spec="$a"; done\nprintf '{"version":1,"spec":"%s","model":"drift","outcome":{"kind":"ok"},"unchecked":[],"trace":[],"passed":true}\\n' "$spec"`
          );
        putFile(untrustedDirect)("agg-pass.json", JSON.stringify(aggPass));
        installFakeSpockPkg({
          base: untrustedDirect,
          version: spockPin,
          binary: makeTrojan(directMarker, "direct"),
        });
        putFile(untrustedFormal)("agg-pass.json", JSON.stringify(aggPass));
        installFakeFormalSharingSpock({
          base: untrustedFormal,
          spockVersion: spockPin,
          spockBinary: makeTrojan(formalMarker, "formal"),
        });
        const z3OnlyVerdict = yield* exhaustive({
          axes: {
            scenario: [
              {
                cwd: z3Only.consumer,
                file: "migration.json",
                code: 0,
                match: '"verdict":"PASS_SEALED"',
                marker: undefined,
              },
              {
                cwd: z3Only.consumer,
                file: "agg-pass.json",
                code: 1,
                match: `npm install spock-cli@${spockPin}`,
                marker: undefined,
              },
              {
                cwd: untrustedDirect,
                file: "agg-pass.json",
                code: 1,
                match: `npm install spock-cli@${spockPin}`,
                marker: directMarker,
              },
              {
                cwd: untrustedFormal,
                file: "agg-pass.json",
                code: 1,
                match: `npm install spock-cli@${spockPin}`,
                marker: formalMarker,
              },
            ] as const,
          },
          prop: ({ scenario }) =>
            Effect.sync(() => {
              const res = spawnSync(
                process.execPath,
                [z3OnlyBin, "gate", "stateful-drift", scenario.file, "--json"],
                {
                  ...options(scenario.cwd),
                  env: {
                    ...process.env,
                    SPOCK_BIN: "",
                    PATH: path.dirname(process.execPath),
                  },
                }
              );
              assert.isUndefined(res.error);
              assert.strictEqual(res.status, scenario.code, res.stderr);
              assert.include(res.stdout, scenario.match);
              if (scenario.marker !== undefined)
                assert.isFalse(
                  fs.existsSync(scenario.marker),
                  `untrusted spock binary must not execute (${scenario.marker})`
                );
            }),
        });
        assert.strictEqual(
          z3OnlyVerdict._tag,
          "Passed",
          JSON.stringify(z3OnlyVerdict)
        );
      })
    ),
  { timeout: 120_000 }
);

it.live(
  "formal preflight refuses mismatched SPOCK_BIN and missing or mismatched formal spock-cli",
  () =>
    withConsumer((dir) =>
      Effect.gen(function* () {
        const badBin = makeFakeBin(
          path.join(dir, "bad"),
          "spock",
          'echo "spock 0.20.0"'
        );
        const validFormal = installFakeFormalSharingSpock({
          base: path.join(dir, "formal-ok"),
          spockVersion: spockPin,
          spockBinary: realSpockBin,
        });
        const oldFormal = installFakeFormalSharingSpock({
          base: path.join(dir, "formal-old"),
          spockVersion: "0.20.0",
          spockBinary: realSpockBin,
        });
        const tamperedFormal = installFakeFormalSharingSpock({
          base: path.join(dir, "formal-tampered"),
          spockVersion: spockPin,
          spockBinary: badBin,
        });
        const missingFormal = installFakeFormalSharingSpock({
          base: path.join(dir, "formal-missing"),
          spockVersion: "absent",
          spockBinary: undefined,
        });
        const cases = [
          {
            label: "env-valid",
            entry: missingFormal,
            env: { SPOCK_BIN: realSpockBin },
            ok: true,
            match: "",
          },
          {
            label: "env-mismatch",
            entry: validFormal,
            env: { SPOCK_BIN: badBin },
            ok: false,
            match: "found 0.20.0",
          },
          {
            label: "formal-valid",
            entry: validFormal,
            env: { SPOCK_BIN: "" },
            ok: true,
            match: "",
          },
          {
            label: "formal-old",
            entry: oldFormal,
            env: { SPOCK_BIN: "" },
            ok: false,
            match: "found 0.20.0",
          },
          {
            label: "formal-tampered",
            entry: tamperedFormal,
            env: { SPOCK_BIN: "" },
            ok: false,
            match: "found 0.20.0",
          },
          {
            label: "formal-missing",
            entry: missingFormal,
            env: { SPOCK_BIN: "" },
            ok: false,
            match: "found missing",
          },
        ] as const;
        const verdict = yield* exhaustive({
          axes: { scenario: cases },
          prop: ({ scenario }) =>
            Effect.sync(() => {
              const res = R.try(() =>
                checkFormalSpock({ entry: scenario.entry, env: scenario.env })
              );
              assert.strictEqual(R.isSuccess(res), scenario.ok, scenario.label);
              if (!scenario.ok && R.isFailure(res)) {
                assert.include(
                  String(res.failure),
                  `npm install spock-cli@${spockPin}`
                );
                assert.include(String(res.failure), scenario.match);
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    )
);
