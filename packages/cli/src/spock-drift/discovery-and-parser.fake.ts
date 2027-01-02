import * as fs from "node:fs";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Effect from "effect/Effect";
import * as R from "effect/Result";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { withConsumer } from "../consumer-harness.fake.ts";
import {
  checkFormalSpock,
  parseSpockVersion,
  resolveSpockBinary,
} from "../runtime.ts";
import { parseSpockDriftOutput } from "../spock-drift.ts";
import {
  installFakeFormalSharingSpock,
  installFakeSpockPkg,
  realSpockBin,
  spockDriftFixturesOps,
  spockPin,
} from "./fixtures.fake.ts";

const { makeFakeBin } = spockDriftFixturesOps;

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

export const testSpockBinaryDiscovery = () =>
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

export const testSpockDriftOutputParser = () =>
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
  });

export const testFormalPreflight = () =>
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
  );
