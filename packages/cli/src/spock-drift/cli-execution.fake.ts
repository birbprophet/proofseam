import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Effect from "effect/Effect";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { readUtf8Strict } from "../cli-shared.ts";
import { putFile, withConsumer } from "../consumer-harness.fake.ts";
import {
  options,
  runtimeLoadingOps,
} from "../runtime-loading/fixtures.fake.ts";
import {
  installFakeFormalSharingSpock,
  installFakeSpockPkg,
  realSpockBin,
  spockDriftFixturesOps,
  spockPin,
} from "./fixtures.fake.ts";

const { installPacked } = runtimeLoadingOps;
const { makeFakeBin } = spockDriftFixturesOps;

export const testRelativeSpockBinAndPath = () =>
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
            assert.strictEqual(result.status, 0, result.stderr + result.stdout);
            assert.include(result.stdout, '"verdict":"PASS_SEALED"');
            assert.strictEqual(
              readUtf8Strict(log),
              `${trusted} --version\n${trusted} check\n`
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
  );

export const testAggregateStatefulDriftPeer = () =>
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
        fs.existsSync(path.join(consumer, "node_modules", "@effect/ui-opentui"))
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
  );
