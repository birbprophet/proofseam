import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as IK from "@proofseam/core/verifier/independent-kernel";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import { TOOLCHAIN } from "../types.ts";
import {
  h,
  independentKernelOps,
  peers,
  validExport,
} from "./fixtures.fake.ts";

const { outputFor } = independentKernelOps;

export const registerCheckerBinaryTests = (): void => {
  it.effect(
    "requires the complete checker-specific success line and clean termination",
    () =>
      Effect.gen(function* () {
        const result = yield* exhaustive({
          axes: {
            kind: peers,
            count: ["1", "32", "1000000"],
            code: [0, 1, 2, 3],
            stderr: ["", " ", "note\n"],
          },
          prop: ({ kind, count, code, stderr }) =>
            Effect.sync(() => {
              const line = outputFor(kind, count);
              const dig = h(line);
              const cases = [
                ...Arr.map(peers, (peer) => outputFor(peer, count)),
                "",
                "ok\n",
                '{"verdict":"accept"}\n',
                Str.trim(line),
                Str.slice(0, -4)(line),
                ` ${line}`,
                `${line}\n`,
                `${line}${line}`,
                `note\n${line}`,
                `${line}note\n`,
                outputFor(kind, "0"),
                outputFor(kind, "01"),
                outputFor(kind, "-1"),
                Str.replace("--verified", "--trusted")(line),
              ];
              for (const raw of cases) {
                const parsed = IK.parseOut({
                  kind,
                  raw,
                  stderr,
                  code,
                  dig,
                  axioms: ["propext"],
                });
                const accepted = raw === line && code === 0 && stderr === "";
                assert.strictEqual(
                  parsed.verdict === "accept",
                  accepted,
                  `${kind} ${raw}`
                );
                assert.strictEqual(parsed.digest, dig);
                assert.deepStrictEqual(parsed.axioms, ["propext"]);
              }
            }),
        });
        assert.strictEqual(result.runs, 108);
      })
  );

  it.live(
    "matches all three pinned checker binaries on generated declaration streams",
    () =>
      Effect.gen(function* () {
        const dir = fs.mkdtempSync(path.join(os.tmpdir(), "ps-checkers-"));
        try {
          const bin = path.join(
            process.env.ELAN_HOME ?? path.join(os.homedir(), ".elan"),
            "toolchains",
            Str.replace(":", "---")(Str.replace("/", "--")(TOOLCHAIN)),
            "bin"
          );
          const result = yield* exhaustive({
            axes: { kind: peers, name: ["First", "Second"], jobs: [1, 2] },
            prop: ({ kind, name, jobs }) =>
              Effect.sync(() => {
                const art = validExport(name);
                const file = path.join(dir, "export.ndjson");
                fs.writeFileSync(file, art.payload);
                const config = path.join(dir, "nanoda-0.json");
                fs.writeFileSync(config, IK.nanodaConfig({ path: file, jobs }));
                const command = path.join(
                  bin,
                  kind === "nanoda" ? "nanoda_bin" : kind
                );
                const args = IK.checkerArgs({
                  ch: {
                    kind,
                    kernelId: kind,
                    kernelFamily: kind,
                    command,
                    jobs,
                  },
                  dir,
                  index: 0,
                  exportPath: file,
                  threads: jobs,
                });
                const run = spawnSync(command, args, {
                  encoding: "utf8",
                  env: { PATH: "/usr/bin:/bin" },
                });
                assert.strictEqual(
                  run.status,
                  0,
                  run.error?.message ?? run.stderr
                );
                assert.strictEqual(run.stdout, outputFor(kind, "1"));
                assert.strictEqual(run.stderr, "");
                assert.strictEqual(
                  IK.parseOut({
                    kind,
                    raw: run.stdout,
                    code: run.status ?? -1,
                    stderr: run.stderr,
                    dig: art.expectedDigest,
                    axioms: [],
                  }).verdict,
                  "accept"
                );
              }),
          });
          assert.strictEqual(result.runs, 12);
        } finally {
          fs.rmSync(dir, { recursive: true, force: true });
        }
      }),
    { timeout: 120_000 }
  );

  it.effect(
    "allows only complete con-leche statistics with successful output",
    () =>
      Effect.gen(function* () {
        const phases =
          "con-leche: stats: phases: parse 0.0s (index 0.0s), check 0.0s\n";
        const single =
          "con-leche: stats: check (one worker): 0.001s wall, 1 worker, 12 records, busy 0.001s (70.2%)\n";
        const pool =
          "con-leche: stats: check pool: 0.002s wall, 2 workers, 12 records, busy 0.002s (47.3%); tail 0.000s after the last start, 2 busy then, 0.000s worker-time in it (43.6%)\n";
        const rss = "con-leche: stats: peak RSS 0.01 GiB\n";
        const result = yield* exhaustive({
          axes: {
            kind: peers,
            code: [0, 1],
            complete: [true, false],
            stats: [
              phases,
              single,
              pool,
              rss,
              phases + single + rss,
              phases + pool + rss,
            ],
          },
          prop: ({ kind, code, complete, stats }) =>
            Effect.sync(() => {
              const line = outputFor(kind, "1");
              const raw = complete ? line : line + "other\n";
              for (const stderr of [
                stats,
                Str.slice(0, -1)(stats),
                Str.slice(0, -1)(stats) + "x",
                "note\n" + stats,
                stats + "con-leche: stats: other\n",
                stats + "\n",
                phases + "warning\n" + rss,
                "con-leche: stats: peak RSS 0x01 GiB\n",
              ]) {
                const parsed = IK.parseOut({
                  kind,
                  code,
                  raw,
                  stderr,
                  dig: h(line),
                  axioms: [],
                });
                const ok =
                  kind === "con-leche" &&
                  code === 0 &&
                  complete &&
                  stderr === stats;
                assert.strictEqual(parsed.verdict === "accept", ok, stderr);
                if (!ok) {
                  const detail = parsed.detail ?? "";
                  assert.include(detail, kind);
                  assert.include(detail, Str.trim(outputFor(kind, "N")));
                  assert.include(detail, "4.36.0");
                  assert.include(detail, "4.37.0");
                }
              }
            }),
        });
        assert.strictEqual(result.runs, 72);
      })
  );
};
