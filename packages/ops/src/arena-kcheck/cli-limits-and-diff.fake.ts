import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

const readUtf8 = (filePath: string): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(fs.readFileSync(filePath));

export const testLimitsAndDiffCli = (script: string) =>
  Effect.acquireUseRelease(
    Effect.sync(() =>
      fs.realpathSync(
        fs.mkdtempSync(path.join(os.tmpdir(), "arena-diff-limits-mbt-"))
      )
    ),
    (dir) =>
      Effect.sync(() => {
        const input = path.join(dir, "sample.ndjson");
        fs.writeFileSync(input, "{}\n");

        const makeStub = (name: string, body: string): string => {
          const p = path.join(dir, name);
          fs.writeFileSync(p, `#!/bin/sh\n${body}\n`, { mode: 0o755 });
          return p;
        };

        const makeLimiterBin = (
          name: string,
          steps: number,
          depth: number,
          nodes: number,
          outText: string
        ): string =>
          makeStub(
            name,
            Arr.join(
              [
                "s=999999",
                "d=999999",
                "n=999999",
                'while [ "$#" -gt 0 ]; do',
                '  case "$1" in',
                '    --max-steps) s="$2"; shift 2;;',
                '    --max-depth) d="$2"; shift 2;;',
                '    --max-nodes) n="$2"; shift 2;;',
                "    *) shift;;",
                "  esac",
                "done",
                `if [ "$s" -ge ${String(steps)} ] && [ "$d" -ge ${String(depth)} ] && [ "$n" -ge ${String(nodes)} ]; then`,
                `  echo "${outText}"`,
                "  exit 0",
                "fi",
                'echo "error: limit exceeded" >&2',
                "exit 1",
              ],
              "\n"
            )
          );

        const refBin = makeLimiterBin("ref.sh", 10, 7, 13, "ok v1");
        const sameBin = makeLimiterBin("same.sh", 10, 7, 13, "ok v1");
        const betterBin = makeLimiterBin("better.sh", 8, 6, 11, "ok v1");
        const worseBin = makeLimiterBin("worse.sh", 12, 7, 13, "ok v1");
        const mismatchBin = makeLimiterBin("mismatch.sh", 10, 7, 13, "ok v2");

        const sameRes = spawnSync(
          "bun",
          [
            "run",
            script,
            "limits",
            "--ref",
            refBin,
            "--bin",
            sameBin,
            "--files",
            input,
            "--max-cap",
            "64",
          ],
          { encoding: "utf8" }
        );
        assert.strictEqual(sameRes.status, 0, sameRes.stderr);
        assert.isTrue(
          Str.includes(
            "checked=3 improved=0 same=3 regressed=0 max_regression=0"
          )(sameRes.stdout)
        );
        assert.isTrue(Str.includes("status=ok")(sameRes.stdout));

        const betterRes = spawnSync(
          "bun",
          [
            "run",
            script,
            "limits",
            "--ref",
            refBin,
            "--bin",
            betterBin,
            "--files",
            input,
            "--max-cap",
            "64",
          ],
          { encoding: "utf8" }
        );
        assert.strictEqual(betterRes.status, 0, betterRes.stderr);
        assert.isTrue(
          Str.includes(
            "checked=3 improved=3 same=0 regressed=0 max_regression=0"
          )(betterRes.stdout)
        );
        assert.isTrue(Str.includes("IMPROVED")(betterRes.stdout));

        const worseRes = spawnSync(
          "bun",
          [
            "run",
            script,
            "limits",
            "--ref",
            refBin,
            "--bin",
            worseBin,
            "--files",
            input,
            "--max-cap",
            "64",
          ],
          { encoding: "utf8" }
        );
        assert.strictEqual(worseRes.status, 1);
        assert.isTrue(Str.includes("REGRESSED")(worseRes.stdout));
        assert.isTrue(
          Str.includes(
            "checked=3 improved=0 same=2 regressed=1 max_regression=2"
          )(worseRes.stdout)
        );

        const worseAllowedRes = spawnSync(
          "bun",
          [
            "run",
            script,
            "limits",
            "--ref",
            refBin,
            "--bin",
            worseBin,
            "--files",
            input,
            "--max-cap",
            "64",
            "--no-fail-on-regression",
          ],
          { encoding: "utf8" }
        );
        assert.strictEqual(worseAllowedRes.status, 0, worseAllowedRes.stderr);
        assert.isTrue(Str.includes("status=ok")(worseAllowedRes.stdout));

        const mismatchRes = spawnSync(
          "bun",
          [
            "run",
            script,
            "limits",
            "--ref",
            refBin,
            "--bin",
            mismatchBin,
            "--files",
            input,
            "--max-cap",
            "64",
          ],
          { encoding: "utf8" }
        );
        assert.strictEqual(mismatchRes.status, 1);
        assert.isTrue(Str.includes("stdout_mismatch")(mismatchRes.stdout));

        const perfLog = path.join(dir, "perf-calls.log");
        const fakePerf = makeStub(
          "fake-perf.sh",
          Arr.join(
            [
              `echo "$*" >> "${perfLog}"`,
              'sub="$1"',
              'if [ "$sub" = "stat" ]; then exit 0; fi',
              'if [ "$sub" = "record" ]; then',
              "  shift",
              '  out=""',
              '  while [ "$#" -gt 0 ]; do',
              '    case "$1" in',
              '      -F|--freq) echo "forbidden -F flag" >&2; exit 9;;',
              '      -o) out="$2"; shift 2;;',
              "      --) shift; break;;",
              "      *) shift;;",
              "    esac",
              "  done",
              '  target="$1"',
              '  "$target" "$@"',
              "  rc=$?",
              '  printf "%s\\n" "$target" > "$out"',
              "  exit $rc",
              "fi",
              'if [ "$sub" = "report" ]; then',
              '  data=""',
              '  while [ "$#" -gt 0 ]; do',
              '    case "$1" in',
              '      -i) data="$2"; shift 2;;',
              "      *) shift;;",
              "    esac",
              "  done",
              '  label=$(cat "$data")',
              '  echo "# Overhead  Period  Samples  Command  Shared Object  Symbol"',
              '  case "$label" in',
              "    *worse.sh)",
              '      echo "  70.00%  7000000  7  kcheck  kcheck  [.] kcheck::whnf::hbbbbbbbbbbbbbbbb"',
              '      echo "  30.00%  3000000  3  kcheck  kcheck  [.] kcheck::alloc::h2222222222222222"',
              "      ;;",
              "    *)",
              '      echo "  50.00%  5000000  5  kcheck  kcheck  [.] kcheck::whnf::haaaaaaaaaaaaaaaa"',
              '      echo "  50.00%  5000000  5  kcheck  kcheck  [.] kcheck::alloc::h1111111111111111"',
              "      ;;",
              "  esac",
              "  exit 0",
              "fi",
              "exit 1",
            ],
            "\n"
          )
        );

        const diffRes = spawnSync(
          "bun",
          [
            "run",
            script,
            "diff",
            "--ref",
            refBin,
            "--bin",
            worseBin,
            "--corpus",
            input,
            "--period",
            "1000000",
            "--top",
            "5",
          ],
          {
            encoding: "utf8",
            env: { ...process.env, PERF: fakePerf },
          }
        );
        assert.strictEqual(diffRes.status, 0, diffRes.stderr);
        assert.isTrue(Str.includes("kcheck::whnf")(diffRes.stdout));
        assert.isTrue(Str.includes("kcheck::alloc")(diffRes.stdout));
        assert.isTrue(Str.includes("+2000000")(diffRes.stdout));
        assert.isTrue(Str.includes("-2000000")(diffRes.stdout));
        assert.isTrue(
          Str.includes("TOTAL\t10000000\t10000000\t0")(diffRes.stdout)
        );
        const recordedCalls = readUtf8(perfLog);
        assert.isTrue(
          Str.includes("record -c 1000000 -e instructions:u")(recordedCalls)
        );
        assert.isFalse(Str.includes(" -F ")(recordedCalls));
        assert.isTrue(
          Str.includes(
            "report --stdio --no-children --percent-limit 0 --show-total-period -n -g none"
          )(recordedCalls)
        );

        const diffMismatchRes = spawnSync(
          "bun",
          [
            "run",
            script,
            "diff",
            "--ref",
            refBin,
            "--bin",
            mismatchBin,
            "--corpus",
            input,
          ],
          {
            encoding: "utf8",
            env: { ...process.env, PERF: fakePerf },
          }
        );
        assert.strictEqual(diffMismatchRes.status, 1);
        assert.isTrue(Str.includes("stdout mismatch")(diffMismatchRes.stderr));
      }),
    (dir) =>
      Effect.sync(() => {
        fs.rmSync(dir, { recursive: true, force: true });
      })
  );
