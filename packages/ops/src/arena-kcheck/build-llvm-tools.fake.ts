import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { arenaSupportOps } from "./support.fake.ts";

const GNU_HOST = "x86_64-unknown-linux-gnu";

const readLines = (filePath: string): ReadonlyArray<string> =>
  Arr.filter(
    Str.split("\n")(
      new TextDecoder("utf-8", { fatal: true }).decode(
        fs.readFileSync(filePath)
      )
    ),
    (line) => line !== ""
  );

const pathWithoutProfdata = (stubs: string): string => {
  const existing = Arr.filter(
    Str.split(path.delimiter)(process.env["PATH"] ?? ""),
    (entry) => entry !== "" && !fs.existsSync(path.join(entry, "llvm-profdata"))
  );
  return Arr.join([stubs, ...existing], path.delimiter);
};

export const testBuildMissingLlvmToolsCli = (script: string) =>
  Effect.acquireUseRelease(
    Effect.sync(() =>
      fs.realpathSync(
        fs.mkdtempSync(path.join(os.tmpdir(), "arena-llvm-tools-mbt-"))
      )
    ),
    (dir) =>
      Effect.sync(() => {
        const emptySysroot = path.join(dir, "sysroot-empty");
        const fullSysroot = path.join(dir, "sysroot-full");
        fs.mkdirSync(emptySysroot, { recursive: true });
        const sysrootBinDir = path.join(
          fullSysroot,
          "lib",
          "rustlib",
          GNU_HOST,
          "bin"
        );
        fs.mkdirSync(sysrootBinDir, { recursive: true });
        const sysrootProfdata = arenaSupportOps.makeStub(
          sysrootBinDir,
          "llvm-profdata",
          'if [ "$1" = "--version" ]; then echo "LLVM version 1.2.3"; else echo merged > "$3"; fi'
        );

        const init = path.join(dir, "init.ndjson");
        const std = path.join(dir, "std.ndjson");
        fs.writeFileSync(init, "init\n");
        fs.writeFileSync(std, "std\n");

        const makeEnvStubs = (
          name: string,
          sysroot: string,
          badPathProfdata: boolean
        ) => {
          const stubs = path.join(dir, name);
          fs.mkdirSync(stubs, { recursive: true });
          const cargoLog = path.join(dir, `${name}-cargo.log`);
          const trainer = arenaSupportOps.makeStub(
            stubs,
            "trainer",
            'echo profile > "$LLVM_PROFILE_FILE"'
          );
          arenaSupportOps.makeStub(
            stubs,
            "rustc",
            Arr.join(
              [
                'if [ "$1" = "--print" ] && [ "$2" = "sysroot" ]; then',
                `  printf "%s\\n" "${sysroot}"`,
                "else",
                `  printf "host: ${GNU_HOST}\\nLLVM version: 1.2.3\\n"`,
                "fi",
              ],
              "\n"
            )
          );
          arenaSupportOps.makeStub(
            stubs,
            "cargo",
            Arr.join(
              [
                `printf "%s\\n" "$RUSTFLAGS" >> "${cargoLog}"`,
                `mkdir -p "$CARGO_TARGET_DIR/${GNU_HOST}/release"`,
                `cp "${trainer}" "$CARGO_TARGET_DIR/${GNU_HOST}/release/proofseam-kcheck"`,
              ],
              "\n"
            )
          );
          if (badPathProfdata) {
            arenaSupportOps.makeStub(
              stubs,
              "llvm-profdata",
              'echo "LLVM version 9.9.9"'
            );
          }
          return { stubs, cargoLog };
        };

        const runWithPath = (stubs: string, outDir: string) =>
          spawnSync(
            "bun",
            ["run", script, "build", "--out-dir", outDir, init, std],
            {
              encoding: "utf8",
              env: {
                ...process.env,
                LLVM_PROFDATA: "",
                PATH: pathWithoutProfdata(stubs),
              },
            }
          );

        const missingCase = makeEnvStubs("missing", emptySysroot, false);
        const missingRes = runWithPath(
          missingCase.stubs,
          path.join(dir, "out-missing")
        );
        assert.notStrictEqual(missingRes.status, 0);
        assert.isTrue(
          Str.includes("llvm-tools")(missingRes.stderr),
          missingRes.stderr
        );
        assert.isTrue(
          Str.includes("rustup component add llvm-tools")(missingRes.stderr),
          missingRes.stderr
        );
        assert.isTrue(
          Str.includes(
            path.join(
              emptySysroot,
              "lib",
              "rustlib",
              GNU_HOST,
              "bin",
              "llvm-profdata"
            )
          )(missingRes.stderr),
          missingRes.stderr
        );
        assert.isFalse(fs.existsSync(missingCase.cargoLog));

        const mismatchCase = makeEnvStubs("mismatch", emptySysroot, true);
        const mismatchRes = runWithPath(
          mismatchCase.stubs,
          path.join(dir, "out-mismatch")
        );
        assert.notStrictEqual(mismatchRes.status, 0);
        assert.isTrue(
          Str.includes("llvm-tools")(mismatchRes.stderr),
          mismatchRes.stderr
        );
        assert.isTrue(
          Str.includes("rustup component add llvm-tools")(mismatchRes.stderr),
          mismatchRes.stderr
        );
        assert.isTrue(
          Str.includes("LLVM version 1.2.3")(mismatchRes.stderr),
          mismatchRes.stderr
        );
        assert.isFalse(fs.existsSync(mismatchCase.cargoLog));

        const okCase = makeEnvStubs("ok", fullSysroot, false);
        const okOut = path.join(dir, "out-ok");
        const okRes = runWithPath(okCase.stubs, okOut);
        assert.strictEqual(okRes.status, 0, okRes.stdout + okRes.stderr);
        const okInfo = readLines(path.join(okOut, "build-info.txt"));
        assert.isTrue(okInfo.includes(`llvm_profdata=${sysrootProfdata}`));
      }),
    (dir) =>
      Effect.sync(() => {
        fs.rmSync(dir, { recursive: true, force: true });
      })
  );
