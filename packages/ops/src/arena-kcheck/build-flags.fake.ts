import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { parseBuildArgs } from "../arena-kcheck.ts";
import { buildHelperOps } from "./build-helpers.ts";
import { arenaSupportOps } from "./support.fake.ts";
import type { TargetCpu } from "./types.ts";

const GNU_HOST = "x86_64-unknown-linux-gnu";
const SELECT_FLAG = "-C llvm-args=-pgo-instr-select=false";

const readLines = (filePath: string): ReadonlyArray<string> =>
  Arr.filter(
    Str.split("\n")(
      new TextDecoder("utf-8", { fatal: true }).decode(
        fs.readFileSync(filePath)
      )
    ),
    (line) => line !== ""
  );

export const testParseBuildArgsAndFlags = () =>
  Effect.gen(function* () {
    const helpShort = parseBuildArgs(["-h"]);
    assert.isTrue(helpShort.ok && helpShort.help);
    const helpLong = parseBuildArgs(["--help"]);
    assert.isTrue(helpLong.ok && helpLong.help);

    assert.strictEqual(buildHelperOps.joinFlags("", "-C foo"), "-C foo");
    assert.strictEqual(buildHelperOps.joinFlags("-C foo", ""), "-C foo");
    assert.strictEqual(
      buildHelperOps.joinFlags("  -C a  ", "  -C b  "),
      "-C a -C b"
    );
    assert.strictEqual(buildHelperOps.joinFlags("   ", "   "), "");

    assert.strictEqual(
      buildHelperOps.instrumentedBinaryPath("/tmp/arena-out", GNU_HOST),
      path.join(
        "/tmp/arena-out",
        "instrumented",
        GNU_HOST,
        "release",
        "proofseam-kcheck"
      )
    );

    const missingBase = buildHelperOps.formatMissingLlvmToolsError(
      "/sys/bin/llvm-profdata"
    );
    assert.isTrue(Str.includes("llvm-tools")(missingBase));
    assert.isTrue(Str.includes("rustup component add llvm-tools")(missingBase));
    assert.isTrue(Str.includes("/sys/bin/llvm-profdata")(missingBase));
    const missingDetailed = buildHelperOps.formatMissingLlvmToolsError(
      "/sys/bin/llvm-profdata",
      "mismatch detail"
    );
    assert.isTrue(
      Str.includes("rustup component add llvm-tools")(missingDetailed)
    );
    assert.isTrue(Str.includes("mismatch detail")(missingDetailed));

    const targetCpus: ReadonlyArray<TargetCpu> = [
      "portable",
      "x86-64-v3",
      "native",
    ];
    const rustflagSpecs: ReadonlyArray<{
      readonly args: ReadonlyArray<string>;
      readonly expected: string;
    }> = [
      { args: [], expected: "" },
      {
        args: ["--rustflags", "-C llvm-args=-inline-threshold=500"],
        expected: "-C llvm-args=-inline-threshold=500",
      },
      {
        args: [
          "--rustflags=-C llvm-args=-a=1",
          "--rustflags",
          "  -C llvm-args=-b=2  ",
        ],
        expected: "-C llvm-args=-a=1 -C llvm-args=-b=2",
      },
    ];
    const corpusSpecs: ReadonlyArray<{
      readonly args: ReadonlyArray<string>;
      readonly corpora: ReadonlyArray<string>;
      readonly initPath: string;
      readonly stdPath: string;
      readonly positional: ReadonlyArray<string>;
    }> = [
      {
        args: ["/tmp/init.ndjson", "/tmp/std.ndjson"],
        corpora: [],
        initPath: "",
        stdPath: "",
        positional: ["/tmp/init.ndjson", "/tmp/std.ndjson"],
      },
      {
        args: ["--init", "/tmp/i.ndjson", "--std", "/tmp/s.ndjson"],
        corpora: [],
        initPath: "/tmp/i.ndjson",
        stdPath: "/tmp/s.ndjson",
        positional: [],
      },
      {
        args: ["--corpus", "/tmp/custom.ndjson"],
        corpora: ["/tmp/custom.ndjson"],
        initPath: "",
        stdPath: "",
        positional: [],
      },
      {
        args: ["--corpus=/tmp/a.ndjson", "--corpus", "/tmp/b.ndjson"],
        corpora: ["/tmp/a.ndjson", "/tmp/b.ndjson"],
        initPath: "",
        stdPath: "",
        positional: [],
      },
    ];
    const reuseSpecs: ReadonlyArray<{
      readonly args: ReadonlyArray<string>;
      readonly reused: boolean;
      readonly reusedPath: string;
    }> = [
      { args: [], reused: false, reusedPath: "" },
      { args: ["--reuse-instrumented"], reused: true, reusedPath: "" },
      {
        args: ["--reuse-instrumented=/tmp/instr-bin"],
        reused: true,
        reusedPath: "/tmp/instr-bin",
      },
    ];
    const trainModes: ReadonlyArray<{
      readonly args: ReadonlyArray<string>;
      readonly parallel: boolean;
    }> = [
      { args: [], parallel: true },
      { args: ["--serial-train"], parallel: false },
    ];

    yield* exhaustive({
      axes: {
        targetCpu: targetCpus,
        rustflagsSpec: rustflagSpecs,
        corpusSpec: corpusSpecs,
        reuseSpec: reuseSpecs,
        trainMode: trainModes,
      },
      prop: ({ targetCpu, rustflagsSpec, corpusSpec, reuseSpec, trainMode }) =>
        Effect.sync(() => {
          const argv = [
            "--target-cpu",
            targetCpu,
            ...rustflagsSpec.args,
            ...reuseSpec.args,
            ...trainMode.args,
            ...corpusSpec.args,
          ];
          const parsed = parseBuildArgs(argv);
          assert.isTrue(parsed.ok && !parsed.help, Arr.join(argv, " "));
          if (!parsed.ok || parsed.help) return;
          assert.strictEqual(parsed.value.targetCpu, targetCpu);
          assert.strictEqual(
            parsed.value.extraRustflags,
            rustflagsSpec.expected
          );
          assert.deepStrictEqual(parsed.value.corpora, corpusSpec.corpora);
          assert.strictEqual(parsed.value.initPath, corpusSpec.initPath);
          assert.strictEqual(parsed.value.stdPath, corpusSpec.stdPath);
          assert.deepStrictEqual(
            parsed.value.positional,
            corpusSpec.positional
          );
          assert.strictEqual(parsed.value.reuseInstrumented, reuseSpec.reused);
          assert.strictEqual(
            parsed.value.reuseInstrumentedPath,
            reuseSpec.reusedPath
          );
          assert.strictEqual(parsed.value.parallelTrain, trainMode.parallel);

          const codegen = buildHelperOps.pgoCodegenFlags(
            targetCpu,
            parsed.value.extraRustflags
          );
          assert.isTrue(Str.includes(SELECT_FLAG)(codegen));
          if (targetCpu === "portable") {
            assert.isFalse(Str.includes("-C target-cpu=")(codegen));
          } else {
            assert.isTrue(
              Str.startsWith(`-C target-cpu=${targetCpu} `)(codegen)
            );
          }
          if (rustflagsSpec.expected !== "") {
            assert.isTrue(Str.endsWith(` ${rustflagsSpec.expected}`)(codegen));
          }
          assert.strictEqual(codegen, Str.trim(codegen));
          assert.isFalse(Str.includes("  ")(codegen));
        }),
    });

    const badCases: ReadonlyArray<ReadonlyArray<string>> = [
      ["--rustflags"],
      ["--rustflags", ""],
      ["--rustflags", "   "],
      ["--rustflags="],
      ["--rustflags=   "],
      ["--rustflags", "-C foo\n-C bar"],
      ["--corpus"],
      ["--corpus", ""],
      ["--corpus", "   "],
      ["--corpus="],
      ["--corpus", "/tmp/a.ndjson\n/tmp/b.ndjson"],
      ["--corpus", "/tmp/c.ndjson", "--init", "/tmp/i.ndjson"],
      ["--corpus", "/tmp/c.ndjson", "--std", "/tmp/s.ndjson"],
      ["--corpus", "/tmp/c.ndjson", "/tmp/pos.ndjson"],
      ["--reuse-instrumented="],
      ["--reuse-instrumented=   "],
      ["--reuse-instrumented=/tmp/a", "--reuse-instrumented=/tmp/b"],
      ["--reuse-instrumented=/tmp/a\n/tmp/b"],
      ["--target-cpu", "invalid-cpu"],
      ["--target-cpu", "--reuse-instrumented"],
      ["--rustflags", "--reuse-instrumented"],
      ["--rustflags", "--reuse-instrumented=/tmp/instr-bin"],
      ["--rustflags", "--corpus", "/tmp/c.ndjson"],
      ["--rustflags", "--rustflags", "-C opt-level=3"],
      ["--rustflags", "--"],
      ["--corpus", "--reuse-instrumented"],
      ["--repo", "--out-dir", "/tmp/out"],
      ["--out-dir", "--reuse-instrumented"],
      ["--init", "--std", "/tmp/s.ndjson"],
      ["--std", "--reuse-instrumented"],
      ["--allow-axiom", "--strict-axioms"],
      ["--unknown-flag"],
      ["a.ndjson", "b.ndjson", "c.ndjson"],
    ];
    for (const argv of badCases) {
      const res = parseBuildArgs(argv);
      assert.isFalse(res.ok, `expected failure: ${Arr.join(argv, " ")}`);
    }
  });

const setupBuildStubs = (dir: string) => {
  const stubs = path.join(dir, "stubs");
  fs.mkdirSync(stubs, { recursive: true });
  const cargoLog = path.join(dir, "cargo.log");
  const trainerLog = path.join(dir, "trainer.log");
  const trainer = arenaSupportOps.makeStub(
    stubs,
    "trainer",
    Arr.join(
      [
        `printf "%s|%s\\n" "$LLVM_PROFILE_FILE" "$*" >> "${trainerLog}"`,
        'echo profile > "$LLVM_PROFILE_FILE"',
      ],
      "\n"
    )
  );
  const noopTrainer = arenaSupportOps.makeStub(stubs, "noop-trainer", "exit 0");
  arenaSupportOps.makeStub(
    stubs,
    "rustc",
    `printf "host: ${GNU_HOST}\\nLLVM version: 1.2.3\\n"`
  );
  arenaSupportOps.makeStub(
    stubs,
    "cargo",
    Arr.join(
      [
        `printf "%s|%s\\n" "$CARGO_TARGET_DIR" "$RUSTFLAGS" >> "${cargoLog}"`,
        `mkdir -p "$CARGO_TARGET_DIR/${GNU_HOST}/release"`,
        `cp "${trainer}" "$CARGO_TARGET_DIR/${GNU_HOST}/release/proofseam-kcheck"`,
      ],
      "\n"
    )
  );
  const profdata = arenaSupportOps.makeStub(
    stubs,
    "profdata",
    'if [ "$1" = "--version" ]; then echo "LLVM version 1.2.3"; else echo merged > "$3"; fi'
  );
  return { stubs, cargoLog, trainerLog, profdata, noopTrainer };
};

export const testBuildFlagsAndReuseCli = (script: string) =>
  Effect.acquireUseRelease(
    Effect.sync(() =>
      fs.realpathSync(
        fs.mkdtempSync(path.join(os.tmpdir(), "arena-build-flags-mbt-"))
      )
    ),
    (dir) =>
      Effect.sync(() => {
        const { stubs, cargoLog, trainerLog, profdata, noopTrainer } =
          setupBuildStubs(dir);
        const init = path.join(dir, "init.ndjson");
        const std = path.join(dir, "std.ndjson");
        const customOne = path.join(dir, "custom-1.ndjson");
        const customTwo = path.join(dir, "custom-2.ndjson");
        const customDir = path.join(dir, "custom-dir");
        const emptyDir = path.join(dir, "empty-dir");
        fs.mkdirSync(customDir, { recursive: true });
        fs.mkdirSync(emptyDir, { recursive: true });
        fs.writeFileSync(init, "init\n");
        fs.writeFileSync(std, "std\n");
        fs.writeFileSync(customOne, "custom1\n");
        fs.writeFileSync(customTwo, "custom2\n");
        fs.writeFileSync(path.join(customDir, "b.ndjson"), "dir-b\n");
        fs.writeFileSync(path.join(customDir, "a.ndjson"), "dir-a\n");
        fs.writeFileSync(path.join(customDir, "notes.txt"), "ignored\n");

        const runBuild = (args: ReadonlyArray<string>) =>
          spawnSync("bun", ["run", script, "build", ...args], {
            encoding: "utf8",
            env: {
              ...process.env,
              INIT: path.join(dir, "missing-init.ndjson"),
              STD: path.join(dir, "missing-std.ndjson"),
              LLVM_PROFDATA: profdata,
              PATH: `${stubs}${path.delimiter}${process.env["PATH"] ?? ""}`,
            },
          });

        const outBase = path.join(dir, "out-base");
        const extraFlagA = "-C llvm-args=-inline-threshold=500";
        const extraFlagB = "-C llvm-args=-unroll-threshold=300";
        const baseRes = runBuild([
          "--out-dir",
          outBase,
          "--target-cpu",
          "portable",
          "--rustflags",
          extraFlagA,
          `--rustflags=${extraFlagB}`,
          init,
          std,
        ]);
        assert.strictEqual(baseRes.status, 0, baseRes.stdout + baseRes.stderr);
        const baseCalls = readLines(cargoLog);
        assert.strictEqual(baseCalls.length, 2);
        const expectedCodegen = `${SELECT_FLAG} ${extraFlagA} ${extraFlagB}`;
        assert.isTrue(
          Str.includes(`|${expectedCodegen} -C profile-generate=`)(
            baseCalls[0] ?? ""
          ),
          baseCalls[0]
        );
        assert.isTrue(
          Str.includes(`|${expectedCodegen} -C profile-use=`)(
            baseCalls[1] ?? ""
          ),
          baseCalls[1]
        );
        const baseInfo = readLines(path.join(outBase, "build-info.txt"));
        assert.isTrue(
          baseInfo.includes(`extra_rustflags=${extraFlagA} ${extraFlagB}`)
        );
        assert.isTrue(baseInfo.includes(`rustflags=${expectedCodegen}`));
        assert.isTrue(baseInfo.includes("instrumented_reused=false"));
        assert.isTrue(baseInfo.includes("corpus_mode=default"));
        const persisted = buildHelperOps.instrumentedBinaryPath(
          outBase,
          GNU_HOST
        );
        assert.isTrue(fs.existsSync(persisted));

        fs.rmSync(cargoLog, { force: true });
        fs.rmSync(trainerLog, { force: true });
        const reuseRes = runBuild([
          "--out-dir",
          outBase,
          "--target-cpu",
          "native",
          "--reuse-instrumented",
          "--corpus",
          customOne,
          "--rustflags",
          "-C llvm-args=-pgo-instr-select=true",
        ]);
        assert.strictEqual(
          reuseRes.status,
          0,
          reuseRes.stdout + reuseRes.stderr
        );
        const reuseCalls = readLines(cargoLog);
        assert.strictEqual(reuseCalls.length, 1);
        assert.isFalse(
          Str.includes("-C profile-generate=")(reuseCalls[0] ?? "")
        );
        assert.isTrue(
          Str.includes(
            `-C target-cpu=native ${SELECT_FLAG} -C llvm-args=-pgo-instr-select=true -C profile-use=`
          )(reuseCalls[0] ?? ""),
          reuseCalls[0]
        );
        const reuseTrainCalls = readLines(trainerLog);
        assert.strictEqual(reuseTrainCalls.length, 2);
        assert.isTrue(
          Arr.every(reuseTrainCalls, (line) =>
            Str.includes(fs.realpathSync(customOne))(line)
          )
        );
        assert.isTrue(
          Arr.some(reuseTrainCalls, (line) => Str.includes("--jobs 1 ")(line))
        );
        assert.isTrue(
          Arr.some(reuseTrainCalls, (line) => Str.includes("--jobs 4 ")(line))
        );
        const reuseInfo = readLines(path.join(outBase, "build-info.txt"));
        assert.isTrue(reuseInfo.includes("instrumented_reused=true"));
        assert.isTrue(reuseInfo.includes("corpus_mode=custom"));
        assert.isTrue(
          reuseInfo.includes(`corpus_0_path=${fs.realpathSync(customOne)}`)
        );

        fs.rmSync(cargoLog, { force: true });
        fs.rmSync(trainerLog, { force: true });
        const outDirCorpus = path.join(dir, "out-dir-corpus");
        const dirCorpusRes = runBuild([
          "--out-dir",
          outDirCorpus,
          `--reuse-instrumented=${persisted}`,
          "--serial-train",
          "--corpus",
          customDir,
        ]);
        assert.strictEqual(
          dirCorpusRes.status,
          0,
          dirCorpusRes.stdout + dirCorpusRes.stderr
        );
        assert.strictEqual(readLines(cargoLog).length, 1);
        const dirTrainCalls = readLines(trainerLog);
        assert.strictEqual(dirTrainCalls.length, 4);
        assert.isTrue(Str.includes("a.ndjson")(dirTrainCalls[0] ?? ""));
        assert.isTrue(Str.includes("a.ndjson")(dirTrainCalls[1] ?? ""));
        assert.isTrue(Str.includes("b.ndjson")(dirTrainCalls[2] ?? ""));
        assert.isTrue(Str.includes("b.ndjson")(dirTrainCalls[3] ?? ""));
        const dirInfo = readLines(path.join(outDirCorpus, "build-info.txt"));
        assert.isTrue(dirInfo.includes("instrumented_reused=true"));
        assert.isTrue(
          dirInfo.includes(`instrumented_binary=${fs.realpathSync(persisted)}`)
        );

        const failCases: ReadonlyArray<{
          readonly args: ReadonlyArray<string>;
          readonly snippet: string;
        }> = [
          {
            args: [
              "--out-dir",
              path.join(dir, "fresh-missing"),
              "--reuse-instrumented",
              "--corpus",
              customTwo,
            ],
            snippet: "cannot reuse instrumented binary",
          },
          {
            args: [
              "--out-dir",
              path.join(dir, "fresh-bad-path"),
              `--reuse-instrumented=${path.join(dir, "does-not-exist")}`,
              "--corpus",
              customTwo,
            ],
            snippet: "cannot reuse instrumented binary",
          },
          {
            args: [
              "--out-dir",
              path.join(dir, "fresh-noop"),
              `--reuse-instrumented=${noopTrainer}`,
              "--corpus",
              customTwo,
            ],
            snippet: "no non-empty",
          },
          {
            args: [
              "--out-dir",
              path.join(dir, "fresh-empty-dir"),
              "--corpus",
              emptyDir,
            ],
            snippet: "no readable non-empty .ndjson",
          },
          {
            args: [
              "--out-dir",
              path.join(dir, "fresh-dup"),
              "--corpus",
              customOne,
              "--corpus",
              customOne,
            ],
            snippet: "duplicate corpus input",
          },
          {
            args: [
              "--out-dir",
              path.join(dir, "fresh-conflict"),
              "--corpus",
              customOne,
              "--init",
              init,
            ],
            snippet: "cannot combine --corpus",
          },
          {
            args: [
              "--out-dir",
              outBase,
              "--rustflags",
              "--reuse-instrumented",
              "--corpus",
              customOne,
            ],
            snippet: "requires a value before option --reuse-instrumented",
          },
        ];
        for (const item of failCases) {
          fs.rmSync(cargoLog, { force: true });
          const res = runBuild(item.args);
          assert.notStrictEqual(res.status, 0, res.stdout + res.stderr);
          assert.isTrue(
            Str.includes(item.snippet)(res.stderr),
            `expected ${item.snippet} in: ${res.stderr}`
          );
          assert.isFalse(fs.existsSync(cargoLog));
        }
      }),
    (dir) =>
      Effect.sync(() => {
        fs.rmSync(dir, { recursive: true, force: true });
      })
  );
