import { existsSync, mkdtempSync, readFileSync, rmSync } from "node:fs";
import { delimiter, join } from "node:path";

import { findAeneasTools } from "@proofseam/core/realize/rust-toolchain";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import {
  type ProcResult,
  runProcSafe,
} from "../../../core/src/realize/proc.ts";
import {
  compileLeanAsync,
  listLeanFiles,
} from "../../../core/src/realize/rust-crate-lean.ts";
import {
  elanBin,
  isolatedTempRoot,
} from "../../../core/src/realize/rust-guard.ts";
import {
  CRATE,
  CRATE_DIR,
  KCHECK_REALIZE_CONTRACT,
  PURE_MODULES,
  type RealizeCheck,
  type RealizeContract,
  type RealizeEvidence,
  type RealizeReport,
  SOURCE_ENTRIES,
  STEP_TIMEOUT_MS,
} from "./realize-contract.ts";

const decodeStrictUtf8 = (bytes: Buffer): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(bytes);

const readUtf8File = (file: string): string =>
  decodeStrictUtf8(readFileSync(file));

export const readPureSources = (
  rootDir: string
): ReadonlyMap<string, string> => {
  const srcDir = join(rootDir, CRATE_DIR, "src");
  return new Map(
    Arr.flatMap(
      ["lib", ...Arr.map(SOURCE_ENTRIES, (entry) => entry.file)],
      (module) => {
        const file = join(srcDir, `${module}.rs`);
        return existsSync(file) ? [[module, readUtf8File(file)] as const] : [];
      }
    )
  );
};

const charonPattern = (name: string): string => `${CRATE}::${name}`;

const readIf = (file: string): string =>
  existsSync(file) ? readUtf8File(file) : "";

const failure = (name: string, result: ProcResult): RealizeCheck => ({
  name,
  ok: false,
  detail: Str.takeRight(400)(Str.trim(`${result.stderr}\n${result.stdout}`)),
});

export const realizeExtractOps = {
  extractPureModules: (input: {
    readonly rootDir: string;
    readonly contract?: RealizeContract | undefined;
    readonly reportOf: (checks: ReadonlyArray<RealizeCheck>) => RealizeReport;
    readonly evaluateRealizeEvidence: (evInput: {
      readonly evidence: RealizeEvidence;
      readonly contract?: RealizeContract | undefined;
    }) => RealizeReport;
  }): Effect.Effect<RealizeReport> => {
    const contract = input.contract ?? KCHECK_REALIZE_CONTRACT;
    const sources = readPureSources(input.rootDir);
    const tools = findAeneasTools({ workspaceRoot: input.rootDir });
    if (tools === undefined)
      return Effect.succeed(
        input.reportOf([
          {
            name: "toolchain",
            ok: false,
            detail: "Charon/Aeneas toolchain unavailable",
          },
        ])
      );
    const extract = (
      stage: string,
      label: string,
      starts: ReadonlyArray<string>,
      extra: ReadonlyArray<string>
    ) => {
      const llbc = join(stage, `${label}.llbc`);
      return runProcSafe({
        cmd: tools.charon,
        args: [
          "cargo",
          "--preset=aeneas",
          `--dest-file=${llbc}`,
          ...Arr.flatMap(starts, (start) => ["--start-from", start]),
          ...extra,
          "--",
          "--locked",
          "--manifest-path",
          join(input.rootDir, CRATE_DIR, "Cargo.toml"),
          "--lib",
        ],
        cwd: stage,
        env: { CARGO_TARGET_DIR: join(stage, `target-${label}`) },
        timeoutMs: STEP_TIMEOUT_MS,
      }).pipe(Effect.map((result) => ({ llbc, result })));
    };
    return Effect.acquireUseRelease(
      Effect.sync(() =>
        mkdtempSync(join(isolatedTempRoot(), "proofseam-kcheck-realize-"))
      ),
      (stage) =>
        Effect.gen(function* () {
          const [whole, subset] = yield* Effect.all(
            [
              extract(
                stage,
                "whole",
                Arr.map(PURE_MODULES, (module) => `${CRATE}::${module}`),
                []
              ),
              extract(
                stage,
                "subset",
                Arr.map(contract.translated, charonPattern),
                Arr.flatMap(
                  [
                    "core::hash::Hash",
                    "core::fmt::Debug",
                    "core::fmt::Display",
                  ],
                  (path) => ["--exclude", `{impl ${path} for _}`]
                )
              ),
            ],
            { concurrency: 2 }
          );
          if (whole.result.code !== 0 || subset.result.code !== 0)
            return input.reportOf([
              failure(
                "charon-extraction",
                whole.result.code !== 0 ? whole.result : subset.result
              ),
            ]);
          const leanDir = join(stage, "lean");
          const aeneas = yield* runProcSafe({
            cmd: tools.aeneas,
            args: ["-backend", "lean", "-dest", leanDir, subset.llbc],
            cwd: stage,
            timeoutMs: STEP_TIMEOUT_MS,
          });
          if (aeneas.code !== 0)
            return input.reportOf([failure("aeneas-translation", aeneas)]);
          const files = existsSync(leanDir) ? listLeanFiles(leanDir) : [];
          const [file] = files;
          if (file === undefined || files.length !== 1)
            return input.reportOf([
              {
                name: "aeneas-translation",
                ok: false,
                detail: `expected one Lean file, got ${String(files.length)}`,
              },
            ]);
          const lean = yield* compileLeanAsync({
            lean: elanBin("lean"),
            src: file,
            outOlean: join(stage, "kcheck.olean"),
            cwd: leanDir,
            leanPath: Arr.join(tools.leanPaths, delimiter),
          });
          if (lean.code !== 0)
            return input.reportOf([failure("lean-kernel", lean)]);
          return input.evaluateRealizeEvidence({
            contract,
            evidence: {
              charonCode: whole.result.code,
              aeneasCode: aeneas.code,
              leanCode: lean.code,
              llbc: readIf(whole.llbc),
              lean: readIf(file),
              sources,
            },
          });
        }),
      (stage) =>
        Effect.sync(() => rmSync(stage, { recursive: true, force: true }))
    );
  },
};
