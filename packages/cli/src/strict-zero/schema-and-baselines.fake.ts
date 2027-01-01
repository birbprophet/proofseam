import fs from "node:fs";
import { syncBuiltinESMExports } from "node:module";
import * as path from "node:path";

import { expect, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as Rec from "effect/Record";
import * as R from "effect/Result";
import * as Schema from "effect/Schema";
import * as T from "effect/String";

import type { AnyRec } from "../cli-shared.ts";
import {
  DEFAULT_BASELINE_FILE,
  strictConfigRefusals,
  verifyStrictZeroAnalysisResult,
} from "../strict-zero.ts";
import {
  boundary,
  captureMain,
  cleanConfig,
  commands,
  crate,
  decodeEvidence,
  gate,
  makeTempDir,
  strictZeroOps,
  witnessScan,
} from "./fixtures.fake.ts";
import {
  schemaKeys,
  strictZeroVariantOps,
  variants,
} from "./schema-variants.fake.ts";

const { writeText } = strictZeroOps;
const { acceptedPair, buildCase } = strictZeroVariantOps;

export const registerSchemaAndBaselineTests = (): void => {
  it("classifies every schema path for both values across all strict commands", async () => {
    expect(new Set(Rec.keys(variants))).toEqual(schemaKeys());
    const suspended = Schema.suspend(() =>
      Schema.Struct({ legacy: Schema.String })
    );
    const transformed = suspended.pipe(
      Schema.decodeTo(Schema.Struct({ current: Schema.String }))
    );
    expect(schemaKeys(transformed.ast)).toEqual(new Set(["legacy", "current"]));
    for (const fresh of [{ future: false }, { witness: { future: null } }])
      expect(strictConfigRefusals({ ...gate, ...fresh })).toHaveLength(1);
    const dir = makeTempDir("ps-policy-");
    try {
      writeText(
        dir,
        "src/pure.ts",
        "export const add = (a: number, b: number) => a + b;"
      );
      for (const [key, pair] of Rec.toEntries(variants)) {
        for (const [i, value] of pair.entries()) {
          const cfg = buildCase(key, value);
          const expected =
            i === 0 && A.contains(["version", "mode", "witness"], key) ? 0 : 2;
          const ordinary = key === "version" && i === 1 ? 1 : expected;
          writeText(dir, "proofseam.json", JSON.stringify(cfg));
          for (const cmd of commands) {
            const result = await captureMain([
              ...cmd,
              "--strict-zero",
              "--cwd",
              dir,
              "--json",
            ]);
            const label = JSON.stringify([key, cmd, cfg, result.stderr]);
            const formula = key === "witness.mathPaths" && cmd[0] !== "witness";
            const code = formula ? i : ordinary;
            expect(result.code, label).toBe(code);
            if (code !== 1 && cmd[0] === "check" && acceptedPair(key, i)) {
              const report = decodeEvidence(result.stdout);
              witnessScan(report);
              continue;
            }
            if (code !== 2) continue;
            expect(result.stdout, label).toContain(
              T.replace("*", "core")(T.replaceAll("[]", "[0]")(key))
            );
          }
        }
      }
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });

  it("requires explicit gate mode even when the decoder supplies a default", async () => {
    const dir = makeTempDir("ps-mode-");
    try {
      writeText(
        dir,
        "src/pure.ts",
        "export const add = (a: number, b: number) => a + b;"
      );
      for (const config of [undefined, { version: 1, witness: {} }]) {
        if (config !== undefined)
          writeText(dir, "proofseam.json", JSON.stringify(config));
        for (const cmd of commands) {
          const result = await captureMain([
            ...cmd,
            "--strict-zero",
            "--cwd",
            dir,
            "--json",
          ]);
          expect(result.code).toBe(2);
          expect(result.stdout).toContain("mode");
        }
      }
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });

  it("requires strict decoding before policy across all analysis entry points", async () => {
    const dir = makeTempDir("ps-decode-");
    try {
      writeText(
        dir,
        "src/pure.ts",
        "export const add = (a: number, b: number) => a + b;"
      );
      for (const config of [
        { ...gate, mode: "ADVISORY" },
        { ...gate, mode: 123 },
        { ...gate, witness: { exlude: ["src/**"] } },
        { ...gate, witness: { basline: "b.json" } },
        ...A.map(
          [
            { excludeCfgTest: "true" },
            { trimWorkspace: 1 },
            { allowedNoStdDeps: null },
            { allowedFeatures: null },
            { allowedCrateTypes: null },
          ],
          (v) => ({ ...gate, realize: { crates: [{ ...crate, ...v }] } })
        ),
        { ...gate, ignoreWarnings: true },
        {
          ...gate,
          coverage: {
            boundaries: { core: { ...boundary, exlude: ["src/a.ts"] } },
          },
        },
        {},
        [],
        "gate",
        null,
        { ...gate, coverage: { version: 1, boundaries: { core: boundary } } },
        { ...gate, witness: { baseline: "a\u0000b" } },
        ...A.flatMap(["exclude", "include", "baseline"], (k) =>
          A.map([null, []], (v) => ({ ...gate, witness: { [k]: v } }))
        ),
        ...A.map([null, []], (exclude) => ({
          ...gate,
          coverage: { boundaries: { core: { ...boundary, exclude } } },
        })),
      ]) {
        writeText(dir, "proofseam.json", JSON.stringify(config));
        for (const cmd of commands) {
          const result = await captureMain([
            ...cmd,
            "--strict-zero",
            "--cwd",
            dir,
          ]);
          expect(result.code, JSON.stringify([config, cmd])).toBe(1);
        }
      }
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });

  it("tracks baseline creation and removal at every observation across all commands", async () => {
    const dir = makeTempDir("ps-race-");
    const file = path.join(dir, DEFAULT_BASELINE_FILE);
    const empty = C.makeBaselineManifest([]);
    expect(R.isSuccess(empty)).toBe(true);
    const manifest = JSON.stringify(R.getOrUndefined(empty));
    const stat = fs.lstatSync;
    try {
      writeText(dir, "proofseam.json", cleanConfig);
      writeText(dir, "src/pure.ts", "export const x = 1;");
      for (const cmd of commands)
        for (const step of [1, 2, 3])
          for (const transient of [true, false]) {
            let n = 0;
            fs.lstatSync = new Proxy(stat, {
              apply(target, _self, args: Parameters<typeof fs.lstatSync>) {
                if (args[0] !== file) return target(...args);
                n += 1;
                if (n === step) fs.writeFileSync(file, manifest);
                const result = target(...args);
                if (n === step && transient) fs.unlinkSync(file);
                return result;
              },
            });
            syncBuiltinESMExports();
            const result = await captureMain([
              ...cmd,
              "--strict-zero",
              "--cwd",
              dir,
              "--json",
            ]);
            fs.lstatSync = stat;
            syncBuiltinESMExports();
            fs.rmSync(file, { force: true });
            expect(
              result.code,
              JSON.stringify([cmd, step, transient, result])
            ).toBe(2);
            expect(
              Schema.decodeSync(Schema.fromJsonString(Schema.Unknown))(
                result.stdout
              )
            ).toMatchObject({
              ok: false,
              baseline: {
                action: "none",
                existed: true,
                read: false,
                wrote: false,
                path: DEFAULT_BASELINE_FILE,
              },
            });
          }
    } finally {
      fs.lstatSync = stat;
      syncBuiltinESMExports();
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });

  it("checks every field of the witness result against the clean report model", async () => {
    const dir = makeTempDir("ps-report-");
    try {
      writeText(dir, "proofseam.json", cleanConfig);
      writeText(dir, "src/lib.rs", "pub fn f() -> u32 { 1 }");
      for (const cmd of commands)
        expect(
          (await captureMain([...cmd, "--cwd", dir, "--strict-zero"])).code
        ).toBe(0);
      const argv = ["witness", "analyze", "--strict-zero", "--cwd", dir];
      const res = await captureMain([...argv, "--json"]);
      const report = Schema.decodeSync(Schema.fromJsonString(W.AnalysisReport))(
        res.stdout
      );
      expect(verifyStrictZeroAnalysisResult(report)).toEqual([]);
      const fields: Readonly<AnyRec> = report;
      const base: Readonly<AnyRec> = report.baseline ?? {};
      for (const k of Rec.keys(fields))
        expect(
          verifyStrictZeroAnalysisResult(Rec.remove(fields, k)).length,
          k
        ).toBeGreaterThan(0);
      for (const k of Rec.keys(base))
        expect(
          verifyStrictZeroAnalysisResult({
            ...report,
            baseline: Rec.remove(base, k),
          }).length,
          k
        ).toBeGreaterThan(0);
      for (const fault of [
        { tool: "other" },
        { future: true },
        { baseline: { ...report.baseline, future: true } },
        { preview: true },
        { fix: true },
        { dryRun: true },
        { mode: "advisory" },
        { baseline: { ...report.baseline, read: true } },
        { baseline: { ...report.baseline, wrote: true } },
        { baseline: { ...report.baseline, existed: true } },
        {
          baseline: { ...report.baseline, action: "check" },
          preview: true,
          dryRun: true,
          mode: "advisory",
        },
      ])
        expect(
          verifyStrictZeroAnalysisResult({ ...report, ...fault }).length
        ).toBeGreaterThan(0);
      writeText(
        dir,
        "proofseam.json",
        JSON.stringify({ ...gate, witness: { mathPaths: ["src/*.rs"] } })
      );
      for (const cmd of commands)
        expect(
          (await captureMain([...cmd, "--cwd", dir, "--strict-zero"])).code
        ).toBe(cmd[0] === "witness" ? 2 : 0);
      for (const flag of ["--help", "--version"])
        expect((await captureMain([...argv, flag])).code).toBe(0);
      expect(
        (await captureMain(["witness", "analyze", "--strict-zero", "--cwd"]))
          .code
      ).toBe(1);
      writeText(
        dir,
        "proofseam.json",
        JSON.stringify({ ...gate, witness: { baseline: "custom.json" } })
      );
      writeText(dir, "custom.json", "");
      for (const cmd of commands) {
        const result = await captureMain([
          ...cmd,
          "--cwd",
          dir,
          "--strict-zero",
          "--json",
        ]);
        expect(
          Schema.decodeSync(Schema.fromJsonString(Schema.Unknown))(
            result.stdout
          )
        ).toMatchObject({
          ok: false,
          baseline: {
            path: "custom.json",
            existed: true,
            read: false,
            wrote: false,
          },
        });
      }
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });
};
