import fs from "node:fs";

import { NodeServices } from "@effect/platform-node";
import { expect, it } from "@effect/vitest";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";

import type { AnyRec } from "../cli-shared.ts";
import { runCli } from "../index.ts";
import {
  DEFAULT_BASELINE_FILE,
  verifyStrictZeroAnalysisResult,
} from "../strict-zero.ts";
import {
  captureMain,
  cleanConfig,
  makeTempDir,
  parseOkJson,
  strictZeroOps,
} from "./fixtures.fake.ts";

const { writeText } = strictZeroOps;

const runCliRaw = (args: ReadonlyArray<string>) =>
  E.runPromiseExit(runCli(args).pipe(E.provide(NodeServices.layer)));

export const registerConfigAndPayloadTests = (): void => {
  it("refuses every configured exception field in proofseam.json across analyze, check, and witness analyze", async () => {
    const configs: ReadonlyArray<readonly [string, Readonly<AnyRec>]> = [
      ["mode advisory", { version: 1, mode: "advisory", witness: {} }],
      [
        "witness.baseline",
        { version: 1, mode: "gate", witness: { baseline: "missing.json" } },
      ],
      [
        "witness.include",
        { version: 1, mode: "gate", witness: { include: ["src/**"] } },
      ],
      [
        "witness.exclude",
        { version: 1, mode: "gate", witness: { exclude: ["src/skip.ts"] } },
      ],
      [
        "witness.governedConfigModules",
        {
          version: 1,
          mode: "gate",
          witness: { governedConfigModules: ["@acme/cfg"] },
        },
      ],
      [
        "witness.liveStateCalls",
        {
          version: 1,
          mode: "gate",
          witness: { liveStateCalls: ["oracle::price"] },
        },
      ],
      [
        "realize.excludeCfgTest",
        {
          version: 1,
          mode: "gate",
          witness: {},
          realize: { crates: [{ path: "crates/a", excludeCfgTest: true }] },
        },
      ],
      [
        "realize.trimWorkspace",
        {
          version: 1,
          mode: "gate",
          witness: {},
          realize: { crates: [{ path: "crates/a", trimWorkspace: true }] },
        },
      ],
      [
        "realize.allowedNoStdDeps",
        {
          version: 1,
          mode: "gate",
          witness: {},
          realize: {
            crates: [
              {
                path: "crates/a",
                allowedNoStdDeps: [{ name: "libm", exactVersion: "=0.2.16" }],
              },
            ],
          },
        },
      ],
      [
        "realize.allowedFeatures",
        {
          version: 1,
          mode: "gate",
          witness: {},
          realize: {
            crates: [{ path: "crates/a", allowedFeatures: ["libm/default"] }],
          },
        },
      ],
      [
        "realize.allowedCrateTypes",
        {
          version: 1,
          mode: "gate",
          witness: {},
          realize: {
            crates: [{ path: "crates/a", allowedCrateTypes: ["cdylib"] }],
          },
        },
      ],
      [
        "coverage.boundaries.exclude",
        {
          version: 1,
          mode: "gate",
          witness: {},
          coverage: {
            boundaries: {
              core: { include: ["src/**"], exclude: ["src/skip.ts"] },
            },
          },
        },
      ],
    ];
    for (const [label, cfg] of configs) {
      const dir = makeTempDir("ps-sz-cfg-");
      try {
        writeText(dir, "proofseam.json", JSON.stringify(cfg));
        writeText(dir, "src/pure.ts", "export const ok = 1;\n");
        for (const cmd of [
          ["analyze", "--cwd", dir, "--strict-zero"],
          ["check", "--cwd", dir, "--strict-zero"],
          ["witness", "analyze", "--cwd", dir, "--strict-zero"],
        ]) {
          const text = await captureMain(cmd);
          const json = await captureMain([...cmd, "--json"]);
          expect(text.code, `${label} / ${A.join(cmd, " ")} text`).toBe(2);
          expect(json.code, `${label} / ${A.join(cmd, " ")} json`).toBe(2);
          expect(parseOkJson(json.stdout).ok, `${label} json ok`).toBe(false);
        }
      } finally {
        fs.rmSync(dir, { recursive: true, force: true });
      }
    }
  });

  it("refuses findings, empty scans, and malformed analysis payloads with matching text and JSON verdicts", async () => {
    const emptyDir = makeTempDir("ps-sz-empty-");
    const dirtyDir = makeTempDir("ps-sz-dirty-");
    try {
      writeText(emptyDir, "proofseam.json", cleanConfig);
      writeText(dirtyDir, "proofseam.json", cleanConfig);
      writeText(dirtyDir, "src/bad.ts", "export const t = () => Date.now();\n");
      for (const [label, dir] of [
        ["empty scan", emptyDir],
        ["finding present", dirtyDir],
      ] as const) {
        for (const cmd of [
          ["analyze", "--cwd", dir, "--strict-zero"],
          ["check", "--cwd", dir, "--strict-zero"],
          ["witness", "analyze", "--cwd", dir, "--strict-zero"],
        ]) {
          const text = await captureMain(cmd);
          const json = await captureMain([...cmd, "--json"]);
          expect(text.code, `${label} / ${A.join(cmd, " ")} text`).toBe(2);
          expect(json.code, `${label} / ${A.join(cmd, " ")} json`).toBe(2);
          expect(parseOkJson(json.stdout).ok, `${label} json ok`).toBe(false);
        }
      }
      const previewWithoutFlag = await runCliRaw([
        "analyze",
        "--cwd",
        dirtyDir,
        "--preview",
      ]);
      expect(
        Exit.isSuccess(previewWithoutFlag) &&
          previewWithoutFlag.value.exitCode === 0
      ).toBe(true);
    } finally {
      fs.rmSync(emptyDir, { recursive: true, force: true });
      fs.rmSync(dirtyDir, { recursive: true, force: true });
    }

    const valid = {
      tool: "proofseam",
      command: "analyze",
      mode: "check",
      ok: true,
      preview: false,
      dryRun: false,
      scannedFiles: 2,
      findings: [],
      regressions: [],
      fix: false,
      lang: "auto",
      message: "Clean",
      groupedByCode: [],
      fixes: [],
      appliedFixes: 0,
      baseline: {
        action: "none",
        path: DEFAULT_BASELINE_FILE,
        existed: false,
        read: false,
        wrote: false,
        entryCount: 0,
        resolved: [],
        addedUnsealed: [],
      },
    };
    expect(verifyStrictZeroAnalysisResult(valid)).toEqual([]);
    const mutants: ReadonlyArray<readonly [string, unknown]> = [
      ["null", null],
      ["array", []],
      ["missing findings", { ...valid, findings: undefined }],
      ["non-array findings", { ...valid, findings: {} }],
      ["warning finding", { ...valid, findings: [{ severity: "warning" }] }],
      ["error finding", { ...valid, findings: [{ severity: "error" }] }],
      ["ok false", { ...valid, ok: false }],
      ["scannedFiles 0", { ...valid, scannedFiles: 0 }],
      ["scannedFiles negative", { ...valid, scannedFiles: -1 }],
      ["scannedFiles float", { ...valid, scannedFiles: 1.5 }],
      ["scannedFiles string", { ...valid, scannedFiles: "1" }],
      ["preview true", { ...valid, preview: true }],
      ["dryRun true", { ...valid, dryRun: true }],
      ["mode preview", { ...valid, mode: "preview" }],
      ["mode baseline-init", { ...valid, mode: "baseline-init" }],
      ["mode baseline-update", { ...valid, mode: "baseline-update" }],
      [
        "baseline existed",
        { ...valid, baseline: { ...valid.baseline, existed: true } },
      ],
      [
        "baseline wrote",
        { ...valid, baseline: { ...valid.baseline, wrote: true } },
      ],
      [
        "baseline action update",
        { ...valid, baseline: { ...valid.baseline, action: "update" } },
      ],
      ["missing baseline summary", { ...valid, baseline: undefined }],
      ["scope present", { ...valid, scope: { exclude: ["a.ts"] } }],
      ["non-empty regressions", { ...valid, regressions: [{ code: "X" }] }],
      ["malformed regressions", { ...valid, regressions: "bad" }],
      ["wrong tool", { ...valid, tool: "other" }],
      ["wrong command", { ...valid, command: "check" }],
    ];
    for (const [name, payload] of mutants) {
      expect(
        verifyStrictZeroAnalysisResult(payload).length,
        `expected refusal for mutant: ${name}`
      ).toBeGreaterThan(0);
    }
  });
};
