import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { NodeServices } from "@effect/platform-node";
import { describe, expect, it } from "@effect/vitest";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Schema from "effect/Schema";

import { main, runCli } from "./index.ts";
import {
  DEFAULT_BASELINE_FILE,
  verifyStrictZeroAnalysisResult,
} from "./strict-zero.ts";

const parseOkJson = Schema.decodeUnknownSync(
  Schema.fromJsonString(Schema.Struct({ ok: Schema.Boolean }))
);

const makeTempDir = (prefix: string) =>
  fs.mkdtempSync(path.join(os.tmpdir(), prefix));

const writeText = (root: string, rel: string, content: string) => {
  const full = path.join(root, rel);
  fs.mkdirSync(path.dirname(full), { recursive: true });
  fs.writeFileSync(full, content, "utf8");
  return full;
};

const runCliRaw = (args: ReadonlyArray<string>) =>
  E.runPromiseExit(runCli(args).pipe(E.provide(NodeServices.layer)));

const captureMain = async (args: ReadonlyArray<string>) => {
  const out: Array<string> = [];
  const err: Array<string> = [];
  const origOut = process.stdout.write.bind(process.stdout);
  const origErr = process.stderr.write.bind(process.stderr);
  process.stdout.write = (chunk: string | Uint8Array) => {
    out.push(String(chunk));
    return true;
  };
  process.stderr.write = (chunk: string | Uint8Array) => {
    err.push(String(chunk));
    return true;
  };
  try {
    const code = await main(args);
    return { code, stdout: A.join(out, ""), stderr: A.join(err, "") };
  } finally {
    process.stdout.write = origOut;
    process.stderr.write = origErr;
  }
};

const cleanConfig = JSON.stringify({
  version: 1,
  mode: "gate",
  witness: {},
});

describe("strict-zero CLI mode", () => {
  it("refuses --strict-zero on every unsupported command and accepts only analyze, check, and witness analyze", async () => {
    const unsupported: ReadonlyArray<ReadonlyArray<string>> = [
      ["help"],
      ["mcp"],
      ["env"],
      ["profile"],
      ["watch"],
      ["verify", "Foo"],
      ["gate", "boundary"],
      ["lock"],
      ["cache", "key"],
      ["coverage"],
      ["formal"],
      ["realize", "audit"],
      ["trace-audit", "--manifest", "m.json"],
      ["trace-diff", "--ref-trace", "a.json", "--port-trace", "b.json"],
      ["witness", "explain", "PROOFSEAM_NONDETERMINISM"],
      ["witness", "--base", "a.lean", "--head", "b.lean"],
    ];
    for (const cmd of unsupported) {
      const res = await captureMain([...cmd, "--strict-zero"]);
      expect(res.code, `expected refusal for ${A.join(cmd, " ")}`).toBe(1);
      expect(res.stderr).toContain("--strict-zero");
    }
    const dir = makeTempDir("ps-sz-accept-");
    try {
      writeText(dir, "proofseam.json", cleanConfig);
      writeText(
        dir,
        "src/pure.ts",
        "export const add = (a: number, b: number) => a + b;\n"
      );
      for (const cmd of [
        ["analyze", "--cwd", dir],
        ["check", "--cwd", dir],
        ["witness", "analyze", "--cwd", dir],
      ]) {
        const text = await captureMain([...cmd, "--strict-zero"]);
        const json = await captureMain([...cmd, "--strict-zero", "--json"]);
        expect(text.code, `expected pass for ${A.join(cmd, " ")}`).toBe(0);
        expect(json.code, `expected pass for ${A.join(cmd, " ")} --json`).toBe(
          0
        );
        expect(parseOkJson(json.stdout).ok).toBe(true);
      }
      const eq = await captureMain([
        "analyze",
        "--cwd",
        dir,
        "--strict-zero=true",
      ]);
      expect(eq.code).toBe(1);
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });

  it("rejects the full matrix of CLI exception flags across analyze, check, and witness analyze under --strict-zero", async () => {
    const dir = makeTempDir("ps-sz-matrix-");
    try {
      writeText(dir, "proofseam.json", cleanConfig);
      writeText(dir, "src/pure.ts", "export const x = 1;\n");
      const matrix: ReadonlyArray<{
        readonly label: string;
        readonly base: ReadonlyArray<string>;
        readonly badFlags: ReadonlyArray<ReadonlyArray<string>>;
      }> = [
        {
          label: "analyze",
          base: ["analyze", "--cwd", dir, "--strict-zero"],
          badFlags: [
            ["--preview"],
            ["--fix"],
            ["--dry-run"],
            ["--baseline", "init"],
            ["--baseline", "update"],
            ["--baseline", "custom"],
            ["--include", "src/**"],
            ["--exclude", "src/**"],
            ["--known-violations", "kv.json"],
          ],
        },
        {
          label: "check",
          base: ["check", "--cwd", dir, "--strict-zero"],
          badFlags: [
            ["--tui"],
            ["--preview"],
            ["--baseline", "init"],
            ["--exclude", "src/**"],
            ["--known-violations", "kv.json"],
          ],
        },
        {
          label: "witness analyze",
          base: ["witness", "analyze", "--cwd", dir, "--strict-zero"],
          badFlags: [
            ["--preview"],
            ["--baseline", "init"],
            ["--baseline", "update"],
            ["--baseline-init"],
            ["--baseline-update"],
            ["--include", "src/**"],
            ["--exclude", "src/**"],
            ["--known-violations", "kv.json"],
          ],
        },
      ];
      for (const row of matrix) {
        for (const flags of row.badFlags) {
          const res = await captureMain([...row.base, ...flags]);
          expect(
            res.code,
            `${row.label} ${A.join(flags, " ")} must exit 1`
          ).toBe(1);
        }
      }
    } finally {
      fs.rmSync(dir, { recursive: true, force: true });
    }
  });

  it("refuses default and configured baseline files even when empty, malformed, symlinked, or outside cwd", async () => {
    const outer = makeTempDir("ps-sz-outer-");
    const outsideBase = writeText(outer, "ext-baseline.json", "{}");
    const cases: ReadonlyArray<{
      readonly name: string;
      readonly setup: (dir: string) => void;
    }> = [
      {
        name: "empty default baseline",
        setup: (dir) => {
          writeText(dir, DEFAULT_BASELINE_FILE, "");
        },
      },
      {
        name: "malformed default baseline",
        setup: (dir) => {
          writeText(dir, DEFAULT_BASELINE_FILE, "{not json");
        },
      },
      {
        name: "dangling symlink default baseline",
        setup: (dir) => {
          fs.symlinkSync(
            path.join(outer, "missing-target.json"),
            path.join(dir, DEFAULT_BASELINE_FILE)
          );
        },
      },
      {
        name: "symlink to outside file default baseline",
        setup: (dir) => {
          fs.symlinkSync(outsideBase, path.join(dir, DEFAULT_BASELINE_FILE));
        },
      },
      {
        name: "directory default baseline",
        setup: (dir) => {
          fs.mkdirSync(path.join(dir, DEFAULT_BASELINE_FILE));
        },
      },
      {
        name: "configured baseline inside cwd",
        setup: (dir) => {
          writeText(
            dir,
            "proofseam.json",
            JSON.stringify({
              version: 1,
              mode: "gate",
              witness: { baseline: "custom-base.json" },
            })
          );
          writeText(dir, "custom-base.json", "");
        },
      },
      {
        name: "configured baseline outside cwd",
        setup: (dir) => {
          const rel = path.relative(dir, outsideBase);
          writeText(
            dir,
            "proofseam.json",
            JSON.stringify({
              version: 1,
              mode: "gate",
              witness: { baseline: rel },
            })
          );
        },
      },
    ];
    try {
      for (const tc of cases) {
        const dir = makeTempDir("ps-sz-base-");
        try {
          writeText(dir, "proofseam.json", cleanConfig);
          writeText(dir, "src/pure.ts", "export const ok = 42;\n");
          tc.setup(dir);
          for (const cmd of [
            ["analyze", "--cwd", dir, "--strict-zero"],
            ["check", "--cwd", dir, "--strict-zero"],
            ["witness", "analyze", "--cwd", dir, "--strict-zero"],
          ]) {
            const text = await captureMain(cmd);
            const json = await captureMain([...cmd, "--json"]);
            expect(text.code, `${tc.name} / ${A.join(cmd, " ")} text`).toBe(2);
            expect(json.code, `${tc.name} / ${A.join(cmd, " ")} json`).toBe(2);
            const parsed = parseOkJson(json.stdout);
            expect(parsed.ok, `${tc.name} / ${A.join(cmd, " ")} json ok`).toBe(
              false
            );
          }
        } finally {
          fs.rmSync(dir, { recursive: true, force: true });
        }
      }
    } finally {
      fs.rmSync(outer, { recursive: true, force: true });
    }
  });

  it("refuses every configured exception field in proofseam.json across analyze, check, and witness analyze", async () => {
    const configs: ReadonlyArray<readonly [string, Record<string, unknown>]> = [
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
            version: 1,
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
      baseline: { action: "none", existed: false, wrote: false },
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
});
