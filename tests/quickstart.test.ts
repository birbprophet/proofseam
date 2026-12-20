import { spawnSync } from "node:child_process";
import { existsSync } from "node:fs";
import { homedir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { describe, expect, it } from "@effect/vitest";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const ROOT = fileURLToPath(new URL("../", import.meta.url));
const QUICKSTART = join(ROOT, "examples", "quickstart");
const CLI = join(ROOT, "packages", "cli", "src", "cli.ts");
const DEFAULT_TOOLCHAIN = "leanprover/lean4:v4.36.0";

const toolchainDir = (tc: string) =>
  Str.replaceAll("/", "--")(Str.replaceAll(":", "---")(tc));

const hasLeanToolchain = () => {
  const elanHome = process.env.ELAN_HOME ?? join(homedir(), ".elan");
  const tc = process.env.ELAN_TOOLCHAIN ?? DEFAULT_TOOLCHAIN;
  const bin = join(elanHome, "toolchains", toolchainDir(tc), "bin");
  return (
    existsSync(join(bin, "lean")) &&
    existsSync(join(bin, "leanc")) &&
    existsSync(join(bin, "lake"))
  );
};

const run = (args: ReadonlyArray<string>) =>
  spawnSync("bun", [CLI, ...args], {
    cwd: QUICKSTART,
    encoding: "utf8",
    timeout: 120_000,
  });

const leanProc = hasLeanToolchain()
  ? run(["witness", "lean/base.lean", "lean/head.lean", "--gate", "--json"])
  : null;

const WitnessReport = S.Struct({
  verdict: S.String,
  blocking: S.Boolean,
  findings: S.Array(
    S.Struct({
      name: S.String,
      kind: S.String,
      direction: S.String,
    })
  ),
});

const GateReport = S.Struct({
  ok: S.Boolean,
  verdict: S.Unknown,
  error: S.Unknown,
});

const StatefulVerdict = S.Struct({
  verdict: S.String,
});

const BoundaryVerdict = S.Struct({
  accepted: S.Boolean,
  reachable: S.Array(S.String),
  violations: S.Array(S.Unknown),
  diagnostics: S.Array(S.Struct({ code: S.String, file: S.String })),
});

const AnalyzeReport = S.Struct({
  ok: S.Boolean,
  findings: S.Array(S.Struct({ code: S.String, file: S.String })),
});

describe("examples/quickstart", () => {
  it.skipIf(leanProc === null)(
    "blocks a weakened Lean theorem with SILENT_WEAKENING",
    () => {
      if (leanProc === null) throw new Error("Lean toolchain is unavailable");
      expect(leanProc.status, leanProc.stderr).toBe(2);
      const report = S.decodeSync(S.fromJsonString(WitnessReport))(
        leanProc.stdout
      );
      expect(report.verdict).toBe("SILENT_WEAKENING");
      expect(report.blocking).toBe(true);
      expect(report.findings).toHaveLength(1);
      expect(report.findings[0]).toMatchObject({
        name: "rule",
        kind: "SILENT_WEAKENING",
        direction: "weaker",
      });
    }
  );

  it("reports IMPL_VIOLATION (exit 2) for a drifted implementation", () => {
    const proc = run(["gate", "stateful-drift", "stateful.json", "--json"]);
    expect(proc.status, proc.stderr).toBe(2);
    const report = S.decodeSync(S.fromJsonString(GateReport))(proc.stdout);
    expect(report.ok).toBe(false);
    expect(report.error).toBeNull();
    expect(S.decodeUnknownSync(StatefulVerdict)(report.verdict).verdict).toBe(
      "IMPL_VIOLATION"
    );
  });

  it("reports BOUNDARY_CHANGE (exit 3) for a widened schema", () => {
    const proc = run([
      "gate",
      "stateful-drift",
      "stateful-boundary.json",
      "--json",
    ]);
    expect(proc.status, proc.stderr).toBe(3);
    const report = S.decodeSync(S.fromJsonString(GateReport))(proc.stdout);
    expect(report.ok).toBe(false);
    expect(report.error).toBeNull();
    expect(S.decodeUnknownSync(StatefulVerdict)(report.verdict).verdict).toBe(
      "BOUNDARY_CHANGE"
    );
  });

  it("flags TypeScript nondeterminism and accepts the clean boundary", () => {
    const analyze = run(["analyze", "--cwd", ".", "--json"]);
    expect(analyze.status, analyze.stderr).toBe(2);
    const analyzeReport = S.decodeSync(S.fromJsonString(AnalyzeReport))(
      analyze.stdout
    );
    expect(analyzeReport.ok).toBe(false);
    expect(analyzeReport.findings).toHaveLength(1);
    expect(analyzeReport.findings[0]).toMatchObject({
      code: "PROOFSEAM_NONDETERMINISM",
      file: "src/risky.ts",
    });

    const clean = run(["gate", "boundary", "boundary.json", "--json"]);
    expect(clean.status, clean.stderr).toBe(0);
    const cleanReport = S.decodeSync(S.fromJsonString(GateReport))(
      clean.stdout
    );
    expect(cleanReport.ok).toBe(true);
    expect(cleanReport.error).toBeNull();
    const cleanVerdict = S.decodeUnknownSync(BoundaryVerdict)(
      cleanReport.verdict
    );
    expect(cleanVerdict.accepted).toBe(true);
    expect(cleanVerdict.reachable).toEqual(["src/seam.ts", "src/pricing.ts"]);
    expect(cleanVerdict.violations).toEqual([]);
    expect(cleanVerdict.diagnostics).toEqual([]);
  });

  it("refuses the risky TypeScript boundary", () => {
    const risky = run(["gate", "boundary", "boundary-risky.json", "--json"]);
    expect(risky.status, risky.stderr).toBe(2);
    const riskyReport = S.decodeSync(S.fromJsonString(GateReport))(
      risky.stdout
    );
    expect(riskyReport.ok).toBe(false);
    expect(riskyReport.error).toBeNull();
    const riskyVerdict = S.decodeUnknownSync(BoundaryVerdict)(
      riskyReport.verdict
    );
    expect(riskyVerdict.accepted).toBe(false);
    expect(riskyVerdict.diagnostics).toEqual([
      expect.objectContaining({
        code: "PROOFSEAM_NONDETERMINISM",
        file: "src/risky.ts",
      }),
    ]);
  });
});
