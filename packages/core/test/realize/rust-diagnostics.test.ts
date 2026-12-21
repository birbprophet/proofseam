import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { assert, describe, expect, it } from "@effect/vitest";
import * as R from "@proofseam/core/realize";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  manifest,
  sig as validSig,
  vec,
} from "./rust-crate-exec-test-helpers.ts";

const REPO = fileURLToPath(new URL("../../../..", import.meta.url));
const NS = "#![no_std]\n#![forbid(unsafe_code)]\n";
const PKG = (name: string) => `[package]\nname = "${name}"\nedition = "2024"\n`;

const writeTree = (files: Record<string, string>) => {
  const root = fs.mkdtempSync(join(tmpdir(), "ps-diag-"));
  for (const [rel, text] of Rec.toEntries(files)) {
    const full = join(root, rel);
    fs.mkdirSync(join(full, ".."), { recursive: true });
    fs.writeFileSync(full, text);
  }
  return root;
};

const bundle = {
  "lean/Spec.lean": "import Aeneas\ndef specTarget (a : Nat) : Nat := a\n",
  "lean/Proof.lean":
    "import MyCrate\nimport Spec\ntheorem target_equiv : True := trivial\n",
};

describe("structured crate diagnostics", () => {
  it("formats schema errors, classifies audit issues, and truncates well-formed text", () => {
    const badSig = S.decodeUnknownResult(R.RustFunctionSignature)(
      {
        rustPath: "ok_fn",
        leanName: "Spec.okFn",
        params: [{ name: "a", type: { kind: "scalar", scalar: "u999" } }],
        returnType: { kind: "scalar", scalar: "u64" },
      },
      { onExcessProperty: "error" }
    );
    expect(badSig._tag).toBe("Failure");
    const badSigFailure = Result.isFailure(badSig)
      ? badSig.failure
      : assert.fail("expected signature failure");
    expect(R.formatSchemaIssueSummary(badSigFailure)).toContain(
      "params.0.type"
    );
    expect(R.extractSchemaIssueFieldPath(badSigFailure)).toContain(
      "params.0.type"
    );
    const req = S.decodeUnknownResult(R.CrateRustRealizationRequest)(
      {
        crateManifest: manifest,
        signatures: [validSig],
        vectors: [vec()],
        aeneasModuleName: "MyCrate",
        maxReplayMs: 500,
      },
      { onExcessProperty: "error" }
    );
    expect(req._tag).toBe("Failure");
    const reqFailure = Result.isFailure(req)
      ? req.failure
      : assert.fail("expected request failure");
    const schemaDiag = R.schemaErrorDiagnostic({
      code: "CRATE_INVALID_REQUEST",
      prefix: "Invalid request",
      error: reqFailure,
    });
    expect(schemaDiag.diagnostic.code).toBe("CRATE_INVALID_REQUEST");
    expect(schemaDiag.diagnostic.fieldPath).toBe("maxReplayMs");
    expect(schemaDiag.summary).toContain("at maxReplayMs");
    expect(R.classifyAuditIssue("NO_TARGET_FUNCTION:x").code).toBe(
      "CRATE_NO_TARGET_FUNCTION"
    );
    expect(R.classifyAuditIssue("Symlink rejected: src/lib.rs").path).toBe(
      "src/lib.rs"
    );
    expect(R.classifyAuditIssue("BUDGET_MAX_FILES: 10: src").context).toBe(
      "BUDGET_MAX_FILES"
    );
    const diag = R.makeCrateDiagnostic({
      code: "CRATE_INVALID_REQUEST",
      severity: "error",
      category: "schema",
      message: `${Str.repeat(356)("a")}😀tail`,
      path: `${Str.repeat(236)("p")}😀xxxx`,
    });
    expect(S.is(R.CrateDiagnostic)(diag)).toBe(true);
    expect(Str.endsWith("...")(diag.message)).toBe(true);
    expect(Str.endsWith("...")(diag.path ?? "")).toBe(true);
    expect(
      S.is(R.CrateDiagnostic)(
        R.makeCrateDiagnostic({
          code: "CRATE_INVALID_REQUEST",
          severity: "error",
          category: "schema",
          message: "bad \uD800 surrogate",
        })
      )
    ).toBe(true);
    const sorted = R.sortCrateDiagnostics([
      R.makeCrateDiagnostic({
        code: "CRATE_INVALID_REQUEST",
        severity: "error",
        category: "schema",
        message: "b",
      }),
      R.makeCrateDiagnostic({
        code: "CRATE_INVALID_REQUEST",
        severity: "error",
        category: "schema",
        message: "a",
      }),
    ]);
    expect(A.map(sorted, (d) => d.message)).toStrictEqual(["a", "b"]);
  });

  it.effect("produces structured layout and request diagnostics", () =>
    Effect.gen(function* () {
      const missing = writeTree({ "c/src/lib.rs": `${NS}pub fn f() {}\n` });
      const noToml = yield* R.auditRustCrate({ cwd: missing, crateDir: "c" });
      expect(noToml.verdict).toBe("rejected");
      expect(noToml.diagnostics[0]?.code).toBe("CRATE_MISSING_CARGO_TOML");
      const root = writeTree({
        "Cargo.toml": PKG("my_crate"),
        "src/lib.rs": `${NS}pub fn target(a: u64) -> u64 { a }\n`,
        ...bundle,
      });
      try {
        const badReq = yield* R.runCrateRustRealization({
          workspaceRoot: root,
          request: {
            crateManifest: {
              crateRoot: ".",
              crateName: "my_crate",
              edition: "2024",
              targetFunctions: ["target"],
              leanBundle: {
                specModulePath: "lean/Spec.lean",
                specModuleName: "Spec",
                theoremName: "target_equiv",
                proofModulePath: "lean/Proof.lean",
                proofModuleName: "Proof",
              },
            },
            signatures: [
              {
                rustPath: "target",
                leanName: "specTarget",
                params: [
                  { name: "a", type: { kind: "scalar", scalar: "u64" } },
                ],
                returnType: { kind: "scalar", scalar: "u64" },
              },
            ],
            vectors: [],
            aeneasModuleName: "MyCrate",
            maxReplayMs: 100,
          },
        });
        expect(badReq._tag).toBe("Rejected");
        if (badReq._tag === "Rejected") {
          expect(badReq.stage).toBe("validate");
          expect(badReq.diagnostics[0]?.code).toBe("CRATE_INVALID_REQUEST");
          expect(badReq.diagnostics[0]?.fieldPath).toBe("maxReplayMs");
        }
      } finally {
        fs.rmSync(root, { recursive: true, force: true });
      }
      fs.rmSync(missing, { recursive: true, force: true });
    })
  );

  it("parses strict compiler dead-code diagnostics", () => {
    const stderr = A.join(
      [
        "error: function `orphan_helper` is never used",
        "  --> src/helpers.rs:14:4",
        "warning: module `internal` is never used",
        "  --> src/lib.rs:4:12",
      ],
      "\n"
    );
    const diags = R.classifyRustCompilerDiagnostics(stderr);
    expect(A.map(diags, (d) => [d.code, d.path, d.symbol])).toStrictEqual([
      ["CRATE_CLIPPY_DEAD_CODE", "src/helpers.rs:14", "orphan_helper"],
      ["CRATE_CLIPPY_DEAD_CODE", "src/lib.rs:4", "internal"],
    ]);
    expect(A.every(diags, (d) => d.severity === "error")).toBe(true);
  });

  it.effect("classifies dead code and keeps live helpers clean", () =>
    Effect.gen(function* () {
      const live = yield* R.auditRustCrate({
        cwd: REPO,
        crateDir: "rust/proofseam-core",
        excludeCfgTest: true,
        trimWorkspace: true,
      });
      expect(live.verdict).toBe("pass");
      expect(
        A.filter(live.diagnostics, (d) => d.category === "dead-code")
      ).toStrictEqual([]);
      const root = writeTree({
        "Cargo.toml": PKG("dead_demo"),
        "src/lib.rs": A.join(
          [
            NS,
            "pub fn entry(x: u64) -> u64 { live_helper(x) }",
            "fn live_helper(x: u64) -> u64 { x.saturating_add(1) }",
            "fn dead_self(x: u64) -> u64 { if x == 0 { 0 } else { dead_self(x.saturating_sub(1)) } }",
            "fn test_only_helper(x: u64) -> u64 { x.saturating_add(2) }",
            "#[cfg(test)]",
            "mod tests { #[test] fn uses_helper() { let _ = super::test_only_helper(1); } }",
            "",
          ],
          "\n"
        ),
      });
      try {
        const rep = yield* R.auditRustCrate({
          cwd: root,
          crateDir: ".",
          excludeCfgTest: true,
        });
        expect(rep.verdict).toBe("pass");
        expect(A.map(rep.diagnostics, (d) => d.code)).toContain(
          "CRATE_DEAD_CODE_UNUSED_HELPER"
        );
        expect(A.some(rep.diagnostics, (d) => d.symbol === "live_helper")).toBe(
          false
        );
      } finally {
        fs.rmSync(root, { recursive: true, force: true });
      }
    })
  );

  it("verifies toolchain provenance and summarizes bounded replay reports", () => {
    const stamp = {
      aeneas: "nightly-2026.12.13-b89ab1e",
      charon: "nightly-2026.12.12",
      charonRust: "nightly-2026-11-25",
      lean: "leanprover/lean4:v4.36.0",
      platform: "linux-x64",
    } as const;
    const base = {
      leanCommit: "0123456789ab",
      kernelVersion: "leanchecker:4.36.0+0123456789ab",
      cargoVersion: "1.98.0",
      charonVersion: "0.1.120",
      charonCommit: "fedcba987654",
      aeneasVersion: "nightly-2026.12.13-b89ab1e",
      charonStamp: stamp,
      aeneasStamp: stamp,
      charonBundledRust: "nightly-2026-11-25",
    };
    const ok = R.verifyToolchainProvenance(base);
    expect(ok.coherent).toBe(true);
    expect(ok.digest).toMatch(/^sha256:[0-9a-f]{64}$/u);
    const drift = R.verifyToolchainProvenance({
      ...base,
      aeneasStamp: { ...stamp, lean: "leanprover/lean4:v4.35.0" },
      expected: { leanCommit: "aaaaaaaaaaaa", aeneasVersion: "0.9.9" },
    });
    expect(drift.coherent).toBe(false);
    expect(drift.issues.length).toBeGreaterThanOrEqual(2);
    expect(
      R.buildLeancheckerReplayArgs({ moduleName: "Proof", fresh: false })
    ).toStrictEqual(["Proof"]);
    expect(
      R.buildLeancheckerReplayArgs({ moduleName: "Proof", fresh: true })
    ).toStrictEqual(["--fresh", "Proof"]);
    const report = R.summarizeReplayReport({
      fresh: true,
      boundMs: 2_500,
      modules: [
        {
          moduleName: "Spec",
          fresh: true,
          passed: true,
          durationMs: 1_200,
          timedOut: false,
        },
        {
          moduleName: "Proof",
          fresh: true,
          passed: true,
          durationMs: 1_800,
          timedOut: false,
        },
      ],
    });
    expect(report.bounded).toBe(true);
    expect(report.totalDurationMs).toBe(3_000);
    expect(S.is(R.LeancheckerReplayReport)(report)).toBe(true);
    expect(
      R.summarizeReplayReport({
        fresh: true,
        boundMs: 2_500,
        modules: [
          ...report.modules,
          {
            moduleName: "SlowProof",
            fresh: true,
            passed: true,
            durationMs: 2_600,
            timedOut: false,
          },
        ],
      }).bounded
    ).toBe(false);
  });
});
