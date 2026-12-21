import { fileURLToPath } from "node:url";

import { assert, describe, expect, it } from "@effect/vitest";
import * as R from "@proofseam/core/realize";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as Res from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import {
  manifest,
  NS,
  PKG,
  sig as validSig,
  vec,
  withTempTreeEffect as tmp,
} from "./rust-crate-exec-test-helpers.ts";

const REPO = fileURLToPath(new URL("../../../..", import.meta.url));
const eq = <X>(a: X, b: X) => expect(a).toStrictEqual(b);
const is = (a: unknown, b: unknown) => expect(a).toBe(b);
const bundle = {
  "lean/Spec.lean": "import Aeneas\ndef specTarget (a : Nat) : Nat := a\n",
  "lean/Proof.lean":
    "import MyCrate\nimport Spec\ntheorem target_equiv : True := trivial\n",
};
const mk = (msg: string, path?: string) =>
  R.makeCrateDiagnostic({
    code: "CRATE_INVALID_REQUEST",
    severity: "error",
    category: "schema",
    message: msg,
    ...(path ? { path } : {}),
  });

describe("structured crate diagnostics", () => {
  it("formats schema errors, classifies audit issues, and truncates well-formed text", () => {
    const bSig = S.decodeUnknownResult(R.RustFunctionSignature)(
      {
        rustPath: "ok_fn",
        leanName: "Spec.okFn",
        params: [{ name: "a", type: { kind: "scalar", scalar: "u999" } }],
        returnType: { kind: "scalar", scalar: "u64" },
      },
      { onExcessProperty: "error" }
    );
    const sigF = Res.isFailure(bSig)
      ? bSig.failure
      : assert.fail("expected signature failure");
    expect(R.formatSchemaIssueSummary(sigF)).toContain("params.0.type");
    expect(R.extractSchemaIssueFieldPath(sigF)).toContain("params.0.type");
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
    const reqF = Res.isFailure(req)
      ? req.failure
      : assert.fail("expected request failure");
    const sd = R.schemaErrorDiagnostic({
      code: "CRATE_INVALID_REQUEST",
      prefix: "Invalid request",
      error: reqF,
    });
    eq(
      [sd.diagnostic.code, sd.diagnostic.fieldPath],
      ["CRATE_INVALID_REQUEST", "maxReplayMs"]
    );
    expect(sd.summary).toContain("at maxReplayMs");
    is(
      R.classifyAuditIssue("NO_TARGET_FUNCTION:x").code,
      "CRATE_NO_TARGET_FUNCTION"
    );
    is(R.classifyAuditIssue("Symlink rejected: src/lib.rs").path, "src/lib.rs");
    is(
      R.classifyAuditIssue("BUDGET_MAX_FILES: 10: src").context,
      "BUDGET_MAX_FILES"
    );
    const d = mk(
      `${Str.repeat(356)("a")}😀tail`,
      `${Str.repeat(236)("p")}😀xxxx`
    );
    eq(
      [
        S.is(R.CrateDiagnostic)(d),
        Str.endsWith("...")(d.message),
        Str.endsWith("...")(d.path ?? ""),
      ],
      [true, true, true]
    );
    is(S.is(R.CrateDiagnostic)(mk("bad \uD800 surrogate")), true);
    eq(
      A.map(R.sortCrateDiagnostics([mk("b"), mk("a")]), (x) => x.message),
      ["a", "b"]
    );
  });

  it.effect("produces structured layout and request diagnostics", () =>
    E.gen(function* () {
      const noT = yield* tmp({
        prefix: "ps-diag-",
        files: { "c/src/lib.rs": `${NS}pub fn f() {}\n` },
        fn: (root) => R.auditRustCrate({ cwd: root, crateDir: "c" }),
      });
      eq(
        [noT.verdict, noT.diagnostics[0]?.code],
        ["rejected", "CRATE_MISSING_CARGO_TOML"]
      );
      const badReq = yield* tmp({
        prefix: "ps-diag-",
        files: {
          "Cargo.toml": PKG({ name: "my_crate" }),
          "src/lib.rs": `${NS}pub fn target(a: u64) -> u64 { a }\n`,
          ...bundle,
        },
        fn: (root) =>
          R.runCrateRustRealization({
            workspaceRoot: root,
            request: {
              crateManifest: {
                ...manifest,
                targetFunctions: ["target"],
                leanBundle: {
                  ...manifest.leanBundle,
                  theoremName: "target_equiv",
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
          }),
      });
      eq(
        badReq._tag === "Rejected"
          ? [
              badReq.stage,
              badReq.diagnostics[0]?.code,
              badReq.diagnostics[0]?.fieldPath,
            ]
          : [],
        ["validate", "CRATE_INVALID_REQUEST", "maxReplayMs"]
      );
    })
  );

  it("parses strict compiler dead-code diagnostics", () => {
    const ds = R.classifyRustCompilerDiagnostics(
      "error: function `orphan_helper` is never used\n  --> src/helpers.rs:14:4\nwarning: module `internal` is never used\n  --> src/lib.rs:4:12"
    );
    expect(A.map(ds, (d) => [d.code, d.path, d.symbol])).toStrictEqual([
      ["CRATE_CLIPPY_DEAD_CODE", "src/helpers.rs:14", "orphan_helper"],
      ["CRATE_CLIPPY_DEAD_CODE", "src/lib.rs:4", "internal"],
    ]);
    expect(A.every(ds, (d) => d.severity === "error")).toBe(true);
  });

  it.effect("classifies dead code and keeps live helpers clean", () =>
    E.gen(function* () {
      const live = yield* R.auditRustCrate({
        cwd: REPO,
        crateDir: "rust/proofseam-core",
        excludeCfgTest: true,
        trimWorkspace: true,
      });
      eq(
        [
          live.verdict,
          A.filter(live.diagnostics, (d) => d.category === "dead-code"),
        ],
        ["pass", []]
      );
      const rep = yield* tmp({
        prefix: "ps-diag-",
        files: {
          "Cargo.toml": PKG({ name: "dead_demo" }),
          "src/lib.rs": `${NS}pub fn entry(x: u64) -> u64 { live_helper(x) }\nfn live_helper(x: u64) -> u64 { x.saturating_add(1) }\nfn dead_self(x: u64) -> u64 { if x == 0 { 0 } else { dead_self(x.saturating_sub(1)) } }\nfn test_only_helper(x: u64) -> u64 { x.saturating_add(2) }\n#[cfg(test)]\nmod tests { #[test] fn uses_helper() { let _ = super::test_only_helper(1); } }\n`,
        },
        fn: (root) =>
          R.auditRustCrate({ cwd: root, crateDir: ".", excludeCfgTest: true }),
      });
      is(rep.verdict, "pass");
      expect(A.map(rep.diagnostics, (d) => d.code)).toContain(
        "CRATE_DEAD_CODE_UNUSED_HELPER"
      );
      is(
        A.some(rep.diagnostics, (d) => d.symbol === "live_helper"),
        false
      );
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
    is(ok.coherent, true);
    expect(ok.digest).toMatch(/^sha256:[0-9a-f]{64}$/u);
    const drift = R.verifyToolchainProvenance({
      ...base,
      aeneasStamp: { ...stamp, lean: "leanprover/lean4:v4.35.0" },
      expected: { leanCommit: "aaaaaaaaaaaa", aeneasVersion: "0.9.9" },
    });
    is(drift.coherent, false);
    expect(drift.issues.length).toBeGreaterThanOrEqual(2);
    eq(R.buildLeancheckerReplayArgs({ moduleName: "Proof", fresh: false }), [
      "Proof",
    ]);
    eq(R.buildLeancheckerReplayArgs({ moduleName: "Proof", fresh: true }), [
      "--fresh",
      "Proof",
    ]);
    const mod = (moduleName: string, durationMs: number) => ({
      moduleName,
      fresh: true,
      passed: true,
      durationMs,
      timedOut: false,
    });
    const rep = R.summarizeReplayReport({
      fresh: true,
      boundMs: 2_500,
      modules: [mod("Spec", 1_200), mod("Proof", 1_800)],
    });
    eq(
      [rep.bounded, rep.totalDurationMs, S.is(R.LeancheckerReplayReport)(rep)],
      [true, 3_000, true]
    );
    is(
      R.summarizeReplayReport({
        fresh: true,
        boundMs: 2_500,
        modules: [...rep.modules, mod("SlowProof", 2_600)],
      }).bounded,
      false
    );
  });
});
