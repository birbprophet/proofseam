import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

import { afterEach, assert, describe, expect, it } from "@effect/vitest";
import { CaseId } from "@proofseam/contract";
import * as R from "@proofseam/realize";
import * as A from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

const REPO = fileURLToPath(new URL("../../..", import.meta.url));
const NS = "#![no_std]\n#![forbid(unsafe_code)]\n";
const PKG = (name: string, extra = "") =>
  `[package]\nname = "${name}"\nedition = "2024"\n${extra}`;

const dirs: Array<string> = [];
afterEach(() => {
  for (const d of dirs.splice(0))
    fs.rmSync(d, { recursive: true, force: true });
});

const mkTree = (files: Record<string, string>) => {
  const root = fs.realpathSync(fs.mkdtempSync(join(tmpdir(), "ps-dx-")));
  dirs.push(root);
  for (const [rel, text] of Rec.toEntries(files)) {
    fs.mkdirSync(dirname(join(root, rel)), { recursive: true });
    fs.writeFileSync(join(root, rel), text);
  }
  return root;
};

const unwrapFailure = <A0, E>(res: Result.Result<A0, E>): E => {
  if (Result.isSuccess(res)) return assert.fail("expected Result failure");
  return res.failure;
};

const unwrapRejected = (
  outcome: R.CrateRustRealizationOutcome
): Extract<R.CrateRustRealizationOutcome, { _tag: "Rejected" }> => {
  if (outcome._tag !== "Rejected")
    return assert.fail("expected Rejected outcome");
  return outcome;
};

const baseBundle = {
  specModulePath: "lean/Spec.lean",
  specModuleName: "Spec",
  theoremName: "target_equiv",
  proofModulePath: "lean/Proof.lean",
  proofModuleName: "Proof",
};

const baseLeanFiles = {
  "lean/Spec.lean": "import Aeneas\ndef specTarget (a : Nat) : Nat := a\n",
  "lean/Proof.lean":
    "import MyCrate\nimport Spec\ntheorem target_equiv : True := trivial\n",
};

const baseSig = {
  rustPath: "target",
  leanName: "specTarget",
  params: [{ name: "a", type: { kind: "scalar", scalar: "u64" } }],
  returnType: { kind: "scalar", scalar: "u64" },
} as const;

const baseManifest = {
  crateRoot: ".",
  crateName: "my_crate",
  edition: "2024" as const,
  targetFunctions: ["target"],
  leanBundle: baseBundle,
};

const baseReq = (over: Record<string, unknown> = {}) => ({
  crateManifest: baseManifest,
  signatures: [baseSig],
  vectors: [],
  aeneasModuleName: "MyCrate",
  ...over,
});

describe("structured schema and request error paths", () => {
  it("formats dotted single-line field paths in rust-ir validators", () => {
    const badSigErr = unwrapFailure(
      R.validateRustFunctionSignature({
        rustPath: "ok_fn",
        leanName: "Spec.okFn",
        params: [{ name: "a", type: { kind: "scalar", scalar: "u999" } }],
        returnType: { kind: "scalar", scalar: "u64" },
      })
    );
    expect(badSigErr).toContain("Invalid signature:");
    expect(badSigErr).toContain("params.0.type");
    expect(/[\r\n\t]/u.test(badSigErr)).toBe(false);

    const badTypeErr = unwrapFailure(
      R.validateRustValue({
        type: { kind: "tuple", elements: [{ kind: "scalar", scalar: "u8" }] },
        value: ["1"],
      })
    );
    expect(badTypeErr).toContain("Invalid RustType:");
    expect(badTypeErr).toContain("elements");
    expect(/[\r\n\t]/u.test(badTypeErr)).toBe(false);

    const badVecErr = unwrapFailure(
      R.validateTypedConformanceVector({
        signature: baseSig,
        vector: { inputJson: '{"a":"1"}', expectedJson: '"1"' },
      })
    );
    expect(badVecErr).toContain("Invalid vector:");
    expect(badVecErr).toContain("caseId");
    expect(/[\r\n\t]/u.test(badVecErr)).toBe(false);

    const decErr = unwrapFailure(
      S.decodeUnknownResult(R.CrateRustRealizationRequest)(
        baseReq({ maxReplayMs: 500 }),
        { onExcessProperty: "error" }
      )
    );
    expect(R.extractSchemaIssueFieldPath(decErr)).toBe("maxReplayMs");
    const diag = R.schemaErrorDiagnostic({
      code: "CRATE_INVALID_REQUEST",
      prefix: "Invalid request",
      error: decErr,
    });
    expect(diag.diagnostic.code).toBe("CRATE_INVALID_REQUEST");
    expect(diag.diagnostic.fieldPath).toBe("maxReplayMs");
    expect(diag.summary).toContain("at maxReplayMs");
  });

  it.effect(
    "emits typed structured diagnostics for invalid crate realization requests",
    () =>
      Effect.gen(function* () {
        const root = mkTree({
          "Cargo.toml": PKG("my_crate"),
          "src/lib.rs": `${NS}pub fn target(a: u64) -> u64 { a }\n`,
          ...baseLeanFiles,
        });

        const excess = unwrapRejected(
          yield* R.runCrateRustRealization({
            workspaceRoot: root,
            request: {
              ...baseReq(),
              ["evil\nflag"]: true,
            },
          })
        );
        expect(excess.stage).toBe("validate");
        expect(/[\r\n\t]/u.test(excess.reason)).toBe(false);
        expect(excess.diagnostics[0]?.code).toBe("CRATE_INVALID_REQUEST");
        expect(excess.diagnostics[0]?.category).toBe("schema");

        const badBound = unwrapRejected(
          yield* R.runCrateRustRealization({
            workspaceRoot: root,
            request: baseReq({ maxReplayMs: 100 }),
          })
        );
        expect(badBound.diagnostics[0]?.code).toBe("CRATE_INVALID_REQUEST");
        expect(badBound.diagnostics[0]?.fieldPath).toBe("maxReplayMs");

        const dupSig = unwrapRejected(
          yield* R.runCrateRustRealization({
            workspaceRoot: root,
            request: baseReq({ signatures: [baseSig, baseSig] }),
          })
        );
        expect(dupSig.diagnostics[0]?.code).toBe("CRATE_DUPLICATE_ENTRY");
        expect(dupSig.diagnostics[0]?.symbol).toBe("target");

        const badSig = unwrapRejected(
          yield* R.runCrateRustRealization({
            workspaceRoot: root,
            request: baseReq({
              signatures: [
                {
                  ...baseSig,
                  params: [
                    { name: "a", type: { kind: "scalar", scalar: "u64" } },
                    { name: "a", type: { kind: "scalar", scalar: "u64" } },
                  ],
                },
              ],
            }),
          })
        );
        expect(badSig.diagnostics[0]?.code).toBe("CRATE_INVALID_SIGNATURE");
        expect(badSig.diagnostics[0]?.symbol).toBe("target");

        const mismatch = unwrapRejected(
          yield* R.runCrateRustRealization({
            workspaceRoot: root,
            request: baseReq({
              signatures: [
                { ...baseSig, rustPath: "extra_fn", leanName: "specExtra" },
              ],
            }),
          })
        );
        expect(mismatch.diagnostics[0]?.code).toBe(
          "CRATE_SIGNATURE_TARGET_MISMATCH"
        );
        expect(mismatch.diagnostics[0]?.context).toContain("missing=[target]");
        expect(mismatch.diagnostics[0]?.context).toContain("extra=[extra_fn]");

        const badCaseId = yield* S.decodeEffect(CaseId)("v-bad");
        const badVec = unwrapRejected(
          yield* R.runCrateRustRealization({
            workspaceRoot: root,
            request: baseReq({
              vectors: [
                {
                  caseId: badCaseId,
                  fnName: "target",
                  args: ["1", "2"],
                  expected: "1",
                },
              ],
            }),
          })
        );
        expect(badVec.diagnostics[0]?.code).toBe("CRATE_INVALID_VECTOR");
        expect(badVec.diagnostics[0]?.symbol).toBe("target");
        expect(badVec.diagnostics[0]?.context).toBe("v-bad");

        const missingTarget = unwrapRejected(
          yield* R.runCrateRustRealization({
            workspaceRoot: root,
            request: baseReq({
              crateManifest: { ...baseManifest, targetFunctions: ["ghost_fn"] },
              signatures: [{ ...baseSig, rustPath: "ghost_fn" }],
            }),
          })
        );
        expect(missingTarget.stage).toBe("coverage");
        expect(
          A.some(
            missingTarget.diagnostics,
            (d) =>
              d.code === "CRATE_MISSING_TARGET_FUNCTION" &&
              d.symbol === "ghost_fn"
          )
        ).toBe(true);
      })
  );
});

describe("malformed crate layout structured diagnostics", () => {
  it.effect(
    "produces typed diagnostics for every malformed crate layout in auditRustCrate",
    () =>
      Effect.gen(function* () {
        const noToml = mkTree({
          "c/src/lib.rs": `${NS}pub fn f() -> u64 { 1 }\n`,
        });
        const rNoToml = yield* R.auditRustCrate({ cwd: noToml, crateDir: "c" });
        expect(rNoToml.verdict).toBe("rejected");
        expect(rNoToml.diagnostics[0]?.code).toBe("CRATE_MISSING_CARGO_TOML");
        expect(rNoToml.diagnostics[0]?.path).toBe("Cargo.toml");

        const noSrc = mkTree({ "c/Cargo.toml": PKG("no_src") });
        const rNoSrc = yield* R.auditRustCrate({ cwd: noSrc, crateDir: "c" });
        expect(rNoSrc.verdict).toBe("rejected");
        expect(rNoSrc.diagnostics[0]?.code).toBe("CRATE_MISSING_SRC_DIR");
        expect(rNoSrc.diagnostics[0]?.path).toBe("src");

        const noLib = mkTree({
          "c/Cargo.toml": PKG("no_lib"),
          "c/src/other.rs": "pub fn f() -> u64 { 1 }\n",
        });
        const rNoLib = yield* R.auditRustCrate({ cwd: noLib, crateDir: "c" });
        expect(rNoLib.verdict).toBe("rejected");
        expect(rNoLib.diagnostics[0]?.code).toBe("CRATE_MISSING_LIB_RS");
        expect(rNoLib.diagnostics[0]?.path).toBe("src/lib.rs");

        const hasBuild = mkTree({
          "c/Cargo.toml": PKG("with_build"),
          "c/build.rs": "fn main() {}\n",
          "c/src/lib.rs": `${NS}pub fn f() -> u64 { 1 }\n`,
        });
        const rBuild = yield* R.auditRustCrate({
          cwd: hasBuild,
          crateDir: "c",
        });
        expect(rBuild.verdict).toBe("rejected");
        expect(rBuild.diagnostics[0]?.code).toBe("CRATE_DISALLOWED_ENTRY");
        expect(rBuild.diagnostics[0]?.path).toBe("build.rs");

        const hasMain = mkTree({
          "c/Cargo.toml": PKG("with_main"),
          "c/src/lib.rs": `${NS}pub fn f() -> u64 { 1 }\n`,
          "c/src/main.rs": "fn main() {}\n",
        });
        const rMain = yield* R.auditRustCrate({ cwd: hasMain, crateDir: "c" });
        expect(rMain.verdict).toBe("rejected");
        expect(rMain.diagnostics[0]?.code).toBe("CRATE_DISALLOWED_ENTRY");
        expect(rMain.diagnostics[0]?.path).toBe("src/main.rs");

        const badAttr = mkTree({
          "c/Cargo.toml": PKG("bad_attr"),
          "c/src/lib.rs": `${NS}#[allow(warnings)]\npub fn f() -> u64 { 1 }\n`,
        });
        const rAttr = yield* R.auditRustCrate({ cwd: badAttr, crateDir: "c" });
        expect(rAttr.verdict).toBe("rejected");
        expect(rAttr.diagnostics[0]?.code).toBe("CRATE_FORBIDDEN_ATTRIBUTE");
        expect(rAttr.diagnostics[0]?.path).toBe("src/lib.rs");

        const badUse = mkTree({
          "c/Cargo.toml": PKG("bad_use"),
          "c/src/lib.rs": `${NS}use evil_crate::x;\npub fn f() -> u64 { 1 }\n`,
        });
        const rUse = yield* R.auditRustCrate({ cwd: badUse, crateDir: "c" });
        expect(rUse.verdict).toBe("rejected");
        expect(rUse.diagnostics[0]?.code).toBe("CRATE_DISALLOWED_USE");
        expect(rUse.diagnostics[0]?.symbol).toBe("evil_crate::x");

        const empty = mkTree({
          "c/Cargo.toml": PKG("empty_crate"),
          "c/src/lib.rs": `${NS}pub const X: u64 = 1;\n`,
        });
        const rEmpty = yield* R.auditRustCrate({ cwd: empty, crateDir: "c" });
        expect(rEmpty.verdict).toBe("rejected");
        expect(rEmpty.diagnostics[0]?.code).toBe("CRATE_NO_TARGET_FUNCTION");

        for (const r of [
          rNoToml,
          rNoSrc,
          rNoLib,
          rBuild,
          rMain,
          rAttr,
          rUse,
          rEmpty,
        ]) {
          expect(r.diagnostics.length).toBeGreaterThan(0);
          for (const d of r.diagnostics) {
            expect(S.is(R.CrateDiagnostic)(d)).toBe(true);
            expect(Str.includes("proofseam-audit-")(d.message)).toBe(false);
            expect(Str.includes("proofseam-audit-")(d.path ?? "")).toBe(false);
          }
        }
      })
  );

  it("collectAndValidateRustCrateDetailed returns typed diagnostics for manifest, dep, feature, and Lean bundle errors", () => {
    const root = mkTree({
      "Cargo.toml": PKG("my_crate", "[features]\nfast = []\n"),
      "src/lib.rs": `${NS}pub fn target(a: u64) -> u64 { a }\n`,
      ...baseLeanFiles,
    });
    const featFail = unwrapFailure(
      R.collectAndValidateRustCrateDetailed({
        workspaceRoot: root,
        manifest: baseManifest,
        aeneasModuleName: "MyCrate",
      })
    );
    expect(featFail.legacyReason).toBe("fast");
    expect(featFail.diagnostic.code).toBe("CRATE_FEATURE_REJECTED");
    expect(featFail.diagnostic.symbol).toBe("fast");

    const badModFail = unwrapFailure(
      R.collectAndValidateRustCrateDetailed({
        workspaceRoot: root,
        manifest: baseManifest,
        aeneasModuleName: "theorem",
      })
    );
    expect(badModFail.legacyReason).toBe("Bad manifest");
    expect(badModFail.diagnostic.code).toBe("CRATE_INVALID_MANIFEST");
    expect(badModFail.diagnostic.fieldPath).toBe("aeneasModuleName");

    const missingThmRoot = mkTree({
      "Cargo.toml": PKG("my_crate"),
      "src/lib.rs": `${NS}pub fn target(a: u64) -> u64 { a }\n`,
      "lean/Spec.lean": baseLeanFiles["lean/Spec.lean"],
      "lean/Proof.lean": "import MyCrate\nimport Spec\ndef other := 1\n",
    });
    const thmFail = unwrapFailure(
      R.collectAndValidateRustCrateDetailed({
        workspaceRoot: missingThmRoot,
        manifest: baseManifest,
        aeneasModuleName: "MyCrate",
      })
    );
    expect(thmFail.legacyReason).toBe("target_equiv");
    expect(thmFail.diagnostic.code).toBe("CRATE_LEAN_BUNDLE_INVALID");
    expect(thmFail.diagnostic.symbol).toBe("target_equiv");
    expect(thmFail.diagnostic.path).toBe("lean/Proof.lean");
  });
});

describe("context-aware dead-code lint DX", () => {
  it.effect(
    "emits zero dead-code warnings on live private helpers in rust/proofseam-core",
    () =>
      Effect.gen(function* () {
        const rep = yield* R.auditRustCrate({
          cwd: REPO,
          crateDir: "rust/proofseam-core",
          excludeCfgTest: true,
          trimWorkspace: true,
        });
        expect(rep.verdict).toBe("pass");
        expect(
          A.filter(rep.diagnostics, (d) => d.category === "dead-code")
        ).toStrictEqual([]);

        const withTests = yield* R.auditRustCrate({
          cwd: REPO,
          crateDir: "rust/proofseam-core",
          excludeCfgTest: false,
          trimWorkspace: false,
        });
        expect(withTests.verdict).toBe("pass");
        expect(
          A.filter(withTests.diagnostics, (d) => d.category === "dead-code")
        ).toStrictEqual([]);
      })
  );

  it.effect(
    "classifies unused helpers, test-only helpers, unused pub(crate) modules, and non-public targets deterministically",
    () =>
      Effect.gen(function* () {
        const root = mkTree({
          "Cargo.toml": PKG("dead_demo"),
          "src/lib.rs": A.join(
            [
              "#![no_std]",
              "#![forbid(unsafe_code)]",
              "pub mod ops;",
              "pub(crate) mod unused_internal;",
              "use unused_internal::orphan_mod_fn;",
              "mod reexported_mod;",
              "pub use reexported_mod::exported_api;",
              "pub fn entry(x: u64) -> u64 { live_helper(x) }",
              "fn live_helper(x: u64) -> u64 { x.saturating_add(1) }",
              "fn dead_self(x: u64) -> u64 { if x == 0 { 0 } else { dead_self(x.saturating_sub(1)) } }",
              "fn test_only_helper(x: u64) -> u64 { x.saturating_add(2) }",
              "#[cfg(test)]",
              "mod tests {",
              "  #[test]",
              "  fn uses_helper() {",
              "    let _ = super::test_only_helper(1);",
              "  }",
              "}",
              "",
            ],
            "\n"
          ),
          "src/ops.rs": A.join(
            [
              "pub(crate) fn internal_target(x: u64) -> u64 { x }",
              "pub fn public_op(x: u64) -> u64 { x }",
              "",
            ],
            "\n"
          ),
          "src/unused_internal.rs":
            "pub(crate) fn orphan_mod_fn(x: u64) -> u64 { x }\n",
          "src/reexported_mod.rs": "pub fn exported_api(x: u64) -> u64 { x }\n",
        });

        const repA = yield* R.auditRustCrate({
          cwd: root,
          crateDir: ".",
          excludeCfgTest: true,
        });
        const repB = yield* R.auditRustCrate({
          cwd: root,
          crateDir: ".",
          excludeCfgTest: true,
        });
        expect(repA.verdict).toBe("pass");
        expect(repA.diagnostics).toStrictEqual(repB.diagnostics);

        const byCodeSym = A.map(
          repA.diagnostics,
          (d) => `${d.code}:${d.symbol ?? ""}:${d.context ?? ""}`
        );
        expect(byCodeSym).toContain(
          "CRATE_DEAD_CODE_UNUSED_HELPER:dead_self:unused-internal-helper"
        );
        expect(byCodeSym).toContain(
          "CRATE_DEAD_CODE_TEST_ONLY_HELPER:test_only_helper:test-only-caller"
        );
        expect(byCodeSym).toContain(
          "CRATE_DEAD_CODE_INTERNAL_MODULE:unused_internal:unused-internal-module"
        );
        expect(byCodeSym).toContain(
          "CRATE_DEAD_CODE_UNUSED_HELPER:unused_internal::orphan_mod_fn:unused-internal-helper"
        );

        expect(
          A.some(repA.diagnostics, (d) => d.symbol === "live_helper")
        ).toBe(false);
        expect(
          A.some(
            repA.diagnostics,
            (d) => d.symbol === "reexported_mod::exported_api"
          )
        ).toBe(false);
        expect(
          A.some(repA.diagnostics, (d) => d.symbol === "reexported_mod")
        ).toBe(false);

        const nonPubModRoot = mkTree({
          "Cargo.toml": PKG("mod_vis"),
          "src/lib.rs": `${NS}pub(crate) mod hidden;\npub mod ops;\npub fn top(x: u64) -> u64 { hidden::step(x) }\n`,
          "src/hidden.rs": "pub fn step(x: u64) -> u64 { x }\n",
          "src/ops.rs": "pub(crate) fn internal_target(x: u64) -> u64 { x }\n",
          ...baseLeanFiles,
        });
        const nonPubModRep = yield* R.auditRustCrate({
          cwd: nonPubModRoot,
          crateDir: ".",
          excludeCfgTest: true,
        });
        expect(nonPubModRep.verdict).toBe("pass");
        expect(
          A.some(
            nonPubModRep.diagnostics,
            (d) =>
              d.code === "CRATE_DEAD_CODE_INTERNAL_MODULE" &&
              d.symbol === "hidden"
          )
        ).toBe(false);

        const explicitTargets = unwrapRejected(
          yield* R.runCrateRustRealization({
            workspaceRoot: nonPubModRoot,
            request: {
              crateManifest: {
                ...baseManifest,
                crateName: "mod_vis",
                targetFunctions: ["hidden::step", "ops::internal_target"],
              },
              signatures: [
                { ...baseSig, rustPath: "hidden::step" },
                { ...baseSig, rustPath: "ops::internal_target" },
              ],
              vectors: [],
              aeneasModuleName: "MyCrate",
              coveragePolicy: "strict",
            },
          })
        );
        expect(explicitTargets.stage).toBe("coverage");
        expect(
          A.some(
            explicitTargets.diagnostics,
            (d) =>
              d.code === "CRATE_NON_PUBLIC_TARGET" &&
              d.symbol === "hidden::step" &&
              d.context === "non-public-module"
          )
        ).toBe(true);
        expect(
          A.some(
            explicitTargets.diagnostics,
            (d) =>
              d.code === "CRATE_NON_PUBLIC_TARGET" &&
              d.symbol === "ops::internal_target" &&
              d.context === "non-public-function"
          )
        ).toBe(true);
      })
  );

  it("parses strict Clippy/rustc dead_code diagnostics without relaxing -D warnings", () => {
    const stderr = A.join(
      [
        "error: function `orphan_helper` is never used",
        "  --> src/helpers.rs:14:4",
        "   |",
        "14 | fn orphan_helper(x: u64) -> u64 { x }",
        "   |    ^^^^^^^^^^^^^",
        "   |",
        "   = note: `-D dead-code` implied by `-D warnings`",
        "warning: module `internal` is never used",
        "  --> src/lib.rs:4:12",
        "   |",
        "4  | pub(crate) mod internal;",
        "",
      ],
      "\n"
    );
    const diags = R.classifyRustCompilerDiagnostics(stderr);
    expect(diags.length).toBe(2);
    expect(
      A.map(diags, (d) => [d.code, d.path, d.symbol, d.context])
    ).toStrictEqual([
      [
        "CRATE_CLIPPY_DEAD_CODE",
        "src/helpers.rs:14",
        "orphan_helper",
        "strict-deny-warnings",
      ],
      [
        "CRATE_CLIPPY_DEAD_CODE",
        "src/lib.rs:4",
        "internal",
        "strict-deny-warnings",
      ],
    ]);
    for (const d of diags) {
      expect(d.severity).toBe("error");
      expect(d.hint).toContain("Do not add #[allow(dead_code)]");
    }
  });

  it.effect(
    "does not flag trait-impl methods reached implicitly through operators or traits",
    () =>
      Effect.gen(function* () {
        const root = mkTree({
          "Cargo.toml": PKG("trait_impl_demo"),
          "src/lib.rs": A.join(
            [
              "#![no_std]",
              "#![forbid(unsafe_code)]",
              "#[derive(Copy, Clone)]",
              "pub struct W(pub u64);",
              "impl core::ops::Add for W {",
              "  type Output = W;",
              "  fn add(self, rhs: W) -> W { W(self.0.saturating_add(rhs.0)) }",
              "}",
              "impl PartialEq for W {",
              "  fn eq(&self, other: &W) -> bool { self.0 == other.0 }",
              "}",
              "pub fn sum_eq(a: u64, b: u64) -> bool {",
              "  let x = W(a);",
              "  (x + W(b)) == x",
              "}",
              "",
            ],
            "\n"
          ),
        });
        const rep = yield* R.auditRustCrate({
          cwd: root,
          crateDir: ".",
          excludeCfgTest: true,
        });
        expect(rep.verdict).toBe("pass");
        expect(
          A.filter(rep.diagnostics, (d) => d.category === "dead-code")
        ).toStrictEqual([]);
      })
  );

  it("keeps truncated diagnostic text UTF-16 well-formed across surrogate pairs", () => {
    const boundary = `${Str.repeat(356)("a")}😀tail`;
    const diag = R.makeCrateDiagnostic({
      code: "CRATE_INVALID_REQUEST",
      severity: "error",
      category: "schema",
      message: boundary,
      path: `${Str.repeat(236)("p")}😀xxxx`,
    });
    expect(S.is(R.CrateDiagnostic)(diag)).toBe(true);
    expect(Str.endsWith("...")(diag.message)).toBe(true);
    expect(Str.endsWith("...")(diag.path ?? "")).toBe(true);

    const loneSurrogate = R.makeCrateDiagnostic({
      code: "CRATE_INVALID_REQUEST",
      severity: "error",
      category: "schema",
      message: `bad \uD800 surrogate`,
    });
    expect(S.is(R.CrateDiagnostic)(loneSurrogate)).toBe(true);
  });
});

describe("toolchain provenance coherence and bounded --fresh replay reporting", () => {
  it("verifies coherent toolchain pins and fails closed on drift", () => {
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
    expect(ok.issues).toStrictEqual([]);
    expect(ok.digest).toMatch(/^sha256:[0-9a-f]{64}$/u);
    expect(S.is(R.ToolchainProvenance)(ok)).toBe(true);

    const diffCommit = R.verifyToolchainProvenance({
      ...base,
      charonCommit: "111122223333",
    });
    expect(diffCommit.digest).not.toBe(ok.digest);

    const driftStamp = R.verifyToolchainProvenance({
      ...base,
      aeneasStamp: { ...stamp, lean: "leanprover/lean4:v4.35.0" },
    });
    expect(driftStamp.coherent).toBe(false);
    expect(driftStamp.issues.length).toBeGreaterThanOrEqual(2);

    const staleAeneasStamp = R.verifyToolchainProvenance({
      ...base,
      charonStamp: { ...stamp, aeneas: "nightly-2020.01.01-deadbee" },
      aeneasStamp: { ...stamp, aeneas: "nightly-2020.01.01-deadbee" },
    });
    expect(staleAeneasStamp.coherent).toBe(false);
    expect(
      A.some(staleAeneasStamp.issues, (s) =>
        Str.includes("nightly-2020.01.01-deadbee")(s)
      )
    ).toBe(true);

    const bundledRustDrift = R.verifyToolchainProvenance({
      ...base,
      charonBundledRust: "nightly-2025-01-01",
    });
    expect(bundledRustDrift.coherent).toBe(false);
    expect(
      A.some(bundledRustDrift.issues, (s) =>
        Str.includes("bundled rust-toolchain")(s)
      )
    ).toBe(true);

    const driftExpected = R.verifyToolchainProvenance({
      ...base,
      expected: {
        leanCommit: "aaaaaaaaaaaa",
        charonCommit: "bbbbbbbbbbbb",
        aeneasVersion: "0.9.9",
      },
    });
    expect(driftExpected.coherent).toBe(false);
    expect(driftExpected.issues.length).toBe(3);

    const shortExpected = R.verifyToolchainProvenance({
      ...base,
      expected: {
        leanCommit: "",
        charonCommit: "f",
        aeneasVersion: "   ",
      },
    });
    expect(shortExpected.coherent).toBe(false);
    expect(shortExpected.issues.length).toBe(3);

    const asymmetricStamp = R.verifyToolchainProvenance({
      ...base,
      aeneasStamp: undefined,
    });
    expect(asymmetricStamp.coherent).toBe(false);
    expect(
      A.some(asymmetricStamp.issues, (s) => Str.includes("mismatch")(s))
    ).toBe(true);

    const corruptStamp = R.verifyToolchainProvenance({
      ...base,
      stampErrors: [
        "Malformed provision stamp at /tmp/.proofseam-provision.json",
      ],
    });
    expect(corruptStamp.coherent).toBe(false);
    expect(corruptStamp.issues).toContain(
      "Malformed provision stamp at /tmp/.proofseam-provision.json"
    );
  });

  it("builds leanchecker args for standard vs --fresh mode and computes bounded replay reports", () => {
    expect(
      R.buildLeancheckerReplayArgs({ moduleName: "Proof", fresh: false })
    ).toStrictEqual(["Proof"]);
    expect(
      R.buildLeancheckerReplayArgs({ moduleName: "Proof", fresh: true })
    ).toStrictEqual(["--fresh", "Proof"]);

    const okReport = R.summarizeReplayReport({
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
    expect(okReport.bounded).toBe(true);
    expect(okReport.totalDurationMs).toBe(3_000);
    expect(S.is(R.LeancheckerReplayReport)(okReport)).toBe(true);

    const overBound = R.summarizeReplayReport({
      fresh: true,
      boundMs: 2_500,
      modules: [
        ...okReport.modules,
        {
          moduleName: "SlowProof",
          fresh: true,
          passed: true,
          durationMs: 2_600,
          timedOut: false,
        },
      ],
    });
    expect(overBound.bounded).toBe(false);
    expect(overBound.totalDurationMs).toBe(5_600);

    const timedOut = R.summarizeReplayReport({
      fresh: true,
      boundMs: 10_000,
      modules: [
        {
          moduleName: "Proof",
          fresh: true,
          passed: false,
          durationMs: 2_000,
          timedOut: true,
        },
      ],
    });
    expect(timedOut.bounded).toBe(false);
  });
});
