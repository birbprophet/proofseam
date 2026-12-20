import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { describe, expect, it } from "@effect/vitest";
import * as C from "@proofseam/contract";
import * as R from "@proofseam/realize";
import * as Arr from "effect/Array";
import * as Cause from "effect/Cause";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

type S = ReadonlyArray<string>;
const vec = {
  caseId: Schema.decodeSync(C.CaseId)("add-0"),
  inputJson: '{"op":"checkedAddU64","a":"1","b":"2"}',
  expectedJson: '"3"',
} as const;
const HDR = "#![no_std]\n#![forbid(unsafe_code)]\n";
const ADD =
  "pub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> { a.checked_add(b) }\n";
const [FN, MOD] = ["checked_add_u64", "Proofseam.Arith"];
const exf = R.extractRustFunctionNames;
const req0: R.RealizeRustRequest = {
  moduleName: MOD,
  relativePath: "crate/lib.rs",
  vectors: [vec],
  manifest: {
    ops: ["checkedAddU64"],
    crateName: "arith_kernel",
    aeneasModuleName: "ArithKernel",
    equivalenceProofPath: "proof.lean",
    requiredTheorems: [{ op: "checkedAddU64", name: "checked_add_u64_equiv" }],
    checkWasm32: true,
  },
};
const cov = (p: R.RustCoveragePolicy, d: S, v: S, u: S, m: S = []) => ({
  policy: p,
  definedFunctions: d,
  provenFunctions: v,
  uncoveredFunctions: u,
  missingProvenFunctions: m,
});

describe("per-function Rust coverage scanner and audit", () => {
  it("extracts clean, sibling, const-generic, and nested fns", () => {
    const sat =
      "pub const fn saturating_add_u64(a: u64, b: u64) -> u64 { a.saturating_add(b) }\n";
    const both = [FN, "saturating_add_u64"];
    const c0 = `${HDR}#[must_use]\n${sat}${ADD}`;
    const a0 = R.auditRustFunctionCoverage({ code: c0, provenFunctions: both });
    expect(a0).toStrictEqual(cov("strict", both, both, []));
    const rows = [
      `async_helper const_helper ffi_like generic_fn impl::hidden impl::hidden_two match priv_helper trait::defaulted trait::sneaky vis_crate vis_pub vis_super|pub fn vis_pub() -> u64 { 1 }\npub(crate) fn vis_crate() -> u64 { 2 }\npub(super) fn vis_super() -> u64 { 3 }\nfn priv_helper() -> u64 { 4 }\nconst fn const_helper() -> u64 { 5 }\nasync fn async_helper() -> u64 { 6 }\npub unsafe extern "C" fn ffi_like() -> u64 { 7 }\nfn generic_fn<T: Copy, F: Fn(u64) -> u64>(x: T, _f: F) -> T { x }\nfn r#match(x: u64) -> u64 { x }\nimpl Foo { pub fn hidden() -> u64 { 0 } pub(crate) const fn hidden_two<T>(x: T) -> T { x } }\ntrait Bar { fn sneaky(&self) -> u64; fn defaulted(&self) -> u64 { 1 } }`,
      `${FN}|#![attr(fn inner_attr() {})]\n#[attr(fn outer_attr() {})]\npub const A: &str = "pub fn in_str() {}";\npub const B: &str = r#"fn in_raw() {}"#;\npub const C: char = '{'; pub const D: char = '}';\npub type Cb = fn(u64) -> u64; pub type UCb = unsafe extern "C" fn(u64) -> u64;\npub type Hrtb = for<'a> fn(&'a u64) -> u64;\npub const fn checked_add_u64(a: u64, b: u64) -> Option<u64> { let _f: fn(u64) -> u64 = |x| x; a.checked_add(b) }`,
      "impl::backdoor|impl Foo<{ 1 + 1 }> { pub fn backdoor() -> u64 { 0 } }",
      "impl::backdoor|impl<const N: usize> Foo<{ 1 + 1 }> { pub fn backdoor() -> u64 { 0 } }",
      "impl::default|impl Default for Foo<{ 2 }> { fn default() -> Self { Foo } }",
      "trait::hidden|pub trait Tr<const N: usize = { 1 }> { fn hidden() -> u64 { 0 } }",
      "impl::backdoor|const _: () = { impl Foo { pub fn backdoor() -> u64 { 0 } } };",
      `${FN} impl::b|pub fn checked_add_u64() -> u64 { impl Foo { pub fn b() -> u64 { 0 } } 0 }`,
      `${FN} trait::b|pub fn checked_add_u64() -> u64 { trait T { fn b() -> u64 { 0 } } 0 }`,
      "nested::hidden|pub static F: fn() -> u64 = { fn hidden() -> u64 { 7 } hidden };",
    ];
    for (const row of rows) {
      const sep = Str.indexOf("|")(row).pipe((o) =>
        o._tag === "Some" ? o.value : -1
      );
      const [exp, src] = [Str.slice(0, sep)(row), Str.slice(sep + 1)(row)];
      const got = R.extractRustFunctionNames(`${HDR}${src}`);
      expect(Arr.join(got, " ")).toBe(exp);
    }
    const sc = `${HDR}const _: () = { impl Foo { pub fn checked_add_u64() -> u64 { 0 } } };`;
    const sp = R.auditRustFunctionCoverage({ code: sc, provenFunctions: [FN] });
    const im = `impl::${FN}`;
    expect(sp).toStrictEqual(cov("strict", [im], [], [im], [FN]));
    expect(R.validateRustSource(`${HDR}#[derive(Default)]\n`)).toBeDefined();
    expect(exf(`${HDR}fn r#checked_add_u64() {}\n`)).toStrictEqual([FN]);
  });

  it.effect("rejects uncovered and missing expected fns fail-closed", () =>
    Effect.gen(function* () {
      const ws = mkdtempSync(join(tmpdir(), "ps-cov-e2e-"));
      const wf = (rel: string, s: string) => writeFileSync(join(ws, rel), s);
      try {
        mkdirSync(join(ws, "lean/proofseam"), { recursive: true });
        mkdirSync(join(ws, "crate"), { recursive: true });
        wf(
          "lean/proofseam/arith.lean",
          "namespace Proofseam.Arith\nend Proofseam.Arith\n"
        );
        wf(
          "proof.lean",
          "import ArithKernel\nimport proofseam.arith\ntheorem checked_add_u64_equiv : True := trivial\n"
        );
        const cfg = {
          workspaceRoot: ws,
          lakeDirectory: "lean",
          leanBinary: "/no/l",
          charonBinary: "/no/c",
          aeneasBinary: "/no/a",
        };
        const dm = { ...req0.manifest, coveragePolicy: "disclose" as const };
        const r1 = `${HDR}${ADD}pub fn extra(x: u64) -> u64 { x }\n`;
        const r2 = `${HDR}pub fn other(x: u64) -> u64 { x }\n`;
        const runs = [
          [r1, req0, "Uncovered Rust functions in verified file", "extra"],
          [r2, { ...req0, manifest: dm }, "Missing expected proven Rust", FN],
        ] as const;
        for (const [code, request, reason, nm] of runs) {
          wf("crate/lib.rs", code);
          const rustRelativePath = "crate/lib.rs";
          const a = yield* R.verifyRustSourceAgainstSpec({
            config: cfg,
            request,
            rustRelativePath,
          });
          expect(a._tag).toBe("Rejected");
          if (a._tag === "Rejected") {
            expect(a.reason).toContain(reason);
            expect(a.reason).toContain(nm);
            expect(a.extractionSucceeded || a.proofPassed).toBe(false);
          }
        }
      } finally {
        rmSync(ws, { recursive: true, force: true });
      }
    })
  );

  it("emits complete, partial, missing, and bounded assumptions", () => {
    type Ax = ReadonlyArray<C.KernelAxiom>;
    const receiptDigest = C.sha256Digest("receipt");
    const chk = (
      coverage: R.RustFunctionCoverage,
      ids: string,
      sub: string,
      axioms: Ax = []
    ) => {
      const i = { moduleName: MOD, axioms, receiptDigest, coverage };
      const entries = R.buildRustAssumptionsEntries(i);
      const got = Arr.map(entries, (e) => e.id);
      expect(Arr.join(got, ",")).toBe(ids);
      const st = entries[1]?.statement ?? "";
      expect(st).toContain(sub);
      const led = { status: "verified" as const, sealed: true, entries };
      expect(Result.isSuccess(C.makeAssumptionsLedger(led))).toBe(true);
      return st;
    };
    const cId = "lean-axiom:propext,rust-coverage:complete";
    const pId = "lean-axioms:none,rust-coverage:partial";
    chk(cov("strict", [FN], [FN], []), cId, FN, ["propext"]);
    const pSt = chk(cov("disclose", [FN, "ex"], [FN], ["ex"]), pId, "ex");
    expect(pSt).toContain("policy=disclose");
    chk(cov("strict", [], [], [], [FN]), pId, `missing=[${FN}]`);
    const many = Arr.makeBy(40, (n) => `extra_long_unproven_${String(n)}`);
    const rev = Arr.reverse(many);
    const s1 = chk(cov("disclose", [FN, ...many], [FN], many), pId, "...");
    const s2 = chk(cov("disclose", [...rev, FN], [FN], rev), pId, "...");
    expect(s1.length).toBeLessThanOrEqual(512);
    expect(s1).toMatch(/\[sha256:[0-9a-f]{64}\]$/u);
    expect(Str.slice(-73)(s1)).toBe(Str.slice(-73)(s2));
  });

  it.effect("sanitizes single-line field paths on invalid inputs", () =>
    Effect.gen(function* () {
      const dec = Schema.decodeUnknownResult(R.RustCoveragePolicy);
      const okP = Arr.map(["strict", "disclose", "loose"], (v) =>
        Result.isSuccess(dec(v))
      );
      expect(okP).toStrictEqual([true, true, false]);
      const extraFlag = { skipProof: true };
      const evilKey = { ["evil\nINJECTED: forged\r\tline"]: true };
      const cfg = { workspaceRoot: tmpdir(), lakeDirectory: "lean" };
      const badPol = Object.assign({ ...req0.manifest }, { coveragePolicy: 9 });
      const badCrate = { ...req0.manifest, crateName: "Bad-Crate" };
      const cases: ReadonlyArray<readonly [R.RealizeRustRequest, string]> = [
        [Object.assign({ ...req0 }, { moduleName: 42 }), "moduleName"],
        [{ ...req0, ...extraFlag }, "skipProof"],
        [{ ...req0, ...evilKey }, "evil INJECTED: forged line"],
        [{ ...req0, manifest: badPol }, "manifest.coveragePolicy"],
        [{ ...req0, manifest: badCrate }, "manifest.crateName"],
      ];
      const checkLine = (msg: string, pfx: string, sub: string) => {
        expect(Str.startsWith(pfx)(msg)).toBe(true);
        expect(msg).toContain(sub);
        expect(/[\r\n\t]/u.test(msg)).toBe(false);
      };
      const rPfx = "Invalid request or forbidden caller proof flag";
      for (const [request, path] of cases) {
        const ex = yield* Effect.exit(
          R.realizeNoStdRust({ config: cfg, request })
        );
        expect(Exit.isFailure(ex)).toBe(true);
        if (Exit.isFailure(ex)) {
          const err = Cause.squash(ex.cause);
          checkLine(
            err instanceof Error ? err.message : String(err),
            rPfx,
            path
          );
        }
      }
      const h = C.sha256Digest("spec");
      const m = { moduleName: MOD, specHash: h };
      const art: C.RealizedArtifact = {
        ...m,
        kind: "no-std-rust",
        relativePath: "crate/lib.rs",
        contentHash: h,
        vectors: [vec],
      };
      const rec: C.VerificationReceipt = {
        ...m,
        backend: "lean4",
        toolchain: "leanprover/lean4:v4.36.0",
        tcbLoc: 10,
        deBruijnBudgetLoc: C.DEFAULT_DE_BRUIJN_BUDGET_LOC,
        theoremCount: 0,
        claims: [],
      };
      const sealBad = R.sealRustRealizationAssurance({
        workspaceRoot: tmpdir(),
        artifact: art,
        receipt: rec,
        ...evilKey,
      });
      expect(Result.isFailure(sealBad)).toBe(true);
      const sPfx = "Invalid seal input or forbidden caller proof flag";
      if (Result.isFailure(sealBad))
        checkLine(sealBad.failure, sPfx, "evil INJECTED: forged line");
    })
  );
});
