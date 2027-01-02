import {
  mkdirSync,
  mkdtempSync,
  rmSync,
  symlinkSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { expect, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import { decodeProofseamConfig } from "@proofseam/core/contract";
import {
  buildLakeWfailArgs,
  checkLakeWfailOutput,
  compareDeclaredTrace,
  DEFAULT_ALLOWED_AXIOMS,
  evaluateArithDiff,
  expectedStatement,
  extractCargoExampleExecutable,
  formatArithDiffRustInput,
  judgeReplay,
  kernelVectorFailure,
  kernelVectorModule,
  MAX_ROUNDING_TOLERANCE_UNITS,
  maxForWidth,
  parseFramedArithDiffRows,
  parsePrintAxiomsOutput,
  parseRustArithDiffRows,
  readTraceDeclarations,
  renderLeanArithDiffScript,
  renderPrintAxiomsScript,
  scanLeanRootZeroSorry,
  scanLeanSourceStrict,
  validateLeanBundleSource,
  validateRustFunctionSignature,
} from "@proofseam/core/realize";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as R from "effect/Result";
import * as S from "effect/String";

const VALID_SHA =
  "sha256:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

it.effect(
  "Aeneas submodule imports and pinned verifier leanDeps fail closed on soundness violations",
  () =>
    E.gen(function* () {
      const importCases = [
        { imp: "Aeneas", allowAeneas: true, ok: true },
        { imp: "Aeneas.Std", allowAeneas: true, ok: true },
        { imp: "Aeneas.Std.WP", allowAeneas: true, ok: true },
        { imp: "Aeneas.Progress", allowAeneas: true, ok: true },
        { imp: "Aeneas.Std", allowAeneas: false, ok: false },
        { imp: "Aeneas.sorry", allowAeneas: true, ok: false },
        { imp: "Aeneas.axiom", allowAeneas: true, ok: false },
        { imp: "AeneasX.Std", allowAeneas: true, ok: false },
        { imp: "Mathlib.Data.Nat", allowAeneas: true, ok: false },
        { imp: "Lean.Meta", allowAeneas: true, ok: false },
      ] as const;
      const impVerdict = yield* exhaustive({
        axes: { tc: importCases },
        prop: ({ tc: { imp, allowAeneas, ok } }) =>
          E.sync(() => {
            const allowed = new Set(
              allowAeneas ? ["Aeneas", "Spec"] : ["Spec"]
            );
            const src = `import ${imp}\ntheorem t : True := trivial\n`;
            const res = validateLeanBundleSource({
              src,
              allowedImports: allowed,
            });
            expect(res === undefined, `${imp}/${String(allowAeneas)}`).toBe(ok);
            const badSrc = `import ${imp}\ntheorem t : True := sorry\n`;
            expect(
              validateLeanBundleSource({
                src: badSrc,
                allowedImports: allowed,
              })
            ).toBe("Forbidden Lean");
          }),
      });
      expect(impVerdict._tag).toBe("Passed");

      const configCases = [
        {
          name: "valid-pinned-aeneas",
          verifier: {
            leanRoots: ["lean"],
            leanPaths: ["vendor/aeneas/.lake/build/lib/lean"],
            leanDeps: [{ root: "Aeneas", sha256: VALID_SHA, meta: true }],
            maxTcbLoc: 5000,
          },
          ok: true,
        },
        {
          name: "unpinned-missing-sha256",
          verifier: {
            leanPaths: ["vendor/aeneas"],
            leanDeps: [{ root: "Aeneas" }],
          },
          ok: false,
        },
        {
          name: "bad-sha256-digest",
          verifier: {
            leanPaths: ["vendor/aeneas"],
            leanDeps: [{ root: "Aeneas", sha256: "sha256:deadbeef" }],
          },
          ok: false,
        },
        {
          name: "reserved-root-Lean",
          verifier: {
            leanPaths: ["vendor/aeneas"],
            leanDeps: [{ root: "Lean", sha256: VALID_SHA }],
          },
          ok: false,
        },
        {
          name: "reserved-root-Init",
          verifier: {
            leanPaths: ["vendor/aeneas"],
            leanDeps: [{ root: "Init", sha256: VALID_SHA }],
          },
          ok: false,
        },
        {
          name: "reserved-root-Std",
          verifier: {
            leanPaths: ["vendor/aeneas"],
            leanDeps: [{ root: "Std", sha256: VALID_SHA }],
          },
          ok: false,
        },
        {
          name: "reserved-root-Lake",
          verifier: {
            leanPaths: ["vendor/aeneas"],
            leanDeps: [{ root: "Lake", sha256: VALID_SHA }],
          },
          ok: false,
        },
        {
          name: "unpaired-leanDeps-without-leanPaths",
          verifier: {
            leanDeps: [{ root: "Aeneas", sha256: VALID_SHA }],
          },
          ok: false,
        },
        {
          name: "unpaired-leanPaths-without-leanDeps",
          verifier: {
            leanPaths: ["vendor/aeneas"],
          },
          ok: false,
        },
        {
          name: "duplicate-leanDeps-root",
          verifier: {
            leanPaths: ["vendor/aeneas"],
            leanDeps: [
              { root: "Aeneas", sha256: VALID_SHA },
              { root: "Aeneas", sha256: VALID_SHA },
            ],
          },
          ok: false,
        },
        {
          name: "duplicate-leanPaths",
          verifier: {
            leanPaths: ["vendor/aeneas", "vendor/aeneas"],
            leanDeps: [{ root: "Aeneas", sha256: VALID_SHA }],
          },
          ok: false,
        },
        {
          name: "escaping-leanPath",
          verifier: {
            leanPaths: ["../aeneas"],
            leanDeps: [{ root: "Aeneas", sha256: VALID_SHA }],
          },
          ok: false,
        },
        {
          name: "zero-maxTcbLoc",
          verifier: {
            maxTcbLoc: 0,
          },
          ok: false,
        },
      ] as const;
      const cfgVerdict = yield* exhaustive({
        axes: { tc: configCases },
        prop: ({ tc: { name, verifier, ok } }) =>
          E.sync(() => {
            const raw = JSON.stringify({
              version: 1,
              mode: "gate",
              verifier,
            });
            const dec = decodeProofseamConfig(raw);
            expect(R.isSuccess(dec), name).toBe(ok);
          }),
      });
      expect(cfgVerdict._tag).toBe("Passed");
    })
);

it.effect(
  "bounded ±1-unit rounding tolerance validates scalar integer seams and fails closed on drift",
  () =>
    E.gen(function* () {
      expect(MAX_ROUNDING_TOLERANCE_UNITS).toBe(1);
      const sigCases = [
        {
          label: "u64-tol-1",
          returnType: { kind: "scalar", scalar: "u64" },
          roundingTolerance: { maxUnits: 1, reason: "bps floor vs ceil" },
          ok: true,
        },
        {
          label: "i64-tol-1",
          returnType: { kind: "scalar", scalar: "i64" },
          roundingTolerance: { maxUnits: 1, reason: "fixed-point rounding" },
          ok: true,
        },
        {
          label: "bool-tol-1-refused",
          returnType: { kind: "scalar", scalar: "bool" },
          roundingTolerance: { maxUnits: 1, reason: "invalid bool tolerance" },
          ok: false,
        },
        {
          label: "option-tol-1-refused",
          returnType: {
            kind: "option",
            inner: { kind: "scalar", scalar: "u64" },
          },
          roundingTolerance: {
            maxUnits: 1,
            reason: "invalid option tolerance",
          },
          ok: false,
        },
        {
          label: "u64-tol-2-refused",
          returnType: { kind: "scalar", scalar: "u64" },
          roundingTolerance: { maxUnits: 2, reason: "exceeds bound" },
          ok: false,
        },
        {
          label: "u64-tol-0-refused",
          returnType: { kind: "scalar", scalar: "u64" },
          roundingTolerance: { maxUnits: 0, reason: "use exact omission" },
          ok: false,
        },
        {
          label: "u64-blank-reason-refused",
          returnType: { kind: "scalar", scalar: "u64" },
          roundingTolerance: { maxUnits: 1, reason: "   " },
          ok: false,
        },
      ] as const;
      const sigVerdict = yield* exhaustive({
        axes: { tc: sigCases },
        prop: ({ tc: { label, returnType, roundingTolerance, ok } }) =>
          E.sync(() => {
            const res = validateRustFunctionSignature({
              rustPath: "bps_mul",
              leanName: "Spec.bpsMul",
              params: [
                { name: "amount", type: { kind: "scalar", scalar: "u64" } },
                { name: "bps", type: { kind: "scalar", scalar: "u64" } },
              ],
              returnType,
              roundingTolerance,
            });
            expect(R.isSuccess(res), label).toBe(ok);
            if (R.isSuccess(res)) {
              const stmt = expectedStatement({
                sig: res.success,
                extracted: "demo.bps_mul",
              });
              expect(stmt).toContain("_root_.Int.natAbs");
              expect(stmt).toContain("≤ 1");
              const mod = kernelVectorModule({
                imports: ["Spec"],
                vectors: [
                  {
                    leanName: "Spec.bpsMul",
                    renderedArgs: ["1000", "2500"],
                    renderedExpected: "250",
                    returnType: "Aeneas.Std.U64",
                    maxToleranceUnits: 1,
                  },
                ],
              });
              expect(mod).toContain("≤ 1 := by decide");
            }
          }),
      });
      expect(sigVerdict._tag).toBe("Passed");

      const makeTraceToml = (
        type: "u64" | "i64",
        eps: string,
        faultVal: string,
        withFault = true
      ) => `[[trace-diff]]
name = "bps_seam"
reference = ["ref"]
candidate = ["port"]
rows = 2
timeout_ms = 5000
max_bytes = 65536
fields = [
  { name = "out", type = "${type}", comparator = "abs", epsilon = ${eps}, range = { min = "0", max = "100000" } }
]
must_hit = [{ name = "hit0", field = "out", value = "500" }]
${withFault ? `faults = [{ name = "drift2", field = "out", tick = 0, value = "${faultVal}" }]` : ""}
`;
      expect(
        R.isFailure(readTraceDeclarations(makeTraceToml("u64", "0.5", "505")))
      ).toBe(true);
      expect(
        R.isFailure(readTraceDeclarations(makeTraceToml("i64", "-1", "505")))
      ).toBe(true);
      expect(
        R.isFailure(
          readTraceDeclarations(makeTraceToml("u64", "1", "505", false))
        )
      ).toBe(true);

      const traceVerdict = yield* checkTape({
        seed: 0x664_0001,
        runs: 80,
        gen: (t) => ({
          type: t.pick(["u64", "i64"] as const) ?? "u64",
          base: t.int(10, 50_000),
          delta: t.int(-3, 3),
        }),
        prop: ({ type, base, delta }) =>
          E.sync(() => {
            const source = makeTraceToml(type, "1", "503");
            const decls = readTraceDeclarations(source);
            expect(R.isSuccess(decls)).toBe(true);
            const refLines = `${JSON.stringify({ tick: 0, state: { out: "500" } })}\n${JSON.stringify({ tick: 1, state: { out: String(base) } })}\n`;
            const portLines = `${JSON.stringify({ tick: 0, state: { out: "500" } })}\n${JSON.stringify({ tick: 1, state: { out: String(base + delta) } })}\n`;
            const cap = (text: string) => ({
              stdout: Buffer.from(text),
              exitCode: 0,
              elapsedMs: 1,
              timedOut: false,
              truncated: false,
            });
            const cmp = compareDeclaredTrace({
              source,
              name: "bps_seam",
              reference: cap(refLines),
              candidate: cap(portLines),
            });
            if (R.isFailure(cmp)) {
              expect.unreachable(JSON.stringify(cmp));
            } else {
              expect(cmp.success.verdict).toBe(
                Math.abs(delta) <= 1 ? "equivalent" : "diverged"
              );
              if (Math.abs(delta) <= 1) {
                expect(cmp.success.killed[0]?.detectedAbsoluteDifference).toBe(
                  "3"
                );
              }
            }
          }),
      });
      expect(traceVerdict._tag, JSON.stringify(traceVerdict)).toBe("Passed");
    })
);

it.effect(
  "strict lean-root-audit lexical scanner, lake --wfail checks, and #print axioms parser fail closed",
  () =>
    E.gen(function* () {
      const scanCases = [
        {
          name: "clean-aeneas-import",
          src: 'import Aeneas\nimport Aeneas.Std\ndef msg : String := "sorry"\ntheorem ok : 1 + 1 = 2 := rfl\n',
          findings: 0,
          aeneas: ["Aeneas", "Aeneas.Std"],
        },
        {
          name: "sorry-token",
          src: "import Aeneas.Std\ntheorem bad : False := sorry\n",
          findings: 1,
          aeneas: ["Aeneas.Std"],
        },
        {
          name: "admit-token",
          src: "theorem bad : False := by admit\n",
          findings: 1,
          aeneas: [],
        },
        {
          name: "axiom-token",
          src: "axiom cheat : False\n",
          findings: 1,
          aeneas: [],
        },
        {
          name: "native-decide",
          src: "theorem bad : 1 = 1 := by native_decide\n",
          findings: 1,
          aeneas: [],
        },
        {
          name: "guillemet-sorry",
          src: "def «sorry» : Nat := 0\n",
          findings: 1,
          aeneas: [],
        },
        {
          name: "disable-warning-as-error",
          src: "set_option warningAsError false\ntheorem ok : True := trivial\n",
          findings: 1,
          aeneas: [],
        },
        {
          name: "skip-kernel-tc",
          src: "set_option debug.skipKernelTC true\ntheorem ok : True := trivial\n",
          findings: 2,
          aeneas: [],
        },
        {
          name: "nul-byte",
          src: "theorem ok : True := trivial\0\n",
          findings: 1,
          aeneas: [],
        },
        {
          name: "unterminated-block-comment",
          src: "/- open comment\ntheorem ok : True := trivial\n",
          findings: 1,
          aeneas: [],
        },
        {
          name: "unterminated-string",
          src: 'def s := "oops\n',
          findings: 1,
          aeneas: [],
        },
      ] as const;
      const scanVerdict = yield* exhaustive({
        axes: { tc: scanCases },
        prop: ({ tc: { name, src, findings, aeneas } }) =>
          E.sync(() => {
            const res = scanLeanSourceStrict({
              path: "Test.lean",
              source: src,
            });
            expect(res.findings.length, name).toBe(findings);
            expect(res.aeneasImports, name).toStrictEqual([...aeneas]);
          }),
      });
      expect(scanVerdict._tag).toBe("Passed");

      const tmp = mkdtempSync(join(tmpdir(), "ps-lean-root-scan-"));
      try {
        expect(R.isFailure(scanLeanRootZeroSorry(join(tmp, "missing")))).toBe(
          true
        );
        const emptyRoot = join(tmp, "empty");
        mkdirSync(join(emptyRoot, ".lake", "packages", "dep"), {
          recursive: true,
        });
        writeFileSync(join(emptyRoot, "lakefile.toml"), 'name = "empty"\n');
        writeFileSync(
          join(emptyRoot, ".lake", "packages", "dep", "Dep.lean"),
          "theorem dep_ok : True := trivial\n"
        );
        const emptyRes = scanLeanRootZeroSorry(emptyRoot);
        expect(R.isFailure(emptyRes)).toBe(true);
        if (R.isFailure(emptyRes))
          expect(emptyRes.failure.code).toBe("empty-proof-root");
        const lakefileOnlyRoot = join(tmp, "lakefile-only");
        mkdirSync(lakefileOnlyRoot);
        writeFileSync(
          join(lakefileOnlyRoot, "lakefile.lean"),
          "import Lake\nopen Lake DSL\n"
        );
        const lakefileOnlyRes = scanLeanRootZeroSorry(lakefileOnlyRoot);
        expect(R.isFailure(lakefileOnlyRes)).toBe(true);
        if (R.isFailure(lakefileOnlyRes))
          expect(lakefileOnlyRes.failure.code).toBe("empty-proof-root");
        const realRoot = join(tmp, "root");
        mkdirSync(realRoot);
        writeFileSync(
          join(realRoot, "Ok.lean"),
          "theorem ok : True := trivial\n"
        );
        const okScan = scanLeanRootZeroSorry(realRoot);
        expect(R.isSuccess(okScan)).toBe(true);
        if (R.isSuccess(okScan)) {
          expect(okScan.success.scannedFiles).toBe(1);
          expect(okScan.success.scannedModules).toStrictEqual(["Ok"]);
        }
        const symRoot = join(tmp, "sym");
        symlinkSync(realRoot, symRoot);
        const symRes = scanLeanRootZeroSorry(symRoot);
        expect(R.isFailure(symRes)).toBe(true);
        if (R.isFailure(symRes))
          expect(symRes.failure.code).toBe("symlink-rejected");
        const innerSymRoot = join(tmp, "inner-sym");
        mkdirSync(innerSymRoot);
        symlinkSync(
          join(realRoot, "Ok.lean"),
          join(innerSymRoot, "Linked.lean")
        );
        const innerSymRes = scanLeanRootZeroSorry(innerSymRoot);
        expect(R.isFailure(innerSymRes)).toBe(true);
        if (R.isFailure(innerSymRes))
          expect(innerSymRes.failure.code).toBe("symlink-rejected");
        const badUtf8 = join(realRoot, "BadUtf8.lean");
        writeFileSync(badUtf8, Buffer.from([0xff, 0xfe, 0xfd]));
        const utfRes = scanLeanRootZeroSorry(realRoot);
        expect(R.isFailure(utfRes)).toBe(true);
        if (R.isFailure(utfRes))
          expect(utfRes.failure.code).toBe("invalid-utf8");
      } finally {
        rmSync(tmp, { recursive: true, force: true });
      }

      const wfailOk = buildLakeWfailArgs(["Proof.Main"]);
      expect(R.isSuccess(wfailOk)).toBe(true);
      if (R.isSuccess(wfailOk))
        expect(wfailOk.success).toStrictEqual([
          "--wfail",
          "build",
          "Proof.Main",
        ]);
      expect(R.isFailure(buildLakeWfailArgs(["--no-wfail"]))).toBe(true);

      const lakeOutCases = [
        { res: { code: 0, stdout: "Build completed\n", stderr: "" }, ok: true },
        {
          res: { code: 0, stdout: "warning: unused variable\n", stderr: "" },
          ok: false,
          code: "lake-warning",
        },
        {
          res: { code: 0, stdout: "", stderr: "warning: sorry\n" },
          ok: false,
          code: "lake-warning",
        },
        {
          res: { code: 1, stdout: "", stderr: "error: build failed\n" },
          ok: false,
          code: "lake-build-failed",
        },
        {
          res: { code: 0, stdout: "ok\0\n", stderr: "" },
          ok: false,
          code: "protocol-error",
        },
        {
          res: { code: 0, stdout: "", stderr: "", timedOut: true },
          ok: false,
          code: "timeout",
        },
      ] as const;
      for (const tc of lakeOutCases) {
        const checked = checkLakeWfailOutput(tc.res);
        expect(R.isSuccess(checked)).toBe(tc.ok);
        if (!tc.ok && R.isFailure(checked))
          expect(checked.failure.code).toBe(tc.code);
      }

      const scriptRes = renderPrintAxiomsScript({
        imports: ["Proof.Main"],
        theorems: ["Proof.t0", "Proof.t1"],
        localModules: ["Proof.Main"],
        nonce: "n1234",
      });
      expect(R.isSuccess(scriptRes)).toBe(true);
      if (R.isSuccess(scriptRes))
        expect(scriptRes.success).toContain("AX_META:n1234:");
      expect(
        R.isFailure(
          renderPrintAxiomsScript({
            imports: [],
            theorems: ["Proof.t0"],
            localModules: ["Proof.Main"],
            nonce: "n1",
          })
        )
      ).toBe(true);
      expect(
        R.isFailure(
          renderPrintAxiomsScript({
            imports: ["Proof.Main"],
            theorems: [],
            localModules: ["Proof.Main"],
            nonce: "n1",
          })
        )
      ).toBe(true);
      expect(
        R.isFailure(
          renderPrintAxiomsScript({
            imports: ["Proof.Main"],
            theorems: ["Proof.t0"],
            localModules: [],
            nonce: "n1",
          })
        )
      ).toBe(true);

      const goodPrint = [
        "AX_BEGIN:n1234:0:Proof.t0",
        "AX_META:n1234:0:Proof.t0:theorem:Proof.Main",
        "'Proof.t0' does not depend on any axioms",
        "AX_END:n1234:0",
        "AX_BEGIN:n1234:1:Proof.t1",
        "AX_META:n1234:1:Proof.t1:theorem:Proof.Main",
        "'Proof.t1' depends on axioms: [propext,",
        "  Classical.choice, Quot.sound]",
        "AX_END:n1234:1",
        "AX_DONE:n1234:2",
      ];
      const okParsed = parsePrintAxiomsOutput({
        result: { code: 0, stdout: `${A.join(goodPrint, "\n")}\n`, stderr: "" },
        nonce: "n1234",
        theorems: ["Proof.t0", "Proof.t1"],
        localModules: ["Proof.Main"],
        allowedAxioms: DEFAULT_ALLOWED_AXIOMS,
      });
      expect(R.isSuccess(okParsed)).toBe(true);
      if (R.isSuccess(okParsed)) {
        expect(okParsed.success).toStrictEqual([
          { theorem: "Proof.t0", axioms: [] },
          {
            theorem: "Proof.t1",
            axioms: ["propext", "Classical.choice", "Quot.sound"],
          },
        ]);
      }

      const emptyLocalParsed = parsePrintAxiomsOutput({
        result: { code: 0, stdout: `${A.join(goodPrint, "\n")}\n`, stderr: "" },
        nonce: "n1234",
        theorems: ["Proof.t0", "Proof.t1"],
        localModules: [],
      });
      expect(R.isFailure(emptyLocalParsed)).toBe(true);
      if (R.isFailure(emptyLocalParsed))
        expect(emptyLocalParsed.failure.code).toBe("empty-proof-root");

      const metaCases = [
        {
          label: "non-local-dependency-theorem",
          meta: "AX_META:n1:0:Dep.thm:theorem:Dep.External",
          thm: "Dep.thm",
          code: "non-local-theorem",
        },
        {
          label: "non-local-stdlib-theorem",
          meta: "AX_META:n1:0:Nat.add_comm:theorem:Init.Data.Nat.Basic",
          thm: "Nat.add_comm",
          code: "non-local-theorem",
        },
        {
          label: "local-def-not-a-theorem",
          meta: "AX_META:n1:0:Proof.myDef:non-theorem:Proof.Main",
          thm: "Proof.myDef",
          code: "not-a-theorem",
        },
        {
          label: "missing-declaration",
          meta: "AX_META:n1:0:Proof.missing:missing:",
          thm: "Proof.missing",
          code: "missing-theorem",
        },
        {
          label: "malformed-meta-line",
          meta: "AX_META:n1:0:Proof.t0:theorem",
          thm: "Proof.t0",
          code: "protocol-error",
        },
      ] as const;
      for (const tc of metaCases) {
        const out = `AX_BEGIN:n1:0:${tc.thm}\n${tc.meta}\n'${tc.thm}' does not depend on any axioms\nAX_END:n1:0\nAX_DONE:n1:1\n`;
        const parsed = parsePrintAxiomsOutput({
          result: { code: 0, stdout: out, stderr: "" },
          nonce: "n1",
          theorems: [tc.thm],
          localModules: ["Proof.Main"],
        });
        expect(R.isFailure(parsed), tc.label).toBe(true);
        if (R.isFailure(parsed))
          expect(parsed.failure.code, tc.label).toBe(tc.code);
      }

      const badPrintCases = [
        {
          label: "sorryAx",
          line: "'Proof.t0' depends on axioms: [propext, sorryAx]",
          code: "forbidden-axiom",
        },
        {
          label: "scoped-sorryAx",
          line: "'Proof.t0' depends on axioms: [Pkg.sorryAx]",
          code: "forbidden-axiom",
        },
        {
          label: "ofReduceBool",
          line: "'Proof.t0' depends on axioms: [Lean.ofReduceBool]",
          code: "forbidden-axiom",
        },
        {
          label: "native",
          line: "'Proof.t0' depends on axioms: [Pkg._native.x]",
          code: "forbidden-axiom",
        },
        {
          label: "disallowed-aeneas-axiom",
          line: "'Proof.t0' depends on axioms: [Aeneas.Std.Slice.get_unchecked]",
          code: "disallowed-axiom",
        },
        {
          label: "duplicate-axiom",
          line: "'Proof.t0' depends on axioms: [propext, propext]",
          code: "protocol-error",
        },
        {
          label: "empty-brackets",
          line: "'Proof.t0' depends on axioms: []",
          code: "protocol-error",
        },
      ] as const;
      for (const tc of badPrintCases) {
        const out = `AX_BEGIN:n1:0:Proof.t0\nAX_META:n1:0:Proof.t0:theorem:Proof.Main\n${tc.line}\nAX_END:n1:0\nAX_DONE:n1:1\n`;
        const parsed = parsePrintAxiomsOutput({
          result: { code: 0, stdout: out, stderr: "" },
          nonce: "n1",
          theorems: ["Proof.t0"],
          localModules: ["Proof.Main"],
        });
        expect(R.isFailure(parsed), tc.label).toBe(true);
        if (R.isFailure(parsed))
          expect(parsed.failure.code, tc.label).toBe(tc.code);
      }

      const unknownRes = parsePrintAxiomsOutput({
        result: {
          code: 1,
          stdout: "",
          stderr: "error: unknown constant 'Proof.missing'\n",
        },
        nonce: "n1",
        theorems: ["Proof.missing"],
        localModules: ["Proof.Main"],
      });
      expect(R.isFailure(unknownRes)).toBe(true);
      if (R.isFailure(unknownRes))
        expect(unknownRes.failure.code).toBe("missing-theorem");

      const replayOk = {
        chk: { code: 0, stdout: "replaying KernelVectorRun\n", stderr: "" },
        report: judgeReplay({
          moduleName: "KernelVectorRun",
          fresh: false,
          boundMs: 100,
          durationMs: 1,
          chk: { code: 0, stdout: "replaying KernelVectorRun\n", stderr: "" },
        }),
      };
      const baseVec = [
        {
          leanName: "Spec.f",
          renderedArgs: [],
          renderedExpected: "0",
          returnType: "T",
        },
      ];
      const validOut = "VEC:abc:psVec0\nVEC_DONE:abc:1\n";
      expect(
        kernelVectorFailure({
          nonce: "abc",
          vectors: baseVec,
          audited: { code: 0, stdout: validOut, stderr: "stderr noise" },
          replayed: replayOk,
          compiledDigest: "h",
          checkedDigest: "h",
        })
      ).toContain("stderr");
      expect(
        kernelVectorFailure({
          nonce: "abc",
          vectors: baseVec,
          audited: {
            code: 0,
            stdout: `warning: unused\n${validOut}`,
            stderr: "",
          },
          replayed: replayOk,
          compiledDigest: "h",
          checkedDigest: "h",
        })
      ).toContain("warning");
      expect(
        kernelVectorFailure({
          nonce: "abc",
          vectors: baseVec,
          audited: { code: 0, stdout: `${validOut}\0`, stderr: "" },
          replayed: replayOk,
          compiledDigest: "h",
          checkedDigest: "h",
        })
      ).toContain("NUL");
    })
);

it.effect(
  "evaluateArithDiff and framed parsers classify overflow, underflow, div-by-zero, and ±1 tolerance deterministically",
  () =>
    E.gen(function* () {
      const max64 = maxForWidth(64);
      expect(max64).toBe((1n << 64n) - 1n);
      const vectors = [
        {
          op: "add" as const,
          mode: "sat" as const,
          width: 64 as const,
          a: String(max64),
          b: "1",
        },
        {
          op: "sub" as const,
          mode: "chk" as const,
          width: 64 as const,
          a: "0",
          b: "1",
        },
        {
          op: "div" as const,
          mode: "chk" as const,
          width: 64 as const,
          a: "7",
          b: "0",
        },
        {
          op: "bps_floor" as const,
          mode: "chk" as const,
          width: 64 as const,
          a: "999",
          b: "5000",
        },
      ];
      expect(formatArithDiffRustInput(vectors)).toContain(
        `add sat 64 ${String(max64)} 1`
      );
      expect(
        renderLeanArithDiffScript({
          arithLeanSource: "",
          vectors,
          leanSemantic: "unbounded-nat",
          nonce: "nn",
        })
      ).toContain("DIFF:nn:");

      const ovf = evaluateArithDiff({
        vectors,
        leanRows: [String(max64 + 1n), "0", "0", "500"],
        rustRows: [String(max64), "none", "none", "499"],
        toleranceUnits: 1,
      });
      expect(ovf.ok).toBe(false);
      expect(ovf.overflowDivergences).toBe(1);
      expect(ovf.matchedVectors).toBe(1);
      expect(A.map(ovf.mismatches, (m) => m.kind)).toStrictEqual([
        "overflow-nat-vs-u64",
        "underflow-nat-vs-u64",
        "div-by-zero-mismatch",
      ]);

      const tolVerdict = yield* checkTape({
        seed: 0x664_0002,
        runs: 100,
        gen: (t) => ({
          base: t.int(10, 100_000),
          diff: t.int(-3, 3),
          tol: t.int(0, 1),
        }),
        prop: ({ base, diff, tol }) =>
          E.sync(() => {
            const rep = evaluateArithDiff({
              vectors: [
                {
                  op: "bps_floor",
                  mode: "chk",
                  width: 64,
                  a: String(base),
                  b: "5000",
                },
              ],
              leanRows: [String(base + diff)],
              rustRows: [String(base)],
              toleranceUnits: tol,
            });
            const within = Math.abs(diff) <= tol;
            expect(rep.ok).toBe(within);
            if (!within)
              expect(rep.mismatches[0]?.kind).toBe(
                tol > 0 ? "tolerance-exceeded" : "value-mismatch"
              );
          }),
      });
      expect(tolVerdict._tag).toBe("Passed");

      expect(
        evaluateArithDiff({
          vectors,
          leanRows: ["0", "0", "0", "0"],
          rustRows: ["0", "0", "0", "0"],
          toleranceUnits: 2,
        }).ok
      ).toBe(false);
      expect(
        evaluateArithDiff({
          vectors: [],
          leanRows: [],
          rustRows: [],
        }).ok
      ).toBe(false);

      const twoBitVec = [
        {
          op: "add" as const,
          mode: "sat" as const,
          width: 2 as const,
          a: "1",
          b: "2",
        },
      ];
      const rustOobTol = evaluateArithDiff({
        vectors: twoBitVec,
        leanRows: ["3"],
        rustRows: ["4"],
        toleranceUnits: 1,
      });
      expect(rustOobTol.ok).toBe(false);
      expect(rustOobTol.matchedVectors).toBe(0);
      expect(rustOobTol.overflowDivergences).toBe(1);
      expect(rustOobTol.mismatches[0]).toMatchObject({
        kind: "overflow-nat-vs-u64",
        leanValue: "3",
        rustValue: "4",
        delta: "1",
      });
      const bothOobExact = evaluateArithDiff({
        vectors: twoBitVec,
        leanRows: ["4"],
        rustRows: ["4"],
        toleranceUnits: 0,
      });
      expect(bothOobExact.ok).toBe(false);
      expect(bothOobExact.matchedVectors).toBe(0);
      expect(bothOobExact.overflowDivergences).toBe(1);
      expect(bothOobExact.mismatches[0]).toMatchObject({
        kind: "overflow-nat-vs-u64",
        leanValue: "4",
        rustValue: "4",
        delta: "0",
      });
      const fourBitOob = evaluateArithDiff({
        vectors: [
          {
            op: "add",
            mode: "sat",
            width: 4,
            a: "15",
            b: "0",
          },
        ],
        leanRows: ["15"],
        rustRows: ["16"],
        toleranceUnits: 1,
      });
      expect(fourBitOob.ok).toBe(false);
      expect(fourBitOob.overflowDivergences).toBe(1);
      const u64RustOob = evaluateArithDiff({
        vectors: [
          {
            op: "add",
            mode: "sat",
            width: 64,
            a: String(max64),
            b: "0",
          },
        ],
        leanRows: [String(max64)],
        rustRows: [String(max64 + 1n)],
        toleranceUnits: 1,
      });
      expect(u64RustOob.ok).toBe(false);
      expect(u64RustOob.overflowDivergences).toBe(1);
      const twoBitInRangeTol = evaluateArithDiff({
        vectors: twoBitVec,
        leanRows: ["2"],
        rustRows: ["3"],
        toleranceUnits: 1,
      });
      expect(twoBitInRangeTol.ok).toBe(true);
      expect(twoBitInRangeTol.matchedVectors).toBe(1);

      const libArt = JSON.stringify({
        reason: "compiler-artifact",
        target: { name: "proofseam_core", kind: ["lib"] },
        executable: null,
      });
      const customTripleExe =
        "/repo/rust/target/x86_64-unknown-linux-musl/debug/examples/arith_eval";
      const exArt = JSON.stringify({
        reason: "compiler-artifact",
        target: { name: "arith_eval", kind: ["example"] },
        executable: customTripleExe,
      });
      const finishedOk = JSON.stringify({
        reason: "build-finished",
        success: true,
      });
      const cargoOk = extractCargoExampleExecutable({
        result: {
          code: 0,
          stdout: `${libArt}\n${exArt}\n${finishedOk}\n`,
          stderr: "",
        },
        exampleName: "arith_eval",
      });
      expect(R.isSuccess(cargoOk)).toBe(true);
      if (R.isSuccess(cargoOk)) expect(cargoOk.success).toBe(customTripleExe);

      const badCargoCases = [
        {
          label: "zero-matching-example-artifacts",
          stdout: `${libArt}\n${finishedOk}\n`,
          stderr: "",
        },
        {
          label: "wrong-target-kind-bin",
          stdout: `${JSON.stringify({
            reason: "compiler-artifact",
            target: { name: "arith_eval", kind: ["bin"] },
            executable: customTripleExe,
          })}\n${finishedOk}\n`,
          stderr: "",
        },
        {
          label: "duplicate-matching-example-artifacts",
          stdout: `${exArt}\n${exArt}\n${finishedOk}\n`,
          stderr: "",
        },
        {
          label: "null-executable-on-example",
          stdout: `${JSON.stringify({
            reason: "compiler-artifact",
            target: { name: "arith_eval", kind: ["example"] },
            executable: null,
          })}\n${finishedOk}\n`,
          stderr: "",
        },
        {
          label: "compiler-warning-json-message",
          stdout: `${JSON.stringify({
            reason: "compiler-message",
            message: { level: "warning", rendered: "warning: unused" },
          })}\n${exArt}\n${finishedOk}\n`,
          stderr: "",
        },
        {
          label: "missing-build-finished",
          stdout: `${exArt}\n`,
          stderr: "",
        },
        {
          label: "build-finished-false",
          stdout: `${exArt}\n${JSON.stringify({
            reason: "build-finished",
            success: false,
          })}\n`,
          stderr: "",
        },
        {
          label: "stderr-warning",
          stdout: `${exArt}\n${finishedOk}\n`,
          stderr: "warning: unused profile\n",
        },
        {
          label: "invalid-json-line",
          stdout: `not-json\n${finishedOk}\n`,
          stderr: "",
        },
      ] as const;
      for (const tc of badCargoCases) {
        const res = extractCargoExampleExecutable({
          result: { code: 0, stdout: tc.stdout, stderr: tc.stderr },
          exampleName: "arith_eval",
        });
        expect(R.isFailure(res), tc.label).toBe(true);
      }

      expect(
        R.isSuccess(
          parseRustArithDiffRows({
            result: { code: 0, stdout: "1\nnone\npanic\n", stderr: "" },
            expectedCount: 3,
          })
        )
      ).toBe(true);
      expect(
        R.isFailure(
          parseRustArithDiffRows({
            result: { code: 0, stdout: "1\nbad\n", stderr: "" },
            expectedCount: 2,
          })
        )
      ).toBe(true);
      expect(
        R.isSuccess(
          parseFramedArithDiffRows({
            result: {
              code: 0,
              stdout: "DIFF:xy:0:42\nDIFF_DONE:xy:1\n",
              stderr: "",
            },
            nonce: "xy",
            expectedCount: 1,
          })
        )
      ).toBe(true);
      expect(
        R.isFailure(
          parseFramedArithDiffRows({
            result: {
              code: 0,
              stdout: "warning: oops\nDIFF:xy:0:42\nDIFF_DONE:xy:1\n",
              stderr: "",
            },
            nonce: "xy",
            expectedCount: 1,
          })
        )
      ).toBe(true);
      expect(
        R.isFailure(
          parseFramedArithDiffRows({
            result: {
              code: 0,
              stdout: S.replace("xy", "zz")("DIFF:xy:0:42\nDIFF_DONE:xy:1\n"),
              stderr: "",
            },
            nonce: "xy",
            expectedCount: 1,
          })
        )
      ).toBe(true);
    })
);
