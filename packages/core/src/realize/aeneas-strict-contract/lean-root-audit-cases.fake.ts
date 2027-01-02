import {
  mkdirSync,
  mkdtempSync,
  rmSync,
  symlinkSync,
  writeFileSync,
} from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { expect } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import {
  buildLakeWfailArgs,
  checkLakeWfailOutput,
  DEFAULT_ALLOWED_AXIOMS,
  judgeReplay,
  kernelVectorFailure,
  parsePrintAxiomsOutput,
  renderPrintAxiomsScript,
  scanLeanRootZeroSorry,
  scanLeanSourceStrict,
} from "@proofseam/core/realize";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as R from "effect/Result";

export const testLeanRootAuditStrict = () =>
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
      symlinkSync(join(realRoot, "Ok.lean"), join(innerSymRoot, "Linked.lean"));
      const innerSymRes = scanLeanRootZeroSorry(innerSymRoot);
      expect(R.isFailure(innerSymRes)).toBe(true);
      if (R.isFailure(innerSymRes))
        expect(innerSymRes.failure.code).toBe("symlink-rejected");
      const badUtf8 = join(realRoot, "BadUtf8.lean");
      writeFileSync(badUtf8, Buffer.from([0xff, 0xfe, 0xfd]));
      const utfRes = scanLeanRootZeroSorry(realRoot);
      expect(R.isFailure(utfRes)).toBe(true);
      if (R.isFailure(utfRes)) expect(utfRes.failure.code).toBe("invalid-utf8");
    } finally {
      rmSync(tmp, { recursive: true, force: true });
    }

    const wfailOk = buildLakeWfailArgs(["Proof.Main"]);
    expect(R.isSuccess(wfailOk)).toBe(true);
    if (R.isSuccess(wfailOk))
      expect(wfailOk.success).toStrictEqual(["--wfail", "build", "Proof.Main"]);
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
  });
