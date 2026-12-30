import { spawnSync } from "node:child_process";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { homedir, tmpdir } from "node:os";
import { join } from "node:path";
import { fileURLToPath } from "node:url";

import { expect, it } from "@effect/vitest";
import * as A from "effect/Array";
import * as S from "effect/String";

import { buildStatementInspectorSource } from "../verifier/statement-inspect.ts";
import { isForbiddenKernelAxiom } from "../verifier/verdict-axioms.ts";
import {
  expectedScript,
  isForbiddenCrateAxiom,
  kernelVectorAuditScript,
  kernelVectorModule,
  parseCrateAuditOutput,
  parseExpNorms,
  renderCrateAuditScript,
  STRICT_LEAN_FLAGS,
} from "./rust-crate-lean.ts";

const leanBin = join(
  process.env["ELAN_HOME"] ?? join(homedir(), ".elan"),
  "bin",
  "lean"
);
const root = fileURLToPath(new URL("../../../../lean/", import.meta.url));
const run = (
  cwd: string,
  input: string,
  args: ReadonlyArray<string> = ["--stdin"]
) => {
  const res = spawnSync(leanBin, [...STRICT_LEAN_FLAGS, ...args], {
    cwd,
    input,
    encoding: "utf8",
    env: {
      ...process.env,
      LEAN_PATH: cwd,
      ELAN_TOOLCHAIN: S.trim(
        readFileSync(join(root, "lean-toolchain"), "utf8")
      ),
    },
  });
  expect(res.status, res.stdout + res.stderr).toBe(0);
  return res.stdout;
};

it("classifies Lean name components consistently across the three axiom checks", () => {
  const cases = [
    ["sorryAx", true],
    ["Pkg.sorryAx", true],
    ["standard_denies_sorryAx", false],
    ["Pkg.notsorryAx", false],
    ["«a.sorryAx»", false],
    ["«a.b».sorryAx", true],
    ["_native", true],
    ["Pkg._native.foo", true],
    ["Pkg._nativeX", false],
    ["Lean.ofReduceBool", true],
    ["Lean.ofReduceNat", true],
    ["Lean.trustCompiler", true],
  ] as const;
  for (const prefix of ["", "Pkg.", "α.", "«a.b».", "_private.M.0."]) {
    for (const [component] of cases) {
      for (const suffix of ["", ".child", "_extra", ".sorryAx", "._native.x"]) {
        const name = `${prefix}${component}${suffix}`;
        expect(isForbiddenCrateAxiom(name), name).toBe(
          isForbiddenKernelAxiom(name)
        );
      }
    }
  }
  const probes = A.map(cases, ([name]) => `#eval isForbiddenAx \`${name}`);
  const result = run(
    root,
    `${buildStatementInspectorSource([])}
axiom Pkg.sorryAx : True
${A.join(probes, "\n")}
`
  );
  expect(S.split("\n")(S.trim(result))).toStrictEqual(
    A.map(cases, ([, forbidden]) => String(forbidden))
  );
  for (const [name, forbidden] of cases) {
    expect(isForbiddenKernelAxiom(name), name).toBe(forbidden);
    expect(isForbiddenCrateAxiom(name), name).toBe(forbidden);
  }
}, 45000);

it("accepts compiled Lean audits and refuses corrupted reports", () => {
  const cwd = mkdtempSync(join(tmpdir(), "crate-audit-"));
  const compile = (name: string, source: string) => {
    writeFileSync(join(cwd, `${name}.lean`), source);
    run(cwd, "", ["-o", `${name}.olean`, `${name}.lean`]);
  };
  try {
    const nonce = "abcd";
    const theoremName = "verified";
    const allowedAxioms = ["propext", "Classical.choice", "Quot.sound"];
    const imports = ["Extracted"];
    const statement =
      '((demo.f 1 = 1) ∧ demo.msg = "warning: low battery") = True';
    compile(
      "Extracted",
      'def demo.f (n : Nat) := n\ndef demo.msg : String := "warning: low battery"\n'
    );
    compile(
      "Proof",
      `import Extracted\ntheorem ${theoremName} : ${statement} := propext (iff_true_intro ⟨rfl, rfl⟩)\n`
    );
    const vectors = [
      {
        leanName: "demo.f",
        renderedArgs: ["1"],
        renderedExpected: "1",
        returnType: "Nat",
      },
    ];
    compile("KernelVectorRun", kernelVectorModule({ imports, vectors }));
    const markers = run(
      cwd,
      kernelVectorAuditScript({ nonce, imports, vectors, allowedAxioms })
    );
    expect(S.trim(markers)).toBe("VEC:abcd:psVec0\nVEC_DONE:abcd:1");
    const exp = run(
      cwd,
      expectedScript({ nonce, imports, statements: [statement, "True"] })
    );
    const expected = (stdout: string, stderr = "") =>
      parseExpNorms({ nonce, count: 1, result: { code: 0, stdout, stderr } });
    const norms = expected(exp);
    expect(norms?.get("1")).toBeTruthy();
    expect(expected(S.replaceAll("\n", "\r\n")(exp))).toEqual(norms);
    const [first, second, done] = S.split("\n")(exp);
    const warning = run(
      cwd,
      "set_option warningAsError false\ndef noisy (unused : Nat) : Nat := 0\n"
    );
    expect(warning).toContain("warning:");
    const diagnostics = [
      warning,
      "warning: unexpected\n",
      "\u001b[33mwarning:\u001b[0m unexpected\n",
    ];
    for (const bad of [
      "junk\n" + exp,
      exp + "trailing\n",
      exp + "\n",
      exp + "\0",
      S.slice(0, -1)(exp),
      S.replace("EXP_DONE:abcd", "EXP_DONE:abcdX")(exp),
      S.replace("EXP:abcd:0:", "EXP:other:0:")(exp),
      S.replace("EXP:abcd:1:", "EXP:abcd:0:")(exp),
      S.replace("EXP:abcd:0:", "EXP:abcd:0:\0")(exp),
      `${second ?? ""}\n${first}\n${done ?? ""}\n`,
      `${done ?? ""}\n${first}\n${second ?? ""}\n`,
      `${first}\n${second ?? ""}\n`,
      `EXP:abcd:0:EXP_DONE:abcd\n${second ?? ""}\n`,
      `EXP:abcd:0:\n${second ?? ""}\n${done ?? ""}\n`,
      ...A.map(diagnostics, (line) => line + exp),
    ])
      expect(expected(bad)).toBeUndefined();
    expect(norms?.get("0")).toBeTruthy();
    const output = run(
      cwd,
      renderCrateAuditScript({
        nonce,
        theoremName,
        allowedAxioms,
        generatedModules: imports,
        crateNorm: "demo",
        aeneasModuleName: "Extracted",
        proofModuleName: "Proof",
      })
    );
    expect(output).toContain('"warning: low battery"');
    const parse = (stdout: string, stderr = "") =>
      parseCrateAuditOutput({
        nonce,
        theoremName,
        allowedAxioms,
        result: { code: 0, stdout, stderr },
      });
    expect(parse(output)).toStrictEqual({ _tag: "Ok", norm: norms?.get("0") });
    expect(parse(S.replace("AX:abcd:propext", "AX:abcd:")(output))._tag).toBe(
      "Ok"
    );
    for (const diagnostic of diagnostics) {
      expect(parse(diagnostic + output)._tag).toBe("Err");
      expect(parse(output, diagnostic)._tag).toBe("Err");
      expect(expected(exp, diagnostic)).toBeUndefined();
    }
    const ax = "AX:abcd:propext\n";
    expect(output).toContain(ax);
    for (const [bad, reason] of [
      [S.replace(ax, "")(output), "expected 5 lines"],
      [output + "extra\n", "expected 5 lines"],
      [S.replace(ax, ax + ax)(output), "expected 5 lines"],
      [S.slice(0, -1)(output), "truncated"],
      [S.replace(ax, "AX:abcd:propext,propext\n")(output), "duplicate axiom"],
      [S.replace(ax, "AX:abcd:Pkg.sorryAx\n")(output), "forbidden axiom"],
      [S.replace(ax, "AX:abcd:Pkg.notsorryAx\n")(output), "unexpected axiom"],
      [S.replace(ax, "AX:abcd:,\n")(output), "unreadable axiom"],
      [S.replace(ax, "AX:wrong:propext\n")(output), "out-of-order"],
      [S.replace("verified", "other")(output), "theorem mismatch"],
      [S.replace("DONE:abcd", "DONE:abcdX")(output), "invalid DONE"],
      [output + "warning: unexpected\n", "warning"],
    ] as const) {
      const verdict = parse(bad);
      expect(verdict._tag).toBe("Err");
      expect(verdict._tag === "Err" ? verdict.reason : "").toContain(reason);
    }
  } finally {
    rmSync(cwd, { recursive: true, force: true });
  }
}, 60000);
