import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { assert, describe, it } from "@effect/vitest";
import * as W from "@proofseam/witness";
import { runCli } from "@proofseam/witness/cli";
import * as A from "effect/Array";
import * as E from "effect/Effect";

import * as T from "./helpers.ts";

const CFG = 'name = "mypkg"\n[[lean_lib]]\nname = "MyPkg"\n';
const eq = assert.strictEqual;
type R = W.WitnessReport;
const sd = (r: R, n: string) =>
  `${T.sum(r)}/${T.F.finding(r, n)?.direction ?? ""}`;
const diff = (baseSource: string, headSource: string) =>
  W.diffLeanSpecs({ baseSource, headSource });
const B0 = "def keep : Nat := 1\n";
const PUBD = "def step (x : Nat) : Nat := x + 1\n";
const THM = "theorem step_ok (x : Nat) : step x > x := by unfold step; omega\n";
describe("Issue #116 live Lean regressions", () => {
  it.live("filters auxiliaries and separates cascades cleanly", () =>
    E.gen(function* () {
      const ind = "inductive Color where | red | green | blue (n : Nat)\n";
      const b = `${ind}def score : Color → Nat | .red => 0 | .green => 1 | .blue n => n + 1\ntheorem score_ok (x : Nat) : score (.blue x) = x + 1 := by simp [score]\n`;
      const rf = `${ind}def score (c : Color) : Nat := match c with | .blue n => 1 + n | .green => 1 | .red => 0\ntheorem score_ok (x : Nat) : score (.blue x) = x + 1 := by simp [score]; omega\n`;
      const wk = `${ind}def score : Color → Nat | .red => 0 | .green => 1 | .blue n => n + 1\ntheorem score_ok (x : Nat) : score (.blue x) ≥ 1 := by simp [score]\n`;
      const c = (n: number) =>
        `def lim : Nat := ${String(n)}\ndef clamp (x : Nat) : Nat := max x lim\ntheorem clamp_ge (x : Nat) : clamp x ≥ lim := by unfold clamp; omega\n`;
      const p = (e: string, u: string) =>
        `def h (x : Nat) : Nat := ${e}\ndef poly {α : Type ${u}} (a : α) (n : Nat) : α × Nat := (a, h n)\n`;
      const [rR, rW, rC, rP] = yield* E.all(
        [
          diff(b, rf),
          diff(b, wk),
          diff(c(7), c(1)),
          diff(p("x + x", "u"), p("2 * x", "v")),
        ] as const,
        { concurrency: 2 }
      );
      const o = (n: string) => T.F.finding(rC, n)?.origin ?? "";
      assert.isFalse(A.some(rR.findings, (f) => W.isCompilerAuxName(f.name)));
      eq(T.sum(rR), "REFACTOR_ONLY/false");
      eq(sd(rW, "score_ok"), "SILENT_WEAKENING/true/weaker");
      eq(
        `${o("lim")}/${o("clamp")}/${o("clamp_ge")}`,
        "direct/propagated/propagated"
      );
      assert.include(T.F.finding(rC, "clamp_ge")?.causedBy ?? [], "lim");
      assert.include(W.renderPrReport(rC), "#### Propagated Drift");
      eq(T.sum(rP), "REFACTOR_ONLY/false");
    })
  );
  it.live("handles def lifecycle, visibility, generalization", () =>
    E.gen(function* () {
      const [priv, pub] = [`private ${PUBD}private ${THM}`, `${PUBD}${THM}`];
      const mono =
        "theorem rev_len (xs : List Nat) : xs.reverse.length = xs.length := List.length_reverse\n";
      const poly =
        "theorem rev_len (α : Type) (xs : List α) : xs.reverse.length = xs.length := List.length_reverse\n";
      const es = [
        diff(B0, `${B0}def extra : Nat := 9\n`),
        diff(`${B0}def gone : Nat := 9\n`, B0),
        diff(priv, pub),
        diff(mono, poly),
        diff(poly, mono),
      ] as const;
      const [rA, rD, rV, rG, rI] = yield* E.all(es, { concurrency: 2 });
      const ren = A.some(rV.findings, (f) => f.renamedTo === "step_ok");
      assert.strictEqual(sd(rA, "extra"), "REFACTOR_ONLY/false/added");
      eq(
        `${String(rD.blocking)}/${T.F.finding(rD, "gone")?.direction}`,
        "true/removed"
      );
      eq(`${T.sum(rV)}/${String(ren)}`, "REFACTOR_ONLY/false/true");
      eq(sd(rG, "rev_len"), "SPEC_CHANGED/false/stronger");
      eq(sd(rI, "rev_len"), "SILENT_WEAKENING/true/weaker");
    })
  );
  it.live("catches authored aux names and public-to-private moves", () =>
    E.gen(function* () {
      const jobs = [
        diff(`${PUBD}${THM}`, `${PUBD}private ${THM}`),
        diff(`${B0}theorem f.inj : 1 = 1 := rfl\n`, B0),
        diff(B0, `${B0}axiom cfg.inj : False\n`),
        diff(B0, `${B0}axiom cfg.match_1 : False\n`),
      ] as const;
      const [rH, rF, rX1, rX2] = yield* E.all(jobs, { concurrency: 2 });
      assert.strictEqual(sd(rH, "step_ok"), "SILENT_WEAKENING/true/removed");
      eq(sd(rF, "f.inj"), "SILENT_WEAKENING/true/removed");
      eq(sd(rX1, "cfg.inj"), "SILENT_WEAKENING/true/weaker");
      eq(sd(rX2, "cfg.match_1"), "SILENT_WEAKENING/true/weaker");
    })
  );
  it.live("scopes multi-file Lake runs by --spec-root", () =>
    E.gen(function* () {
      const dir = fs.mkdtempSync(join(tmpdir(), "psw116-"));
      try {
        const [bD, hB, hC] = [join(dir, "b"), join(dir, "hb"), join(dir, "hc")];
        const spec =
          "import MyPkg.Core\nnamespace MyPkg.Spec\ndef clamp (x : Nat) : Nat := max x MyPkg.Core.lim\ntheorem ok (x : Nat) : clamp x ≥ MyPkg.Core.lim := by unfold clamp; omega\nend MyPkg.Spec\n";
        const wr = (d: string, lim: number, bench: number, unc: number) => {
          const core = `namespace MyPkg.Core\ndef lim : Nat := ${String(lim)}\ndef unc : Nat := ${String(unc)}\nend MyPkg.Core\n`;
          const bn = `import MyPkg.Core\nnamespace MyPkg.Bench\ndef run : Nat := ${String(bench)}\nend MyPkg.Bench\n`;
          T.F.writeLakeProject(d, CFG, [
            ["MyPkg/Core.lean", core],
            ["MyPkg/Spec/Safety.lean", spec],
            ["MyPkg/Bench.lean", bn],
          ]);
        };
        wr(bD, 7, 1, 1);
        wr(hB, 7, 99, 1);
        wr(hC, 1, 1, 2);
        const fl = ["--project", hB, "--spec-root=MyPkg.Spec", "--gate"];
        const r = { basePath: bD, headPath: hC, projectDir: hC };
        const [cOk, rC] = yield* E.all(
          [
            runCli([bD, hB, ...fl]),
            W.diffLeanSpecs({ ...r, specRoots: ["MyPkg.Spec"] }),
          ],
          { concurrency: 2 }
        );
        const s0 = `${String(cOk.exitCode)}/${cOk.report ? T.sum(cOk.report) : ""}`;
        eq(s0, "0/REFACTOR_ONLY/false");
        eq(T.sum(rC), "SILENT_WEAKENING/true");
        eq(T.F.finding(rC, "MyPkg.Spec.ok")?.kind, "SILENT_WEAKENING");
        assert.isUndefined(T.F.finding(rC, "MyPkg.Core.unc"));
      } finally {
        fs.rmSync(dir, { recursive: true, force: true });
      }
    })
  );
  it.live("keeps namespace-scoped Lake modules under --spec-root", () =>
    T.F.withLakePair("psw116-", CFG, (bD, hD) =>
      E.gen(function* () {
        const ns = (t: string) =>
          `namespace Spec\ndef total : Nat → Nat | 0 => 0 | n + 1 => total n + (n + 1)\ntheorem bound (n : Nat) : ${t}\nend Spec\n`;
        const bnd =
          "total n ≥ n := by induction n with | zero => exact Nat.zero_le _ | succ k ih => show total k + (k + 1) ≥ k + 1; omega";
        for (const [d, t] of [
          [bD, bnd],
          [hD, "True := trivial"],
        ] as const)
          T.F.writeTree(d, [["Lib/Proofs.lean", ns(t)]]);
        const r0 = { basePath: bD, headPath: hD, projectDir: hD };
        const r = yield* W.diffLeanSpecs({ ...r0, specRoots: ["Spec"] });
        assert.strictEqual(T.sum(r), "SILENT_WEAKENING/true");
        eq(T.F.finding(r, "Spec.bound")?.kind, "SILENT_WEAKENING");
      })
    )
  );
});
