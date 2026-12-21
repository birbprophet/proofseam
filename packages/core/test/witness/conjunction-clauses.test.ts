import { assert, describe, it } from "@effect/vitest";
import * as W from "@proofseam/core/witness";
import * as A from "effect/Array";
import * as E from "effect/Effect";
import * as S from "effect/Schema";

import { F_INC, H } from "./helpers.ts";

const { diff, eq, finding, reportFixture, rows } = H;
const thm = (body: string) =>
  `${F_INC}theorem conj (x : Nat) (h : x ≥ 10) : ${body} := by unfold f; omega\n`;
const cl = (r: W.WitnessReport) => finding(r, "conj")?.clauses ?? [];
const dirs = (r: W.WitnessReport) =>
  A.join(
    A.map(cl(r), (c) => `${c.index}:${c.direction}`),
    ","
  );
const bf = {
  declKind: "theorem" as const,
  kind: "SILENT_WEAKENING" as const,
  direction: "weaker" as const,
  coveringTheorems: [],
  unfoldedDeps: [],
  detail: "head weaker than base",
  unmentioned: false,
};
const pre =
  "def p : Nat → Prop\n  | 0 => True\n  | n + 1 => p n\ndef q : Nat → Prop\n  | 0 => True\n  | n + 1 => q n\ntheorem p_all (x : Nat) : p x := by induction x with | zero => trivial | succ n ih => exact ih\ntheorem q_all (x : Nat) : q x := by induction x with | zero => trivial | succ n ih => exact ih\n";
const dec = S.decodeSync(S.fromJsonString(W.WitnessReport));
const jDec = (fs: ReadonlyArray<W.DeclFinding>) =>
  dec(JSON.stringify(reportFixture(fs)));
const cases = rows(
  [
    "repro || theorem conj (x : Nat) (h : x ≥ 10) : x ≥ 5 ∧ x ≥ 0 := by omega\n || theorem conj (x : Nat) (h : x ≥ 10) : x ≥ 3 ∧ x ≥ 0 := by omega\n || SILENT_WEAKENING/true/weaker ||  || no3",
    `weak || ${thm("f x ≥ x ∧ f x ≥ 11 ∧ f x ≥ 1")} || ${thm("f x ≥ x ∧ f x ≥ 10 ∧ f x ≥ 1")} || SILENT_WEAKENING/true/weaker || 0:equivalent,1:weaker,2:equivalent || eq10`,
    "reorder || theorem conj (x : Nat) (h : x ≥ 10) : x ≥ 5 ∧ x ≥ 0 := by omega\n || theorem conj (x : Nat) (h : x ≥ 10) : x ≥ 0 ∧ x ≥ 5 := by omega\n || REFACTOR_ONLY/false/equivalent || 0:equivalent,1:equivalent || ",
    `strong || ${thm("f x ≥ x ∧ f x ≥ 10 ∧ f x ≥ 1")} || ${thm("f x ≥ x ∧ f x ≥ 11 ∧ f x ≥ 1")} || SPEC_CHANGED/false/stronger || 0:equivalent,1:stronger,2:equivalent || noW1`,
    `equiv || ${thm("f x ≥ x ∧ f x = x + 1")} || ${thm("x ≤ f x ∧ f x = x + 1")} || REFACTOR_ONLY/false/equivalent || 0:equivalent,1:equivalent || `,
    "pad || theorem conj (x : Nat) : x + 1 ≥ 1 ∧ x + 1 ≥ 0 := by omega\n || theorem conj (x : Nat) : x + 1 ≥ 1 ∧ x + 1 ≥ 0 ∧ x + 1 = x + 1 := by omega\n || REFACTOR_ONLY/false/equivalent || 0:equivalent,1:equivalent,2:equivalent || baseT",
    `incomp || ${pre}theorem conj (x : Nat) : x = x ∧ p x := by constructor; rfl; exact p_all x\n || ${pre}theorem conj (x : Nat) : x = x ∧ q x := by constructor; rfl; exact q_all x\n || SPEC_CHANGED/true/incomparable || 0:equivalent,1:incomparable || `,
  ],
  " || "
);

describe("@proofseam/core/witness conjunction clause verdicts", () => {
  it("decodes and renders optional per-clause findings backward-compatibly", () => {
    const c0 = {
      index: 0,
      direction: "equivalent" as const,
      base: "f x ≥ x",
      head: "f x ≥ x",
    };
    const c1 = {
      index: 1,
      direction: "weaker" as const,
      base: "f x ≥ 8",
      head: "f x ≥ 7",
      witness: { input: "x = 8", baseOutcome: "false", headOutcome: "true" },
    };
    const r = jDec([{ ...bf, name: "conj", clauses: [c0, c1] }]);
    eq(`${dirs(r)}/${cl(r)[1]?.witness?.input}`, "0:equivalent,1:weaker/x = 8");
    const md = W.renderPrReport(r);
    assert.include(md, "clauses: [0] equivalent, [1] weaker");
    assert.include(md, "`x = 8`: base=`false`, head=`true`");
    assert.isUndefined(
      finding(jDec([{ ...bf, name: "plain" }]), "plain")?.clauses
    );
    assert.isTrue(
      S.is(W.ClauseVerdict)({
        index: 0,
        direction: "incomparable",
        base: "True",
        head: "True",
      })
    );
  });

  it.live("verifies all per-clause conjunction invariants", () =>
    E.forEach(
      cases,
      ([lbl, b, h, exp, expD, chk]) =>
        E.gen(function* () {
          const r = yield* diff(b ?? "", h ?? "");
          const w = finding(r, "conj");
          eq(`${r.verdict}/${r.blocking}/${w?.direction}`, exp, lbl);
          if (r.verdict === "REFACTOR_ONLY" || r.verdict === "SPEC_CHANGED")
            eq(w?.kind, r.verdict);
          if (expD) eq(dirs(r), expD, lbl);
          if (chk === "no3")
            assert.isFalse(A.some(cl(r), (c) => c.witness?.input === "x = 3"));
          if (chk === "eq10")
            assert.isTrue(
              cl(r)[1]?.witness === undefined ||
                cl(r)[1]?.witness?.input === "x = 10"
            );
          if (chk === "noW1") assert.isUndefined(cl(r)[1]?.witness);
          if (chk === "baseT") eq(cl(r)[2]?.base, "True");
        }),
      { concurrency: 2 }
    )
  );
});
