import { afterAll, assert, beforeAll, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { cleanupVerifierHarness, okVal, vh } from "./verifier-harness.ts";

const { auditTemp, eq, failRe, one, verifyTemp } = vh;

beforeAll(() => Effect.asVoid(one("w", "def w := sorry\n")));
afterAll(cleanupVerifierHarness);

describe.concurrent("non-vacuity enforcement end-to-end", () => {
  const vacCases: ReadonlyArray<readonly [string, string]> = [
    ["v_false", "theorem t (h : False) : 1 = 2 := h.elim\n"],
    ["v_false_imp", "theorem t : False → 1 = 2 := fun h => h.elim\n"],
    ["v_lt", "theorem t (x : Nat) (h : x < x) : x = 0 := by omega\n"],
    [
      "v_eq",
      "theorem t (x : Nat) (h1 : x = 0) (h2 : x = 1) : x = 2 := by omega\n",
    ],
    ["v_and", "theorem t (_h : True ∧ False) : 1 = 1 := rfl\n"],
    ["v_or", "theorem t (_h : 1 = 2 ∨ False) : 1 = 1 := rfl\n"],
    ["v_not_true", "theorem t (_h : ¬ True) : 1 = 1 := rfl\n"],
    [
      "v_p_not_p",
      "theorem t (P : Prop) (h1 : P) (h2 : ¬ P) : 1 = 2 := (h2 h1).elim\n",
    ],
    [
      "v_bool",
      "theorem t (b : Bool) (h1 : b = true) (h2 : b = false) : 1 = 2 := by rw [h1] at h2; cases h2\n",
    ],
    [
      "v_def",
      "def bad (x : Nat) : Prop := x < x\ntheorem t (x : Nat) (_h : bad x) : True := trivial\n",
    ],
    ["v_empty", "theorem t (_h : Empty) : True := trivial\n"],
    [
      "v_subtype",
      "theorem t (x : { n : Nat // n < 0 }) : 1 = 2 := absurd x.2 (Nat.not_lt_zero _)\n",
    ],
    ["v_fin0", "theorem t (x : Fin 0) : 1 = 2 := x.elim0\n"],
    [
      "v_fin_eq",
      "theorem t (n : Nat) (h : n = 0) (x : Fin n) : 1 = 2 := by subst h; exact x.elim0\n",
    ],
    ["v_pempty", "theorem t (x : PEmpty) : 1 = 2 := nomatch x\n"],
    ["v_plift", "theorem t (x : PLift False) : 1 = 2 := x.down.elim\n"],
    ["v_ulift", "theorem t (x : ULift.{1} PEmpty) : 1 = 2 := nomatch x.down\n"],
    [
      "v_struct",
      "structure BadStruct where\n  n : Nat\n  h : n < 0\ntheorem t (s : BadStruct) : 1 = 2 := absurd s.h (Nat.not_lt_zero _)\n",
    ],
    [
      "v_allbad",
      "inductive AllBad\n  | a (x : Fin 0)\n  | b (h : False)\ntheorem t (x : AllBad) : 1 = 2 := by cases x with | a f => exact f.elim0 | b h => exact h.elim\n",
    ],
    [
      "v_alias",
      "def AliasEmpty := { n : Nat // n < 0 }\ntheorem t (x : AliasEmpty) : 1 = 2 := absurd x.2 (Nat.not_lt_zero _)\n",
    ],
    ["v_prod_empty", "theorem t (x : Nat × Empty) : 1 = 2 := x.2.elim\n"],
    [
      "v_v5",
      "inductive V5\n  | a (h : False)\n  | b (h : False)\n  | c (h : False)\n  | d (h : False)\n  | e (h : False)\ntheorem t (x : V5) : 1 = 2 := by cases x <;> contradiction\n",
    ],
    ["v_fn_empty", "theorem t (f : Nat → Empty) : 1 = 2 := (f 0).elim\n"],
    [
      "v_struct_fn_empty",
      "structure S where\n  f : Nat → Empty\ntheorem t (s : S) : 1 = 2 := (s.f 0).elim\n",
    ],
    [
      "v_deep_empty",
      "theorem t (x : Nat × (Nat × (Nat × (Nat × (Nat × (Nat × Empty)))))) : 1 = 2 := x.2.2.2.2.2.2.elim\n",
    ],
    [
      "v_quot_empty",
      "theorem t (x : Quot (fun (_ _ : Empty) => True)) : 1 = 2 := Quot.ind (β := fun _ => 1 = 2) (fun e => e.elim) x\n",
    ],
  ];
  for (const [name, src] of vacCases) {
    it.live(`refuses vacuous theorem ${name}`, () =>
      Effect.map(verifyTemp(name, [[`ps/${name}.lean`, src]]), (res) =>
        failRe(res, /vacuous theorem/i, "vacuous-theorem")
      )
    );
  }
  it.live("downgrades vacuous claims to inconclusive in auditModule", () =>
    Effect.map(
      auditTemp("v_diag", [
        ["ps/v_diag.lean", "theorem t (h : False) : 1 = 2 := h.elim\n"],
      ]),
      (res) => {
        const diagVac = okVal(res);
        assert.include(diagVac.vacuousTheorems, "t");
        eq(diagVac.receipt.claims[0]?.status, "inconclusive");
        assert.isFalse(C.receiptDischargesAll(diagVac.receipt));
      }
    )
  );
  it.live(
    "accepts matching _nonvacuous witnesses under require-witness mode",
    () =>
      Effect.map(
        verifyTemp(
          "v_wit",
          [
            [
              "ps/v_wit.lean",
              "theorem ok (x : Nat) (h : x > 0) : x ≥ 1 := h\ntheorem ok_nonvacuous : ∃ x : Nat, x > 0 := ⟨1, Nat.zero_lt_one⟩\ntheorem subOk (x : { n : Nat // n > 0 }) : x.val ≥ 1 := x.2\ntheorem subOk_nonvacuous : Nonempty { n : Nat // n > 0 } := ⟨⟨1, Nat.zero_lt_one⟩⟩\ntheorem finOk (x : Fin 1) : x.val = 0 := by omega\ntheorem finOk_nonvacuous : Nonempty (Fin 1) := ⟨0⟩\n",
            ],
          ],
          { ov: { nonVacuityMode: "require-witness" } }
        ),
        (wRes) => {
          const witnessed = okVal(wRes);
          for (const [name, wName] of [
            ["ok", "ok_nonvacuous"],
            ["subOk", "subOk_nonvacuous"],
          ] as const) {
            const vac = Arr.findFirst(
              witnessed.vacuity ?? [],
              (v) => v.name === name
            );
            assert.isTrue(
              vac._tag === "Some" && vac.value.status === "witnessed"
            );
            assert.isTrue(
              vac._tag === "Some" && vac.value.witnessTheorem === wName
            );
          }
          const finVac = Arr.findFirst(
            witnessed.vacuity ?? [],
            (v) => v.name === "finOk"
          );
          assert.isTrue(
            finVac._tag === "Some" && finVac.value.status === "unconditioned"
          );
        }
      )
  );
  const reqWCases: ReadonlyArray<readonly [string, string, RegExp]> = [
    [
      "v_unwit",
      "theorem nl (n : Nat) (_h : n * n % 4 = 3) : True := trivial\n",
      /missing non-vacuity witness/i,
    ],
    [
      "v_unwit_sub",
      "theorem nlSub (_x : { n : Nat // n * n % 4 = 3 }) : True := trivial\n",
      /missing non-vacuity witness/i,
    ],
    [
      "v_spoof_wit",
      "theorem ok (x : Nat) (h : x > 0) : x ≥ 1 := h\ntheorem ok_nonvacuous : True := trivial\n",
      /missing non-vacuity witness/i,
    ],
    [
      "v_rw_sub",
      "theorem t (x : { n : Nat // n < 0 }) : 1 = 2 := absurd x.2 (Nat.not_lt_zero _)\n",
      /vacuous theorem/i,
    ],
    [
      "v_rw_fin",
      "theorem t (x : Fin 0) : 1 = 2 := x.elim0\n",
      /vacuous theorem/i,
    ],
    [
      "v_rw_pe",
      "theorem t (x : PEmpty) : 1 = 2 := nomatch x\n",
      /vacuous theorem/i,
    ],
    [
      "v_rw_v5",
      "inductive V5\n  | a (h : False)\n  | b (h : False)\n  | c (h : False)\n  | d (h : False)\n  | e (h : False)\ntheorem t (x : V5) : 1 = 2 := by cases x <;> contradiction\n",
      /vacuous theorem/i,
    ],
    [
      "v_rw_fn",
      "theorem t (f : Nat → Empty) : 1 = 2 := (f 0).elim\n",
      /vacuous theorem/i,
    ],
    [
      "v_rw_s_fn",
      "structure S where\n  f : Nat → Empty\ntheorem t (s : S) : 1 = 2 := (s.f 0).elim\n",
      /vacuous theorem/i,
    ],
    [
      "v_rw_loop",
      "inductive Loop | mk : Loop → Loop\ntheorem t (x : Loop) : 1 = 2 := by induction x; assumption\n",
      /missing non-vacuity witness/i,
    ],
    [
      "v_rw_deep",
      "theorem t (x : Nat × (Nat × (Nat × (Nat × (Nat × (Nat × Empty)))))) : 1 = 2 := x.2.2.2.2.2.2.elim\n",
      /vacuous theorem/i,
    ],
    [
      "v_rw_quot",
      "theorem t (x : Quot (fun (_ _ : Empty) => True)) : 1 = 2 := Quot.ind (β := fun _ => 1 = 2) (fun e => e.elim) x\n",
      /vacuous theorem/i,
    ],
  ];
  it.live("labels Loop as conditioned unwitnessed in default mode", () =>
    Effect.map(
      auditTemp("v_loop_diag", [
        [
          "ps/v_loop_diag.lean",
          "inductive Loop | mk : Loop → Loop\ntheorem t (x : Loop) : 1 = 2 := by induction x; assumption\n",
        ],
      ]),
      (res) => {
        const r = okVal(res);
        const v = Arr.findFirst(r.vacuity, (x) => x.name === "t");
        assert.isTrue(
          v._tag === "Some" &&
            v.value.hypothesisCount === 1 &&
            v.value.status === "unwitnessed"
        );
      }
    )
  );
  const fastPosCases: ReadonlyArray<readonly [string, string, string]> = [
    [
      "f_std",
      "theorem t (_a : Array Nat) (_s : String) (_l : List (Nat × String)) (_o : Option Nat) (_f : Nat → Nat) (_b : Bool) (_i : Int) (_c : Char) (_g : Empty → Nat) (_x : Fin 3) : True := trivial\n",
      "unconditioned",
    ],
    [
      "f_or4",
      "theorem t (a b c d : Nat) (h1 : a = 0 ∨ a = 1) (h2 : b = 0 ∨ b = 1) (h3 : c = 0 ∨ c = 1) (h4 : d = 0 ∨ d = 1) : a + b + c + d ≤ 4 := by omega\n",
      "unwitnessed",
    ],
    [
      "f_struct8",
      "theorem t (p1 p2 p3 p4 : Nat × Nat) (_p5 _p6 _p7 _p8 : Nat × Nat) (_s1 _s2 _s3 _s4 : String) (h1 : p1.1 < p2.1) (h2 : p3.1 < p4.1) : p1.1 + p3.1 < p2.1 + p4.1 := by omega\n",
      "unwitnessed",
    ],
  ];
  for (const [name, src, expectedStatus] of fastPosCases) {
    it.live(`audits ${name} promptly in default mode`, () =>
      Effect.map(
        auditTemp(name, [[`ps/${name}.lean`, src]], { timeoutMs: 15_000 }),
        (res) => {
          const r = okVal(res);
          const v = Arr.findFirst(r.vacuity, (x) => x.name === "t");
          assert.isTrue(v._tag === "Some" && v.value.status === expectedStatus);
        }
      )
    );
  }
  const reqWPosCases: ReadonlyArray<readonly [string, string, string, string]> =
    [
      [
        "p_tree",
        "inductive Tree\n  | leaf\n  | node : Tree → Tree → Tree\ntheorem t (_x : Tree) : True := trivial\ntheorem t_nonvacuous : Nonempty Tree := ⟨.leaf⟩\n",
        "t",
        "witnessed",
      ],
      [
        "p_tree_inh",
        "inductive Tree\n  | leaf\n  | node : Tree → Tree → Tree\n  deriving Inhabited\ntheorem t (_x : Tree) : True := trivial\n",
        "t",
        "unconditioned",
      ],
      [
        "p_pos",
        "structure Pos where\n  n : Nat\n  h : n > 0\ntheorem Pos_nonvacuous : Nonempty Pos := ⟨⟨1, Nat.zero_lt_one⟩⟩\ntheorem t (x : Pos) : x.n > 0 := x.h\ntheorem t_nonvacuous : Nonempty Pos := ⟨⟨1, Nat.zero_lt_one⟩⟩\n",
        "t",
        "witnessed",
      ],
    ];
  for (const [name, src, thmName, expectedStatus] of reqWPosCases) {
    it.live(
      `accepts ${name} compiler-generated aux theorems under require-witness mode`,
      () =>
        Effect.map(
          verifyTemp(name, [[`ps/${name}.lean`, src]], {
            ov: { nonVacuityMode: "require-witness" },
          }),
          (res) => {
            const r = okVal(res);
            const v = Arr.findFirst(r.vacuity ?? [], (x) => x.name === thmName);
            assert.isTrue(
              v._tag === "Some" && v.value.status === expectedStatus
            );
          }
        )
    );
  }
  it.live(
    "refuses non-std axiom witness proof under require-witness mode",
    () =>
      Effect.map(
        verifyTemp(
          "v_rw_ax_wit",
          [
            [
              "ps/v_rw_ax_wit.lean",
              "inductive Loop | mk : Loop → Loop\naxiom ax : Nonempty Loop\ntheorem t (x : Loop) : 1 = 2 := by induction x; assumption\ntheorem t_nonvacuous : Nonempty Loop := ax\n",
            ],
          ],
          {
            ov: {
              expectedAxioms: ["ax"],
              nonVacuityMode: "require-witness",
            },
          }
        ),
        (res) => failRe(res, /missing non-vacuity witness/i, "vacuous-theorem")
      )
  );
  it.live(
    "refuses user-written theorems spoofing Tree.brecOn and Pos.h names under require-witness mode",
    () =>
      Effect.all(
        [
          Effect.map(
            verifyTemp(
              "v_rw_spoof_tree_brec",
              [
                [
                  "ps/v_rw_spoof_tree_brec.lean",
                  "inductive Tree\n  | leaf\n  | node : Tree → Tree → Tree\ntheorem Tree.brecOn.spoof (h : False) : 1 = 2 := h.elim\n",
                ],
              ],
              { ov: { nonVacuityMode: "require-witness" } }
            ),
            (res) => failRe(res, /vacuous theorem/i, "vacuous-theorem")
          ),
          Effect.map(
            verifyTemp(
              "v_rw_spoof_pos_h",
              [
                [
                  "ps/v_rw_spoof_pos_h.lean",
                  "structure Pos where\n  n : Nat\n  h : n > 0\ntheorem Pos_nonvacuous : Nonempty Pos := ⟨⟨1, Nat.zero_lt_one⟩⟩\ntheorem Pos.h.spoof (h : False) : 1 = 2 := h.elim\n",
                ],
              ],
              { ov: { nonVacuityMode: "require-witness" } }
            ),
            (res) => failRe(res, /vacuous theorem/i, "vacuous-theorem")
          ),
        ],
        { concurrency: 2 }
      )
  );
  const propProjVacCases: ReadonlyArray<
    readonly [string, string, RegExp, "refute-vacuous" | "require-witness"]
  > = [
    [
      "v_proj_spec_ok",
      "structure Spec where\n  ok : (1 : Nat) = 2\n",
      /Spec\.ok.*vacuous/i,
      "refute-vacuous",
    ],
    [
      "v_proj_correct_def",
      "def f (n : Nat) := n\nstructure Correct where\n  bogus : False\n  proof : ∀ n, f n = n + 1\n",
      /Correct\.bogus.*vacuous.*Correct\.proof.*vacuous/i,
      "refute-vacuous",
    ],
    [
      "v_proj_correct_rw",
      "def f (n : Nat) := n\nstructure Correct where\n  bogus : False\n  proof : ∀ n, f n = n + 1\n",
      /Correct\.bogus.*vacuous.*Correct\.proof.*vacuous/i,
      "require-witness",
    ],
    [
      "v_proj_bad_rw",
      "def f (n : Nat) := n\ninductive Loop | mk : Loop → Loop\nstructure Bad where\n  l : Loop\n  proof : ∀ n, f n = n + 1\n",
      /Bad\.proof.*missing non-vacuity witness/i,
      "require-witness",
    ],
  ];
  for (const [name, src, pat, mode] of propProjVacCases) {
    it.live(`refuses Prop-field projection ${name} under ${mode}`, () =>
      Effect.map(
        verifyTemp(name, [[`ps/${name}.lean`, src]], {
          ov: { nonVacuityMode: mode },
        }),
        (res) => failRe(res, pat, "vacuous-theorem")
      )
    );
  }
  it.live(
    "labels Bad.proof Prop-field projection as unwitnessed in default mode",
    () =>
      Effect.map(
        auditTemp("v_proj_bad_def", [
          [
            "ps/v_proj_bad_def.lean",
            "def f (n : Nat) := n\ninductive Loop | mk : Loop → Loop\nstructure Bad where\n  l : Loop\n  proof : ∀ n, f n = n + 1\n",
          ],
        ]),
        (res) => {
          const r = okVal(res);
          const v = Arr.findFirst(r.vacuity, (x) => x.name === "Bad.proof");
          assert.isTrue(
            v._tag === "Some" &&
              v.value.hypothesisCount === 1 &&
              v.value.status === "unwitnessed"
          );
        }
      )
  );
  for (const [name, src, pat] of reqWCases) {
    it.live(`refuses ${name} under require-witness mode`, () =>
      Effect.map(
        verifyTemp(name, [[`ps/${name}.lean`, src]], {
          ov: { nonVacuityMode: "require-witness" },
        }),
        (res) => failRe(res, pat, "vacuous-theorem")
      )
    );
  }
});
