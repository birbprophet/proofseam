import * as Arr from "effect/Array";
import { pipe } from "effect/Function";
import * as Str from "effect/String";

import { HEADER, packageToml } from "./crate-fixture.fake.ts";

const u32 = { kind: "scalar", scalar: "u32" } as const;
const usize = { kind: "scalar", scalar: "usize" } as const;
const triple = { kind: "array", element: u32, length: 3 } as const;
const slice = { kind: "slice", element: u32 } as const;

const LEAN_U32 = "Aeneas.Std.U32";
const LEAN_TRIPLE = `Aeneas.Std.Array ${LEAN_U32} (Aeneas.Std.Usize.ofNat 3)`;
const LEAN_SLICE = `Aeneas.Std.Slice ${LEAN_U32}`;

export const SEQUENCE_FILES = {
  "Cargo.toml": packageToml({
    name: "seqs",
    rest: '[lib]\ncrate-type = ["rlib", "cdylib"]\n[features]\ndefault = []\n',
  }),
  "src/lib.rs": `${HEADER}pub fn keep(x: u32) -> u32 { x }
pub fn last(xs: [u32; 3]) -> u32 { xs[2] }
pub fn len(xs: &[u32]) -> usize { let raw = xs; let r = (&raw, 1u32); r.0.len() }
pub fn same(xs: [u32; 3]) -> [u32; 3] { let raw = xs; let r = (&raw, 1u32); *r.0 }
`,
  "lean/Spec.lean": `import Aeneas
def specKeep (x : ${LEAN_U32}) : ${LEAN_U32} := x
def specLast (xs : ${LEAN_TRIPLE}) : ${LEAN_U32} := xs.val[2]'(by simp)
def specLen (xs : ${LEAN_SLICE}) : Aeneas.Std.Usize := xs.len
def specSame (xs : ${LEAN_TRIPLE}) : ${LEAN_TRIPLE} := xs
`,
  "lean/Proof.lean": `import Seqs
import Spec
theorem seqs_ok :
  (∀ (x : ${LEAN_U32}), (x.val < 10) → seqs.keep x = Aeneas.Std.Result.ok (specKeep x : ${LEAN_U32})) ∧
  (∀ (xs : ${LEAN_TRIPLE}), seqs.last xs = Aeneas.Std.Result.ok (specLast xs : ${LEAN_U32})) ∧
  (∀ (xs : ${LEAN_SLICE}), seqs.len xs = Aeneas.Std.Result.ok (specLen xs : Aeneas.Std.Usize)) ∧
  (∀ (xs : ${LEAN_TRIPLE}), seqs.same xs = Aeneas.Std.Result.ok (specSame xs : ${LEAN_TRIPLE})) := by
  refine ⟨fun x _ => ?_, fun xs => ?_, fun xs => ?_, fun xs => ?_⟩
  · simp [seqs.keep, specKeep]
  · simp [seqs.last, specLast, Aeneas.Std.Array.index_usize]
  · simp [seqs.len, specLen]
  · simp [seqs.same, specSame]
`,
};

const LEN_CLAIM = `(∀ (xs : ${LEAN_SLICE}), seqs.len`;
const PROOF = SEQUENCE_FILES["lean/Proof.lean"];
export const WEAKENED_FILES = {
  "extra hypothesis": {
    ...SEQUENCE_FILES,
    "lean/Proof.lean": pipe(
      PROOF,
      Str.replace(
        LEN_CLAIM,
        `(∀ (xs : ${LEAN_SLICE}), (xs.len.val < 5) → seqs.len`
      ),
      Str.replace(
        "fun xs => ?_, fun xs => ?_, fun xs => ?_⟩",
        "fun xs => ?_, fun xs _ => ?_, fun xs => ?_⟩"
      )
    ),
  },
  "narrower precondition": {
    ...SEQUENCE_FILES,
    "lean/Proof.lean": Str.replace("x.val < 10", "x.val < 9")(PROOF),
  },
};

export const sequenceRequest = (i: {
  readonly last: string;
  readonly policy: "required" | "kernel";
  readonly sliceLength: number;
}) => ({
  crateManifest: {
    crateRoot: ".",
    crateName: "seqs",
    edition: "2024",
    targetFunctions: ["keep", "last", "len", "same"],
    allowedFeatures: ["default"],
    allowedCrateTypes: ["cdylib"],
    leanBundle: {
      specModulePath: "lean/Spec.lean",
      specModuleName: "Spec",
      theoremName: "seqs_ok",
      proofModulePath: "lean/Proof.lean",
      proofModuleName: "Proof",
    },
  },
  signatures: [
    {
      rustPath: "keep",
      leanName: "specKeep",
      params: [{ name: "x", type: u32 }],
      returnType: u32,
      preconditions: [
        { op: "lt", lhs: "x", rhs: { kind: "int", value: "10" } },
      ],
    },
    {
      rustPath: "last",
      leanName: "specLast",
      params: [{ name: "xs", type: triple }],
      returnType: u32,
    },
    {
      rustPath: "len",
      leanName: "specLen",
      params: [{ name: "xs", type: slice }],
      returnType: usize,
    },
    {
      rustPath: "same",
      leanName: "specSame",
      params: [{ name: "xs", type: triple }],
      returnType: triple,
    },
  ],
  vectors: [
    { caseId: "keep", fnName: "keep", args: ["9"], expected: "9" },
    {
      caseId: "last",
      fnName: "last",
      args: [["1", "2", "3"]],
      expected: i.last,
    },
    { caseId: "len-0", fnName: "len", args: [[]], expected: "0" },
    {
      caseId: "len-n",
      fnName: "len",
      args: [Arr.makeBy(i.sliceLength, String)],
      expected: String(i.sliceLength),
    },
    {
      caseId: "same",
      fnName: "same",
      args: [["1", "2", "3"]],
      expected: ["1", "2", "3"],
    },
  ],
  vectorPolicy: i.policy,
  aeneasModuleName: "Seqs",
  checkWasm: true,
});
