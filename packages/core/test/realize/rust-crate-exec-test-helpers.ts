import {
  RustFunctionSignature,
  TypedConformanceVectorInput,
} from "@proofseam/core/realize";
import * as S from "effect/Schema";
export const manifest = {
  crateRoot: ".",
  crateName: "my_crate",
  edition: "2024" as const,
  targetFunctions: ["ops::clamp_add"],
  leanBundle: {
    specModulePath: "lean/Spec.lean",
    specModuleName: "Spec",
    theoremName: "clamp_add_equiv",
    proofModulePath: "lean/Proof.lean",
    proofModuleName: "Proof",
  },
};
export const sig = S.decodeSync(RustFunctionSignature)({
  rustPath: "ops::clamp_add",
  leanName: "specClampAdd",
  params: [
    { name: "a", type: { kind: "scalar", scalar: "u64" } },
    { name: "b", type: { kind: "scalar", scalar: "u64" } },
    { name: "cap", type: { kind: "scalar", scalar: "u64" } },
  ],
  returnType: { kind: "scalar", scalar: "u64" },
});
export const vec = (expected: string = "3") =>
  S.decodeSync(TypedConformanceVectorInput)({
    caseId: "case-1",
    fnName: "ops::clamp_add",
    args: ["1", "2", "10"],
    expected,
  });
export const cycleSig = S.decodeSync(RustFunctionSignature)({
  rustPath: "f",
  leanName: "specF",
  params: [{ name: "a", type: { kind: "scalar", scalar: "u64" } }],
  returnType: { kind: "scalar", scalar: "u64" },
});
