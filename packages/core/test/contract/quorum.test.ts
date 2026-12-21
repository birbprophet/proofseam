import { assert, describe, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as S from "effect/Schema";

const h = C.sha256Digest;
const layers = {
  primary: "passed" as const,
  vacuity: "passed" as const,
  mutantScore: 95,
  mutantFloor: 90,
};
const spec = (kernelId: string, kernelFamily: string) => ({
  kernelId,
  kernelFamily,
  toolchain: "t",
});
const policy = {
  allowedKernels: [spec("a", "fa"), spec("b", "fb")],
  minDistinctKernels: 2,
};
const att = (
  kernelId: string,
  p: Partial<C.KernelAttestation> = {}
): C.KernelAttestation => ({
  kernelId,
  verdict: "accept",
  specHash: h("spec"),
  toolchain: "t",
  ...p,
});
const input = (p: Partial<C.KernelQuorumInput> = {}): C.KernelQuorumInput => ({
  specHash: h("spec"),
  policy,
  layers,
  attestations: [att("a"), att("b")],
  ...p,
});
const refused = (q: C.KernelQuorumInput, check: string) => {
  const v = C.evaluateKernelQuorum(q);
  assert.isTrue(!v.accepted && Arr.some(v.refusals, (r) => r.check === check));
};

describe("KernelQuorum gate", () => {
  it("accepts the clean baseline and refuses each single-check violation", () => {
    const clean = C.evaluateKernelQuorum(input());
    assert.isTrue(clean.accepted && clean.verdict === "proven");
    refused(input({ layers: { ...layers, mutantScore: 50 } }), "mutant-floor");
    refused(
      input({
        policy: {
          allowedKernels: [spec("a", "same"), spec("b", "same")],
          minDistinctKernels: 2,
        },
      }),
      "independent-kernels"
    );
    refused(
      input({ attestations: [att("a", { specHash: h("other") }), att("b")] }),
      "spec-binding"
    );
    refused(
      input({ attestations: [att("a", { toolchain: "other" }), att("b")] }),
      "toolchain-pin"
    );
  });

  it("maps dissent, timeout, and acceptance rules", () => {
    const results = (
      e: ReadonlyArray<readonly [string, C.QuorumCheckerVerdict]>
    ) => Arr.map(e, ([kernelId, verdict]) => ({ kernelId, verdict }));
    assert.isTrue(
      C.evalQuorum(
        ["a", "b"],
        results([
          ["a", "reject"],
          ["b", "accept"],
        ])
      ) === "disagreement" &&
        C.evalQuorum(["a", "b"], results([["a", "reject"]])) === "rejected" &&
        C.evalQuorum(
          ["a", "b"],
          results([
            ["a", "accept"],
            ["a", "timeout"],
            ["b", "accept"],
          ])
        ) === "inconclusive" &&
        C.evalQuorum(
          ["a", "b"],
          results([
            ["a", "accept"],
            ["b", "accept"],
          ])
        ) === "proven" &&
        C.evalQuorum([], []) !== "proven"
    );
  });

  it("decodes strictly and enforces verdict invariants", () => {
    assert.isTrue(
      C.decodeKernelQuorumInput(input())._tag === "Success" &&
        C.decodeKernelQuorumInput({ ...input(), extra: 1 })._tag ===
          "Failure" &&
        !S.is(C.QuorumVerdict)({
          verdict: "proven",
          accepted: false,
          refusals: [],
        }) &&
        S.is(C.QuorumVerdict)({
          verdict: "proven",
          accepted: true,
          refusals: [],
        })
    );
  });
});
