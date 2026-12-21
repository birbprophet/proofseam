import { NodeServices } from "@effect/platform-node";
import { afterAll, assert, describe, it } from "@effect/vitest";
import { makeLeanDriverCache } from "@proofseam/core/verifier";
import * as V from "@proofseam/core/verifier/vacuity-gate";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

const driverCache = makeLeanDriverCache();
afterAll(() => driverCache.dispose());
const claims = (name: string, status: "proven" | "assumed" | "unverified") =>
  [{ name, status, evidence: "proof" }] as const;

describe("@proofseam/core/verifier dynamic boundary pre-filter", () => {
  it("builds deterministic boundary terms per type", () => {
    const nat = V.boundaryRefuteCandidates("∀ (x : Nat), x < 100");
    assert.deepStrictEqual(nat, ["0", "1", "-1", "2", "3"]);
    assert.deepStrictEqual(
      nat,
      V.boundaryRefuteCandidates("∀ (x : Nat), x < 100")
    );
    assert.deepStrictEqual(
      V.boundaryRefuteCandidates("∀ (b : Bool), b = true"),
      ["false", "true"]
    );
    assert.deepStrictEqual(V.boundaryRefuteCandidates("∀ (P : Prop), ¬ P"), [
      "True",
      "False",
    ]);
    const lists = V.boundaryRefuteCandidates("∀ (xs : List Nat), xs = []");
    for (const term of ["[]", "[0]", "[1]"]) assert.include(lists, term);
    const u8 = V.boundaryRefuteCandidates("∀ (x : UInt8), x = x");
    assert.include(u8, "0");
    assert.include(u8, "255");
  });
  it("rejects uncertified or spoofed pre-filter kills", () => {
    const name = "Gate.vacuity_k0";
    const out = (
      cs: ReadonlyArray<{
        readonly name: string;
        readonly status: "proven" | "assumed" | "unverified";
        readonly evidence: string;
      }>,
      n = name
    ) => V.certifyMutationOutcome({ claims: cs, name: n, verdict: "killed" });
    assert.strictEqual(out([]), "error");
    assert.strictEqual(out(claims(name, "unverified")), "error");
    assert.strictEqual(out(claims(name, "assumed")), "error");
    assert.strictEqual(out(claims(name, "proven"), "Gate.vacuity_k1"), "error");
    assert.strictEqual(out(claims(name, "proven")), "killed");
  });
  it.live("certifies boundary-killed list and bool mutants through Lean", () =>
    Effect.gen(function* () {
      const [list, bool] = yield* Effect.all(
        [
          V.runVacuityGate({
            source:
              "theorem t (xs : List Nat) : xs.length = 0 → xs = [] := by intro h; cases xs with | nil => rfl | cons _ _ => simp at h\n",
            target: "t",
            sandboxMode: "strict",
            driverCache,
          }),
          V.runVacuityGate({
            source:
              "theorem t (b : Bool) : b = true ∨ b = false := by cases b <;> simp\n",
            target: "t",
            sandboxMode: "strict",
            driverCache,
          }),
        ],
        { concurrency: 1 }
      );
      for (const report of [list, bool]) {
        assert.strictEqual(report.verdict, "sound");
        assert.isTrue(Arr.every(report.results, (r) => r.outcome === "killed"));
      }
    }).pipe(Effect.provide(NodeServices.layer))
  );
  it.live("boundary-passing mutations fall through to fail-closed search", () =>
    Effect.gen(function* () {
      const report = yield* V.runVacuityGate({
        source: "theorem t (x : Nat) (h : x < 100) : x < 100 := h\n",
        target: "t",
        sandboxMode: "strict",
        driverCache,
      });
      assert.strictEqual(report.verdict, "inconclusive");
      assert.isTrue(Arr.every(report.results, (r) => r.outcome === "error"));
    }).pipe(Effect.provide(NodeServices.layer))
  );
});
