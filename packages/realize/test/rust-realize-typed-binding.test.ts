import { spawnSync } from "node:child_process";
import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { describe, expect, it } from "@effect/vitest";
import {
  buildRustAssumptionsEntries,
  type CrateRustRealizationOutcome,
  runCrateRustRealization,
  type RustFunctionSignature,
  validateRustFunctionSignature,
} from "@proofseam/realize";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

const wide = { kind: "scalar", scalar: "u128" } as const;
const bool = { kind: "scalar", scalar: "bool" } as const;
const fnName = "proven_fn";
const signature = {
  rustPath: fnName,
  leanName: "Spec.selectWide",
  params: [
    { name: "a", type: wide },
    { name: "b", type: wide },
    { name: "flag", type: bool },
  ],
  returnType: { kind: "tuple", elements: [wide, bool] },
  preconditions: [{ lhs: "b", op: "gt", rhs: { kind: "int", value: "0" } }],
} as const satisfies RustFunctionSignature;
const max = "340282366920938463463374607431768211455";
const vectors = [
  { caseId: "left", fnName, args: [max, "1", true], expected: [max, true] },
  { caseId: "right", fnName, args: ["0", max, false], expected: [max, false] },
];
const request = {
  crateManifest: {
    crateRoot: ".",
    crateName: "typed_crate",
    edition: "2024",
    targetFunctions: [fnName],
    leanBundle: {
      specModulePath: "lean/Spec.lean",
      specModuleName: "Spec",
      proofModulePath: "lean/Proof.lean",
      proofModuleName: "Proof",
      theoremName: "select_equiv",
    },
  },
  aeneasModuleName: "TypedCrate",
  signatures: [signature],
  vectors,
  coveragePolicy: "strict",
  checkWasm: true,
};

const fixture = (variant: "valid" | "weakened" | "sibling" = "valid") =>
  Effect.acquireRelease(
    Effect.sync(() => fs.mkdtempSync(join(tmpdir(), "ps-typed-"))),
    (root) =>
      Effect.sync(() => fs.rmSync(root, { recursive: true, force: true }))
  ).pipe(
    Effect.tap((root) =>
      Effect.sync(() => {
        fs.mkdirSync(join(root, "src"));
        fs.mkdirSync(join(root, "lean"));
        fs.writeFileSync(
          join(root, "Cargo.toml"),
          '[package]\nname="typed_crate"\nedition="2024"\n'
        );
        fs.writeFileSync(
          join(root, "src/lib.rs"),
          `#![no_std]
#![forbid(unsafe_code)]
pub fn proven_fn(a: u128, b: u128, flag: bool) -> (u128, bool) {
    (if flag { a } else { b }, flag)
}
${variant === "sibling" ? "pub fn sibling_fn(x: u128) -> u128 { x }\n" : ""}`
        );
        fs.writeFileSync(
          join(root, "lean/Spec.lean"),
          `import Aeneas
open Aeneas.Std
def Spec.selectWide (a b : U128) (flag : Bool) : U128 × Bool :=
  (if flag then a else b, flag)
`
        );
        fs.writeFileSync(
          join(root, "lean/Proof.lean"),
          `import Aeneas
import Spec
import TypedCrate
open Aeneas.Std Result
theorem select_equiv (a b : U128) (flag : Bool) :
    b.val ${variant === "weakened" ? "≥" : ">"} 0 →
    typed_crate.proven_fn a b flag = ok (Spec.selectWide a b flag) := by
  intro _
  cases flag <;> rfl
`
        );
      })
    )
  );

const siblingCoverage = {
  provenFunctions: [fnName],
  uncoveredFunctions: ["sibling_fn"],
};

const coverageEntry = (
  out: Extract<CrateRustRealizationOutcome, { _tag: "Verified" }>
) =>
  buildRustAssumptionsEntries({
    moduleName: request.aeneasModuleName,
    receiptDigest: out.crateSpecHash,
    axioms: [],
    coverage: out.coverage,
  })[1];

describe("typed crate theorem binding", () => {
  it.live(
    "checks both branches at u128::MAX with vectors, kernel replay and wasm",
    () =>
      Effect.scoped(
        Effect.gen(function* () {
          const workspaceRoot = yield* fixture();
          expect(
            Result.isSuccess(validateRustFunctionSignature(signature))
          ).toBe(true);
          const out = yield* runCrateRustRealization({
            workspaceRoot,
            request,
          });
          expect(out).toMatchObject({
            _tag: "Verified",
            verifiedFunctions: [fnName],
            leancheckerModules: ["Spec", "Proof"],
            vectorsChecked: vectors.length,
            wasmChecked: true,
            coverage: { uncoveredFunctions: [] },
          });
          if (out._tag === "Verified")
            expect(coverageEntry(out)?.id).toBe("rust-coverage:complete");
        })
      )
  );

  it.live("keeps the typed fixture crate Clippy-clean", () =>
    Effect.scoped(
      Effect.gen(function* () {
        const workspaceRoot = yield* fixture();
        const lint = spawnSync(
          "cargo",
          ["clippy", "--lib", "--", "-D", "warnings"],
          {
            cwd: workspaceRoot,
            encoding: "utf8",
          }
        );
        expect(lint.status, lint.stderr).toBe(0);
      })
    )
  );

  it.live("rejects zero for the guarded parameter before extraction", () =>
    Effect.scoped(
      Effect.gen(function* () {
        const workspaceRoot = yield* fixture();
        const out = yield* runCrateRustRealization({
          workspaceRoot,
          request: {
            ...request,
            vectors: [
              {
                caseId: "zero",
                fnName,
                args: ["1", "0", false],
                expected: ["0", false],
              },
            ],
          },
        });
        expect(out).toMatchObject({
          _tag: "Rejected",
          stage: "validate",
          reason: "zero: precondition violated (b > 0)",
        });
      })
    )
  );

  it.live(
    "rejects a compiled theorem with a weakened guard even without vectors",
    () =>
      Effect.scoped(
        Effect.gen(function* () {
          const workspaceRoot = yield* fixture("weakened");
          const out = yield* runCrateRustRealization({
            workspaceRoot,
            request: { ...request, vectors: [] },
          });
          expect(out).toMatchObject({
            _tag: "Rejected",
            stage: "lean-proof",
            reason:
              "Statement mismatch: audited theorem select_equiv does not prove equivalence for proven_fn",
          });
        })
      )
  );

  it.live("rejects swapped tuple return types even without vectors", () =>
    Effect.scoped(
      Effect.gen(function* () {
        const workspaceRoot = yield* fixture();
        const swapped = {
          ...signature,
          returnType: { kind: "tuple", elements: [bool, wide] },
        };
        const out = yield* runCrateRustRealization({
          workspaceRoot,
          request: { ...request, signatures: [swapped], vectors: [] },
        });
        expect(out).toMatchObject({ _tag: "Rejected", stage: "lean-proof" });
        if (out._tag === "Rejected")
          expect(out.reason).toContain("Expected statement audit failed");
      })
    )
  );

  it.live("blocks an unproven sibling under strict coverage", () =>
    Effect.scoped(
      Effect.gen(function* () {
        const workspaceRoot = yield* fixture("sibling");
        const strict = yield* runCrateRustRealization({
          workspaceRoot,
          request,
        });
        expect(strict).toMatchObject({
          _tag: "Rejected",
          stage: "coverage",
          coverage: siblingCoverage,
        });
      })
    )
  );

  it.live("discloses an unproven sibling under disclose coverage", () =>
    Effect.scoped(
      Effect.gen(function* () {
        const workspaceRoot = yield* fixture("sibling");
        const disclosed = yield* runCrateRustRealization({
          workspaceRoot,
          request: {
            ...request,
            vectors: [],
            checkWasm: false,
            coveragePolicy: "disclose",
          },
        });
        expect(disclosed).toMatchObject({
          _tag: "Verified",
          verifiedFunctions: [fnName],
          coverage: siblingCoverage,
        });
        if (disclosed._tag === "Verified") {
          const entry = coverageEntry(disclosed);
          expect(entry?.id).toBe("rust-coverage:partial");
          expect(entry?.statement).toContain("uncovered=[sibling_fn]");
        }
      })
    )
  );
});
