import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import {
  analyzeLeanTheoremClaim,
  evaluateMutationUniqueness,
  MUTATION_UNIQUENESS_SCHEMA_VERSION,
  mutationUniquenessSourcePaths,
} from "../mutation-uniqueness.ts";
import { encodeTraceJson } from "../transcript.ts";

const LEAN_FILE = "lean/Seam/Spec.lean";

const LEAN_SOURCE = [
  "def step (x : Nat) : Nat := x + 1",
  "",
  "-- decoy sorry inside comment must be ignored",
  "/- nested /- sorry admit -/ comment -/",
  'def note : String := "sorry native_decide"',
  "",
  "theorem step_header (x : Nat) : step x = x + 1 := rfl",
  "theorem step_implicit {x : UInt64} (h : x < 10) : x + 1 > 0 := by omega",
  "theorem step_unicode : ∀ n : Int, n + 0 = n := by omega",
  "theorem step_ascii : forall (a b : Nat), a + b = b + a := by omega",
  "theorem step_typeclass [DecidableEq Nat] (n : Nat) : step n > n := by omega",
  "",
  "theorem ground_rfl : step 3 = 4 := rfl",
  "theorem ground_hyp (h : 2 + 2 = 4) : step 2 = 3 := by decide",
  "",
  "theorem vac_sorry (x : Nat) : step x = x + 1 := by sorry",
  "theorem vac_admit (x : Nat) : step x = x + 1 := by admit",
  "theorem vac_native (x : Nat) : step x = x + 1 := by native_decide",
  "theorem vac_true (x : Nat) : True := trivial",
  "theorem vac_false_hyp (h : False) : step 3 = 99 := False.elim h",
  "theorem vac_false_arrow : False → step 3 = 99 := fun h => False.elim h",
  "theorem vac_refl (x : Nat) : step x = step x := rfl",
  "theorem vac_unused (x : Nat) : step 3 = 4 := rfl",
  "theorem vac_singleton (u : Unit) : step 3 = 4 := rfl",
  "theorem vac_singleton_used (u : Unit) : f u = 1 := rfl",
  "theorem vac_fin1 (k : Fin 1) : step 3 = 4 := rfl",
  "theorem vac_fin1_used (k : Fin 1) : k.val = 0 := rfl",
  "axiom fake_axiom (x : Nat) : step x = x + 1",
  "",
].join("\n");

const codesOf = (v: ReturnType<typeof evaluateMutationUniqueness>) =>
  Arr.dedupe(Arr.map(v.violations, (f) => f.code));

export const registerProofClassificationSuite = (): void => {
  it.live(
    "distinguishes universal forall proofs from ground-example locks and rejects vacuous proofs",
    () =>
      Effect.gen(function* () {
        const universals = [
          "step_header",
          "step_implicit",
          "step_unicode",
          "step_ascii",
          "step_typeclass",
        ] as const;

        const grounds = ["ground_rfl", "ground_hyp"] as const;

        const vacuous = [
          "vac_sorry",
          "vac_admit",
          "vac_native",
          "vac_true",
          "vac_false_hyp",
          "vac_false_arrow",
          "vac_refl",
          "vac_unused",
          "vac_singleton",
          "vac_singleton_used",
          "vac_fin1",
          "vac_fin1_used",
          "fake_axiom",
        ] as const;

        const univRes = yield* exhaustive({
          axes: {
            theorem: universals,
            requireUniversal: [false, true] as const,
          },
          prop: ({ theorem, requireUniversal }) =>
            Effect.sync(() => {
              const v = evaluateMutationUniqueness({
                schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
                requireUniversal,
                sources: [{ path: LEAN_FILE, content: LEAN_SOURCE }],
                proofs: [
                  {
                    id: `p-${theorem}`,
                    file: LEAN_FILE,
                    theorem,
                    claimedScope: "universal",
                  },
                ],
              });
              assert.isTrue(v.accepted, `${theorem}: ${encodeTraceJson(v)}`);
              assert.strictEqual(v.totals.universalProofs, 1);
              assert.strictEqual(v.totals.groundExampleLocks, 0);
              assert.strictEqual(v.totals.vacuousProofs, 0);
              assert.strictEqual(v.proofs[0]?.classifiedScope, "universal");
              assert.isAbove(v.proofs[0]?.universalBinders.length ?? 0, 0);
            }),
        });
        assert.strictEqual(univRes._tag, "Passed", encodeTraceJson(univRes));

        const groundRes = yield* exhaustive({
          axes: {
            theorem: grounds,
            claimedScope: ["ground-example", "universal"] as const,
            requireUniversal: [false, true] as const,
          },
          prop: ({ theorem, claimedScope, requireUniversal }) =>
            Effect.sync(() => {
              const v = evaluateMutationUniqueness({
                schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
                requireUniversal,
                sources: [{ path: LEAN_FILE, content: LEAN_SOURCE }],
                proofs: [
                  {
                    id: `g-${theorem}`,
                    file: LEAN_FILE,
                    theorem,
                    claimedScope,
                  },
                ],
              });
              assert.strictEqual(
                v.proofs[0]?.classifiedScope,
                "ground-example"
              );
              assert.strictEqual(v.totals.groundExampleLocks, 1);
              if (claimedScope === "universal") {
                assert.isFalse(v.accepted);
                assert.include(
                  codesOf(v),
                  "ground-example-masquerading-as-universal"
                );
              } else if (requireUniversal) {
                assert.isFalse(v.accepted);
                assert.include(codesOf(v), "ground-example-disallowed");
              } else {
                assert.isTrue(v.accepted, encodeTraceJson(v));
              }
            }),
        });
        assert.strictEqual(
          groundRes._tag,
          "Passed",
          encodeTraceJson(groundRes)
        );

        const vacRes = yield* exhaustive({
          axes: {
            theorem: vacuous,
            claimedScope: ["universal", "ground-example"] as const,
          },
          prop: ({ theorem, claimedScope }) =>
            Effect.sync(() => {
              const v = evaluateMutationUniqueness({
                schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
                sources: [{ path: LEAN_FILE, content: LEAN_SOURCE }],
                proofs: [
                  {
                    id: `v-${theorem}`,
                    file: LEAN_FILE,
                    theorem,
                    claimedScope,
                  },
                ],
              });
              assert.isFalse(v.accepted, theorem);
              assert.strictEqual(v.proofs[0]?.classifiedScope, "vacuous");
              assert.strictEqual(v.totals.vacuousProofs, 1);
              assert.include(codesOf(v), "vacuous-proof", theorem);
            }),
        });
        assert.strictEqual(vacRes._tag, "Passed", encodeTraceJson(vacRes));

        const missing = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          sources: [{ path: LEAN_FILE, content: LEAN_SOURCE }],
          proofs: [
            {
              id: "missing-thm",
              file: LEAN_FILE,
              theorem: "does_not_exist",
              claimedScope: "universal",
            },
          ],
        });
        assert.isFalse(missing.accepted);
        assert.include(codesOf(missing), "theorem-missing");

        const unparseableSources = [
          "theorem broken (x : Nat := rfl",
          "theorem broken (x : Nat) : step x = x + 1",
          "theorem broken : := rfl",
          "theorem broken := rfl",
          "/- unclosed comment\ntheorem broken (x : Nat) : step x = x + 1 := rfl",
        ] as const;

        const unparseRes = yield* exhaustive({
          axes: { src: unparseableSources },
          prop: ({ src }) =>
            Effect.sync(() => {
              const v = evaluateMutationUniqueness({
                schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
                sources: [{ path: LEAN_FILE, content: src }],
                proofs: [
                  {
                    id: "bad-parse",
                    file: LEAN_FILE,
                    theorem: "broken",
                    claimedScope: "universal",
                  },
                ],
              });
              assert.isFalse(v.accepted, src);
              assert.include(codesOf(v), "unparseable-theorem", src);
            }),
        });
        assert.strictEqual(
          unparseRes._tag,
          "Passed",
          encodeTraceJson(unparseRes)
        );

        const inlineNoSource = analyzeLeanTheoremClaim({
          theorem: "inline_thm",
          source: null,
          statement: "∀ (n : Nat), n + 1 > n",
          proofBody: "by omega",
        });
        assert.strictEqual(inlineNoSource.status, "missing");
        assert.strictEqual(inlineNoSource.scope, "vacuous");

        const inlineNoProofNoSource = analyzeLeanTheoremClaim({
          theorem: "inline_thm",
          source: null,
          statement: "∀ (n : Nat), n + 1 > n",
        });
        assert.strictEqual(inlineNoProofNoSource.status, "missing");
        assert.strictEqual(inlineNoProofNoSource.scope, "vacuous");

        const inlineMissingThm = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          requireUniversal: true,
          sources: [{ path: LEAN_FILE, content: LEAN_SOURCE }],
          proofs: [
            {
              id: "forged-missing",
              file: LEAN_FILE,
              theorem: "does_not_exist",
              claimedScope: "universal",
              statement: "∀ (x : Nat), x + 1 > x",
            },
          ],
        });
        assert.isFalse(inlineMissingThm.accepted);
        assert.include(codesOf(inlineMissingThm), "theorem-missing");

        const inlineForgeGround = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          requireUniversal: true,
          sources: [{ path: LEAN_FILE, content: LEAN_SOURCE }],
          proofs: [
            {
              id: "forged-ground",
              file: LEAN_FILE,
              theorem: "ground_rfl",
              claimedScope: "universal",
              statement: "∀ (x : Nat), x + 1 > x",
            },
          ],
        });
        assert.isFalse(inlineForgeGround.accepted);
        assert.include(codesOf(inlineForgeGround), "theorem-mismatch");

        const inlineForgeVacuous = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          requireUniversal: true,
          sources: [{ path: LEAN_FILE, content: LEAN_SOURCE }],
          proofs: [
            {
              id: "forged-vacuous",
              file: LEAN_FILE,
              theorem: "vac_sorry",
              claimedScope: "universal",
              statement: "theorem vac_sorry (x : Nat) : step x = x + 1",
              proofBody: "by omega",
            },
          ],
        });
        assert.isFalse(inlineForgeVacuous.accepted);
        assert.include(codesOf(inlineForgeVacuous), "vacuous-proof");

        const inlineBadProofBody = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          requireUniversal: true,
          sources: [{ path: LEAN_FILE, content: LEAN_SOURCE }],
          proofs: [
            {
              id: "bad-proof-body",
              file: LEAN_FILE,
              theorem: "step_unicode",
              claimedScope: "universal",
              statement: "∀ n : Int, n + 0 = n",
              proofBody: "by rfl",
            },
          ],
        });
        assert.isFalse(inlineBadProofBody.accepted);
        assert.include(codesOf(inlineBadProofBody), "theorem-mismatch");

        const inlineEmptyProofBody = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          requireUniversal: true,
          sources: [{ path: LEAN_FILE, content: LEAN_SOURCE }],
          proofs: [
            {
              id: "empty-proof-body",
              file: LEAN_FILE,
              theorem: "step_unicode",
              claimedScope: "universal",
              statement: "∀ n : Int, n + 0 = n",
              proofBody: "",
            },
          ],
        });
        assert.isFalse(inlineEmptyProofBody.accepted);
        assert.include(codesOf(inlineEmptyProofBody), "unparseable-theorem");

        const inlineMatching = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          requireUniversal: true,
          sources: [{ path: LEAN_FILE, content: LEAN_SOURCE }],
          proofs: [
            {
              id: "matched-unicode",
              file: LEAN_FILE,
              theorem: "step_unicode",
              claimedScope: "universal",
              statement: "∀ n : Int, n + 0 = n",
              proofBody: "by omega",
            },
            {
              id: "matched-header",
              file: LEAN_FILE,
              theorem: "step_header",
              claimedScope: "universal",
              statement: "theorem step_header (x : Nat) : step x = x + 1",
            },
          ],
        });
        assert.isTrue(inlineMatching.accepted, encodeTraceJson(inlineMatching));
        assert.strictEqual(inlineMatching.totals.universalProofs, 2);

        const pathsWithStatement = mutationUniquenessSourcePaths({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          proofs: [
            {
              id: "path-check",
              file: LEAN_FILE,
              theorem: "step_unicode",
              claimedScope: "universal",
              statement: "∀ n : Int, n + 0 = n",
            },
          ],
        });
        assert.include(pathsWithStatement, LEAN_FILE);

        const dupProof = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          sources: [{ path: LEAN_FILE, content: LEAN_SOURCE }],
          proofs: [
            {
              id: "same-id",
              file: LEAN_FILE,
              theorem: "step_header",
              claimedScope: "universal",
            },
            {
              id: "same-id",
              file: LEAN_FILE,
              theorem: "step_unicode",
              claimedScope: "universal",
            },
          ],
        });
        assert.isFalse(dupProof.accepted);
        assert.include(codesOf(dupProof), "duplicate-proof-id");

        const crossNsMissing = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          requireUniversal: true,
          sources: [
            {
              path: LEAN_FILE,
              content:
                "namespace B\ntheorem foo (x : Nat) : x + 1 > x := by omega\nend B\n",
            },
          ],
          proofs: [
            {
              id: "cross-ns-a-foo",
              file: LEAN_FILE,
              theorem: "A.foo",
              claimedScope: "universal",
            },
          ],
        });
        assert.isFalse(crossNsMissing.accepted);
        assert.include(codesOf(crossNsMissing), "theorem-missing");

        const nsRejectCases = [
          {
            name: "unqualified-inside-namespace",
            src: "namespace B\ntheorem foo (x : Nat) : x + 1 > x := by omega\nend B\n",
            theorem: "foo",
            expected: "theorem-missing",
          },
          {
            name: "qualified-claim-for-root-decl",
            src: "theorem foo (x : Nat) : x + 1 > x := by omega\n",
            theorem: "A.foo",
            expected: "theorem-missing",
          },
          {
            name: "partial-prefix-mismatch",
            src: "namespace A.B\ntheorem foo (x : Nat) : x + 1 > x := by omega\nend A.B\n",
            theorem: "A.foo",
            expected: "theorem-missing",
          },
          {
            name: "after-end-namespace",
            src: "namespace A\nend A\ntheorem foo (x : Nat) : x + 1 > x := by omega\n",
            theorem: "A.foo",
            expected: "theorem-missing",
          },
          {
            name: "mismatched-end-scope",
            src: "namespace B\ntheorem foo (x : Nat) : x + 1 > x := by omega\nend A\n",
            theorem: "A.foo",
            expected: "unparseable-theorem",
          },
          {
            name: "unicode-subscript-namespace",
            src: "namespace A₁\ntheorem foo (x : Nat) : x + 1 > x := by omega\nend A₁\n",
            theorem: "A.foo",
            expected: "theorem-missing",
          },
          {
            name: "unicode-subscript-decl",
            src: "namespace A\ntheorem foo₁ (x : Nat) : x + 1 > x := by omega\nend A\n",
            theorem: "A.foo",
            expected: "theorem-missing",
          },
          {
            name: "unicode-guillemet-namespace",
            src: "namespace «A₁»\ntheorem foo (x : Nat) : x + 1 > x := by omega\nend «A₁»\n",
            theorem: "A.foo",
            expected: "theorem-missing",
          },
          {
            name: "unicode-dotted-namespace-prefix",
            src: "namespace A₁.B\ntheorem foo (x : Nat) : x + 1 > x := by omega\nend A₁.B\n",
            theorem: "A.B.foo",
            expected: "theorem-missing",
          },
        ] as const;

        const nsRejectRes = yield* exhaustive({
          axes: { tc: nsRejectCases },
          prop: ({ tc }) =>
            Effect.sync(() => {
              const v = evaluateMutationUniqueness({
                schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
                requireUniversal: true,
                sources: [{ path: LEAN_FILE, content: tc.src }],
                proofs: [
                  {
                    id: tc.name,
                    file: LEAN_FILE,
                    theorem: tc.theorem,
                    claimedScope: "universal",
                  },
                ],
              });
              assert.isFalse(v.accepted, tc.name);
              assert.include(codesOf(v), tc.expected, tc.name);
            }),
        });
        assert.strictEqual(
          nsRejectRes._tag,
          "Passed",
          encodeTraceJson(nsRejectRes)
        );

        const nsAcceptCases = [
          {
            name: "second-namespace-exact-match",
            src: [
              "namespace B",
              "theorem foo (x : Nat) : x + 1 > x := by omega",
              "end B",
              "namespace A",
              "theorem foo (x : Nat) : x + 2 > x := by omega",
              "end A",
            ].join("\n"),
            theorem: "A.foo",
            statement: "theorem A.foo (x : Nat) : x + 2 > x",
          },
          {
            name: "nested-namespace-with-section",
            src: [
              "namespace A",
              "section Helper",
              "theorem foo (x : Nat) : x + 1 > x := by omega",
              "end Helper",
              "end A",
            ].join("\n"),
            theorem: "A.foo",
            statement: "theorem foo (x : Nat) : x + 1 > x",
          },
          {
            name: "explicit-qualified-decl",
            src: "theorem A.foo (x : Nat) : x + 1 > x := by omega\n",
            theorem: "A.foo",
            statement: "theorem A.foo (x : Nat) : x + 1 > x",
          },
          {
            name: "root-override-inside-other-namespace",
            src: "namespace B\ntheorem _root_.A.foo (x : Nat) : x + 1 > x := by omega\nend B\n",
            theorem: "A.foo",
            statement: "theorem A.foo (x : Nat) : x + 1 > x",
          },
          {
            name: "unicode-subscript-exact-match",
            src: "namespace A₁\ntheorem foo (x : Nat) : x + 1 > x := by omega\nend A₁\n",
            theorem: "A₁.foo",
            statement: "theorem A₁.foo (x : Nat) : x + 1 > x",
          },
          {
            name: "ascii-namespace-after-unicode-subscript-namespace",
            src: [
              "namespace A₁",
              "theorem foo (x : Nat) : x + 1 > x := by omega",
              "end A₁",
              "namespace A",
              "theorem foo (x : Nat) : x + 2 > x := by omega",
              "end A",
            ].join("\n"),
            theorem: "A.foo",
            statement: "theorem A.foo (x : Nat) : x + 2 > x",
          },
        ] as const;

        const nsAcceptRes = yield* exhaustive({
          axes: { tc: nsAcceptCases },
          prop: ({ tc }) =>
            Effect.sync(() => {
              const v = evaluateMutationUniqueness({
                schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
                requireUniversal: true,
                sources: [{ path: LEAN_FILE, content: tc.src }],
                proofs: [
                  {
                    id: tc.name,
                    file: LEAN_FILE,
                    theorem: tc.theorem,
                    claimedScope: "universal",
                    statement: tc.statement,
                  },
                ],
              });
              assert.isTrue(v.accepted, `${tc.name}: ${encodeTraceJson(v)}`);
              assert.strictEqual(v.totals.universalProofs, 1);
            }),
        });
        assert.strictEqual(
          nsAcceptRes._tag,
          "Passed",
          encodeTraceJson(nsAcceptRes)
        );
      })
  );
};
