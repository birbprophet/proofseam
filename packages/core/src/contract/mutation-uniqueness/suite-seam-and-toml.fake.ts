import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { validateConfigPairTexts } from "../../realize/config-pair.ts";
import { readTraceDeclarations } from "../../realize/trace-declaration.ts";
import {
  decodeMutationUniquenessToml,
  evaluateMutationUniqueness,
  evaluateMutationUniquenessTomlWithSources,
  MUTATION_UNIQUENESS_SCHEMA_VERSION,
  type MutationUniquenessSource,
  type OracleKind,
  type SeamMutationObservation,
  type SeamSide,
  verifyOracleBinding,
  verifySeamObservation,
} from "../mutation-uniqueness.ts";
import { encodeTraceJson } from "../transcript.ts";

const REF_FILE = "src/ref.ts";
const CAND_FILE = "src/cand.py";
const MBT_ORACLE = "tests/seam.mbt.test.ts";
const PROP_ORACLE = "tests/seam.prop.test.ts";
const SPOCK_ORACLE = "formal/seam.spock";
const LEAN_FILE = "lean/Seam.lean";

const REF_SRC = "export const step = (x: number) => x + 1;\n";
const CAND_SRC = "def step(x):\n    return x + 1\n";
const MBT_SRC =
  'import { it } from "@effect/vitest";\nit.live("seam step agrees", () => {});\n';
const PROP_SRC =
  'import { it } from "@effect/vitest";\nit.effect("step monotonicity", () => {});\n';
const SPOCK_SRC =
  "model seam_run {\n  invariant step_positive { count > 0 }\n}\n";
const LEAN_SRC = "theorem step_gt (x : Nat) : x + 1 > x := by omega\n";

const BASE_SOURCES: ReadonlyArray<MutationUniquenessSource> = [
  { path: REF_FILE, content: REF_SRC },
  { path: CAND_FILE, content: CAND_SRC },
  { path: MBT_ORACLE, content: MBT_SRC },
  { path: PROP_ORACLE, content: PROP_SRC },
  { path: SPOCK_ORACLE, content: SPOCK_SRC },
  { path: LEAN_FILE, content: LEAN_SRC },
];

const oracleFor = (kind: OracleKind) => {
  if (kind === "mbt")
    return { kind, target: MBT_ORACLE, check: "seam step agrees" };
  if (kind === "property")
    return { kind, target: PROP_ORACLE, check: "step monotonicity" };
  return { kind, target: SPOCK_ORACLE, check: "State::step_positive" };
};

const killedObs = (check: string): SeamMutationObservation => ({
  killed: true,
  exitCode: 1,
  killedBy: check,
});

const codesOf = (v: ReturnType<typeof evaluateMutationUniqueness>) =>
  Arr.dedupe(Arr.map(v.violations, (f) => f.code));

export const registerSeamAndTomlSuite = (): void => {
  it.live(
    "enforces one-sided seam mutations with mandatory MBT, property, and Spock oracle bindings",
    () =>
      Effect.gen(function* () {
        const validMatrix = yield* exhaustive({
          axes: {
            side: ["reference", "candidate"] as ReadonlyArray<SeamSide>,
            kind: ["mbt", "property", "spock"] as ReadonlyArray<OracleKind>,
          },
          prop: ({ side, kind }) =>
            Effect.sync(() => {
              const oracle = oracleFor(kind);
              const file = side === "reference" ? REF_FILE : CAND_FILE;
              const v = evaluateMutationUniqueness({
                schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
                sources: BASE_SOURCES,
                seamMutations: [
                  {
                    id: `mut-${side}-${kind}`,
                    seam: "step_seam",
                    side,
                    file,
                    referenceFile: REF_FILE,
                    candidateFile: CAND_FILE,
                    find: "x + 1",
                    replace: "x + 2",
                    oracle,
                    observation: killedObs(oracle.check),
                  },
                ],
              });
              assert.isTrue(
                v.accepted,
                `${side}/${kind}: ${encodeTraceJson(v)}`
              );
              assert.strictEqual(v.totals.seamMutations, 1);
              assert.strictEqual(v.totals.verifiedOracles, 1);
              assert.strictEqual(v.seamMutations[0]?.oracleVerified, true);
              assert.strictEqual(v.seamMutations[0]?.killed, true);
            }),
        });
        assert.strictEqual(
          validMatrix._tag,
          "Passed",
          encodeTraceJson(validMatrix)
        );

        const nestedActive = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          sources: [
            { path: CAND_FILE, content: CAND_SRC },
            {
              path: MBT_ORACLE,
              content:
                'describe("outer", () => { it.live("seam step agrees", () => {}); });\n',
            },
          ],
          seamMutations: [
            {
              id: "nested-active",
              seam: "step_seam",
              side: "candidate",
              file: CAND_FILE,
              find: "x + 1",
              replace: "x + 2",
              oracle: oracleFor("mbt"),
              observation: killedObs("seam step agrees"),
            },
          ],
        });
        assert.isTrue(nestedActive.accepted, encodeTraceJson(nestedActive));
        assert.strictEqual(nestedActive.seamMutations[0]?.oracleVerified, true);

        const activeOptionsCases = [
          'test("seam step agrees", { timeout: 5000 }, () => {});\n',
          'test("seam step agrees", { skip: false }, () => {});\n',
          'const fn = () => {}; test("seam step agrees", fn);\n',
          'describe("s", () => { function helper() { return; } test("seam step agrees", () => {}); });\n',
        ] as const;
        for (const [idx, src] of activeOptionsCases.entries()) {
          const ok = evaluateMutationUniqueness({
            schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              { path: MBT_ORACLE, content: src },
            ],
            seamMutations: [
              {
                id: `active-opt-${String(idx)}`,
                seam: "step_seam",
                side: "candidate",
                file: CAND_FILE,
                find: "x + 1",
                replace: "x + 2",
                oracle: oracleFor("mbt"),
                observation: killedObs("seam step agrees"),
              },
            ],
          });
          assert.isTrue(ok.accepted, `${src}: ${encodeTraceJson(ok)}`);
          assert.strictEqual(ok.seamMutations[0]?.oracleVerified, true);
        }

        const sharedFile = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          sources: BASE_SOURCES,
          seamMutations: [
            {
              id: "shared-file",
              seam: "step_seam",
              side: "candidate",
              file: REF_FILE,
              referenceFile: REF_FILE,
              candidateFile: REF_FILE,
              find: "x + 1",
              replace: "x + 2",
              oracle: oracleFor("mbt"),
              observation: killedObs("seam step agrees"),
            },
          ],
        });
        assert.isFalse(sharedFile.accepted);
        assert.include(codesOf(sharedFile), "two-sided-mutation");
        assert.isTrue(
          Arr.some(sharedFile.violations, (f) =>
            f.message.includes("shares file")
          )
        );

        const wrongSideFile = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          sources: [
            ...BASE_SOURCES,
            { path: "src/other.py", content: CAND_SRC },
          ],
          seamMutations: [
            {
              id: "wrong-side",
              seam: "step_seam",
              side: "candidate",
              file: "src/other.py",
              referenceFile: REF_FILE,
              candidateFile: CAND_FILE,
              find: "x + 1",
              replace: "x + 2",
              oracle: oracleFor("mbt"),
              observation: killedObs("seam step agrees"),
            },
          ],
        });
        assert.isFalse(wrongSideFile.accepted);
        assert.include(codesOf(wrongSideFile), "two-sided-mutation");
        assert.isTrue(
          Arr.some(wrongSideFile.violations, (f) =>
            f.message.includes("instead of candidateFile")
          )
        );

        const mirroredOpposite = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          sources: BASE_SOURCES,
          seamMutations: [
            {
              id: "mut-ref",
              seam: "step_seam",
              side: "reference",
              file: REF_FILE,
              referenceFile: REF_FILE,
              candidateFile: CAND_FILE,
              find: "x + 1",
              replace: "x + 2",
              oracle: oracleFor("mbt"),
              observation: killedObs("seam step agrees"),
            },
            {
              id: "mut-cand",
              seam: "step_seam",
              side: "candidate",
              file: CAND_FILE,
              referenceFile: REF_FILE,
              candidateFile: CAND_FILE,
              find: "x + 1",
              replace: "x + 2",
              oracle: oracleFor("property"),
              observation: killedObs("step monotonicity"),
            },
          ],
        });
        assert.isFalse(mirroredOpposite.accepted);
        assert.include(codesOf(mirroredOpposite), "two-sided-mutation");

        const crossCollision = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          sources: BASE_SOURCES,
          faults: [
            {
              id: "plain-fault",
              file: CAND_FILE,
              find: "return x + 1",
              replace: "return x + 2",
            },
          ],
          seamMutations: [
            {
              id: "seam-fault",
              seam: "step_seam",
              side: "candidate",
              file: CAND_FILE,
              referenceFile: REF_FILE,
              candidateFile: CAND_FILE,
              find: "x + 1",
              replace: "x + 2",
              oracle: oracleFor("mbt"),
              observation: killedObs("seam step agrees"),
            },
          ],
        });
        assert.isFalse(crossCollision.accepted);
        assert.include(codesOf(crossCollision), "duplicate-mutated-output");

        const omittedOracleSource = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          sources: [{ path: CAND_FILE, content: CAND_SRC }],
          seamMutations: [
            {
              id: "omitted-oracle-src",
              seam: "step_seam",
              side: "candidate",
              file: CAND_FILE,
              find: "x + 1",
              replace: "x + 2",
              oracle: oracleFor("mbt"),
              observation: killedObs("seam step agrees"),
            },
          ],
        });
        assert.isFalse(omittedOracleSource.accepted);
        assert.include(codesOf(omittedOracleSource), "oracle-missing");
        assert.strictEqual(
          omittedOracleSource.seamMutations[0]?.oracleVerified,
          false
        );
        assert.strictEqual(omittedOracleSource.totals.verifiedOracles, 0);

        const omittedObs = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          sources: BASE_SOURCES,
          seamMutations: [
            {
              id: "omitted-obs",
              seam: "step_seam",
              side: "candidate",
              file: CAND_FILE,
              find: "x + 1",
              replace: "x + 2",
              oracle: oracleFor("mbt"),
            },
          ],
        });
        assert.isFalse(omittedObs.accepted);
        assert.include(codesOf(omittedObs), "observation-missing");
        assert.strictEqual(omittedObs.seamMutations[0]?.oracleVerified, false);
        assert.strictEqual(omittedObs.seamMutations[0]?.killed, null);
        assert.strictEqual(omittedObs.totals.verifiedOracles, 0);

        const omittedBoth = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          sources: [{ path: CAND_FILE, content: CAND_SRC }],
          seamMutations: [
            {
              id: "omitted-both",
              seam: "step_seam",
              side: "candidate",
              file: CAND_FILE,
              find: "x + 1",
              replace: "x + 2",
              oracle: oracleFor("mbt"),
            },
          ],
        });
        assert.isFalse(omittedBoth.accepted);
        assert.include(codesOf(omittedBoth), "oracle-missing");
        assert.include(codesOf(omittedBoth), "observation-missing");
        assert.strictEqual(omittedBoth.seamMutations[0]?.oracleVerified, false);
        assert.strictEqual(omittedBoth.seamMutations[0]?.killed, null);

        const directUndefinedOracle = verifyOracleBinding({
          oracle: oracleFor("mbt"),
          oracleSource: undefined,
        });
        assert.isFalse(directUndefinedOracle.ok);
        assert.strictEqual(directUndefinedOracle.code, "oracle-missing");

        const directUndefinedObs = verifySeamObservation({
          id: "direct-obs",
          oracle: oracleFor("mbt"),
          observation: undefined,
        });
        assert.isFalse(directUndefinedObs.ok);
        assert.strictEqual(directUndefinedObs.code, "observation-missing");

        const badOracleCases = [
          {
            name: "unit-test-rejected",
            oracle: {
              kind: "mbt" as const,
              target: "tests/plain.test.ts",
              check: "unit",
            },
            sources: BASE_SOURCES,
            expected: "invalid-oracle-binding",
            skippedMsg: false,
          },
          {
            name: "spock-wrong-ext",
            oracle: {
              kind: "spock" as const,
              target: MBT_ORACLE,
              check: "step_positive",
            },
            sources: BASE_SOURCES,
            expected: "invalid-oracle-binding",
            skippedMsg: false,
          },
          {
            name: "oracle-missing",
            oracle: {
              kind: "mbt" as const,
              target: "tests/missing.mbt.test.ts",
              check: "seam step agrees",
            },
            sources: [
              ...BASE_SOURCES,
              { path: "tests/missing.mbt.test.ts", content: null },
            ],
            expected: "oracle-missing",
            skippedMsg: false,
          },
          {
            name: "oracle-skipped-test",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "seam step agrees",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content: 'it.skip("seam step agrees", () => {});\n',
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: true,
          },
          {
            name: "oracle-describe-skip-nested",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "seam step agrees",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content:
                  'describe.skip("s", () => { it("seam step agrees", () => {}); });\n',
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: true,
          },
          {
            name: "oracle-describe-skip-deep-nested",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "seam step agrees",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content:
                  'describe.skip("outer", () => { describe("inner", () => { it.live("seam step agrees", () => {}); }); });\n',
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: true,
          },
          {
            name: "oracle-suite-skip-nested",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "seam step agrees",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content:
                  'suite.skip("s", () => { test("seam step agrees", () => {}); });\n',
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: true,
          },
          {
            name: "oracle-describe-todo-nested",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "seam step agrees",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content:
                  'describe.todo("s", () => { it("seam step agrees", () => {}); });\n',
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: true,
          },
          {
            name: "oracle-test-bodyless-todo",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "seam step agrees",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content: 'it("seam step agrees");\n',
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: true,
          },
          {
            name: "oracle-unused-const",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "step_positive",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content: "const step_positive = false;\n",
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: false,
          },
          {
            name: "oracle-unused-fn-decl",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "step_positive",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content: "function step_positive() { return false; }\n",
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: false,
          },
          {
            name: "oracle-uncalled-helper-test",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "seam step agrees",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content:
                  'function neverCalled() { it("seam step agrees", () => {}); }\n',
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: false,
          },
          {
            name: "oracle-empty-describe-only",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "seam step agrees",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content: 'describe("seam step agrees", () => {});\n',
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: false,
          },
          {
            name: "spock-comment-decoy",
            oracle: {
              kind: "spock" as const,
              target: SPOCK_ORACLE,
              check: "State::step_positive",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: SPOCK_ORACLE,
                content:
                  "// invariant step_positive { count > 0 }\nmodel empty {}\n",
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: false,
          },
          {
            name: "oracle-if-false-test",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "seam step agrees",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content:
                  'const fn = () => {}; if (false) { test("seam step agrees", fn); }\n',
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: false,
          },
          {
            name: "oracle-while-loop-test",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "seam step agrees",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content:
                  'while (false) { test("seam step agrees", () => {}); }\n',
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: false,
          },
          {
            name: "oracle-for-loop-test",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "seam step agrees",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content:
                  'for (let i = 0; i < 0; i += 1) { test("seam step agrees", () => {}); }\n',
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: false,
          },
          {
            name: "oracle-ternary-test",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "seam step agrees",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content:
                  'const c = false; c ? test("seam step agrees", () => {}) : null;\n',
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: false,
          },
          {
            name: "oracle-dead-after-return",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "seam step agrees",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content:
                  'describe("s", () => { return; test("seam step agrees", () => {}); });\n',
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: false,
          },
          {
            name: "oracle-conditional-early-return",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "seam step agrees",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content:
                  'describe("s", () => { if (true) return; test("seam step agrees", () => {}); });\n',
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: false,
          },
          {
            name: "oracle-options-skip-true",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "seam step agrees",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content:
                  'const fn = () => {}; test("seam step agrees", { skip: true }, fn);\n',
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: true,
          },
          {
            name: "oracle-options-todo-true",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "seam step agrees",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content:
                  'test("seam step agrees", { todo: true }, () => {});\n',
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: true,
          },
          {
            name: "oracle-options-skip-third-arg",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "seam step agrees",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content:
                  'test("seam step agrees", () => {}, { skip: true });\n',
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: true,
          },
          {
            name: "oracle-options-skip-dynamic",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "seam step agrees",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content:
                  'const flag = true; test("seam step agrees", { skip: flag }, () => {});\n',
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: true,
          },
          {
            name: "oracle-suite-options-skip",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "seam step agrees",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content:
                  'describe("s", { skip: true }, () => { test("seam step agrees", () => {}); });\n',
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: true,
          },
          {
            name: "oracle-run-if-false",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "seam step agrees",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content: 'test.runIf(false)("seam step agrees", () => {});\n',
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: true,
          },
          {
            name: "js-syntax-error",
            oracle: {
              kind: "property" as const,
              target: PROP_ORACLE,
              check: "step monotonicity",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: PROP_ORACLE,
                content: "it.live('step monotonicity', () => {",
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: false,
          },
          {
            name: "oracle-labeled-break-exit",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "claim",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content:
                  'describe("s", () => { done: { break done; test("claim", () => {}); } });\n',
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: false,
          },
          {
            name: "oracle-labeled-block-fail-closed",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "claim",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content:
                  'describe("s", () => { done: { test("claim", () => {}); } });\n',
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: false,
          },
          {
            name: "oracle-labeled-expr-fail-closed",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "claim",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content:
                  'describe("s", () => { done: test("claim", () => {}); });\n',
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: false,
          },
          {
            name: "oracle-dead-after-throw",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "claim",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content:
                  'describe("s", () => { throw new Error("stop"); test("claim", () => {}); });\n',
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: false,
          },
          {
            name: "oracle-deep-block-throw-exit",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "claim",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content: `describe("s", () => { ${Str.repeat(100)("{")}throw new Error("stop");${Str.repeat(100)("}")} test("claim", () => {}); });\n`,
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: false,
          },
          {
            name: "oracle-deep-if-throw-exit",
            oracle: {
              kind: "mbt" as const,
              target: MBT_ORACLE,
              check: "claim",
            },
            sources: [
              { path: CAND_FILE, content: CAND_SRC },
              {
                path: MBT_ORACLE,
                content: `describe("s", () => { if (true) ${Str.repeat(40)("{")}throw new Error("stop");${Str.repeat(40)("}")} test("claim", () => {}); });\n`,
              },
            ],
            expected: "oracle-check-unbound",
            skippedMsg: false,
          },
        ] as const;

        const oracleMatrix = yield* exhaustive({
          axes: {
            tc: badOracleCases,
          },
          prop: ({ tc }) =>
            Effect.sync(() => {
              const v = evaluateMutationUniqueness({
                schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
                sources: tc.sources,
                seamMutations: [
                  {
                    id: tc.name,
                    seam: "step_seam",
                    side: "candidate",
                    file: CAND_FILE,
                    find: "x + 1",
                    replace: "x + 2",
                    oracle: tc.oracle,
                    observation: killedObs(tc.oracle.check),
                  },
                ],
              });
              assert.isFalse(v.accepted, tc.name);
              assert.include(codesOf(v), tc.expected, tc.name);
              assert.strictEqual(
                v.seamMutations[0]?.oracleVerified,
                false,
                tc.name
              );
              if (tc.skippedMsg) {
                assert.isTrue(
                  Arr.some(v.violations, (f) =>
                    f.message.includes("skipped or todo")
                  ),
                  tc.name
                );
              }
            }),
        });
        assert.strictEqual(
          oracleMatrix._tag,
          "Passed",
          encodeTraceJson(oracleMatrix)
        );

        const obsMatrix = yield* exhaustive({
          axes: {
            kind: ["survived", "exitZero", "timedOut", "wrongCheck"] as const,
          },
          prop: ({ kind }) =>
            Effect.sync(() => {
              const oracle = oracleFor("mbt");
              let observation: SeamMutationObservation;
              let expected: string;
              if (kind === "survived") {
                observation = { killed: false, exitCode: 1 };
                expected = "mutant-survived";
              } else if (kind === "exitZero") {
                observation = { killed: true, exitCode: 0 };
                expected = "mutant-survived";
              } else if (kind === "timedOut") {
                observation = { killed: false, exitCode: 1, timedOut: true };
                expected = "oracle-timed-out";
              } else {
                observation = {
                  killed: true,
                  exitCode: 1,
                  killedBy: "unrelated check",
                };
                expected = "oracle-attribution-mismatch";
              }
              const v = evaluateMutationUniqueness({
                schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
                sources: BASE_SOURCES,
                seamMutations: [
                  {
                    id: `obs-${kind}`,
                    seam: "step_seam",
                    side: "candidate",
                    file: CAND_FILE,
                    find: "x + 1",
                    replace: "x + 2",
                    oracle,
                    observation,
                  },
                ],
              });
              assert.isFalse(v.accepted, kind);
              assert.include(codesOf(v), expected, kind);
              assert.strictEqual(v.seamMutations[0]?.oracleVerified, false);
              assert.strictEqual(v.seamMutations[0]?.killed, false);
            }),
        });
        assert.strictEqual(
          obsMatrix._tag,
          "Passed",
          encodeTraceJson(obsMatrix)
        );
      })
  );

  it.live(
    "decodes declarative proofseam.toml seam-mutation and proof-claim sections fail-closed",
    () =>
      Effect.gen(function* () {
        const unifiedToml = `[[trace-diff]]
name = "step_seam"
reference = ["node", "src/ref.ts"]
candidate = ["python3", "src/cand.py"]
rows = 1
timeout_ms = 1000
max_bytes = 4096
fields = [{ name = "ok", type = "boolean" }]
must_hit = [{ name = "hit", field = "ok", value = true }]

[[seam-mutation]]
name = "cand_offset"
seam = "step_seam"
side = "candidate"
file = "src/cand.py"
reference_file = "src/ref.ts"
candidate_file = "src/cand.py"
find = "x + 1"
replace = "x + 2"
oracle = { kind = "mbt", target = "tests/seam.mbt.test.ts", check = "seam step agrees" }
observation = { killed = true, exit_code = 1, killed_by = "seam step agrees" }

[[proof-claim]]
name = "step_gt_universal"
file = "lean/Seam.lean"
theorem = "step_gt"
claimed_scope = "universal"
`;
        const decodedToml = decodeMutationUniquenessToml(unifiedToml);
        assert.isTrue(Result.isSuccess(decodedToml));

        const verdict = evaluateMutationUniquenessTomlWithSources({
          toml: unifiedToml,
          sources: BASE_SOURCES,
          requireUniversal: true,
        });
        assert.isTrue(verdict.accepted, encodeTraceJson(verdict));
        assert.strictEqual(verdict.totals.seamMutations, 1);
        assert.strictEqual(verdict.totals.universalProofs, 1);
        assert.strictEqual(verdict.totals.verifiedOracles, 1);

        const traceRes = readTraceDeclarations(unifiedToml);
        assert.isTrue(Result.isSuccess(traceRes));

        const pairOk = validateConfigPairTexts({
          tomlText: unifiedToml,
          jsonText: JSON.stringify({ version: 1 }),
        });
        assert.isTrue(Result.isSuccess(pairOk));

        const jsonWrongFile = validateConfigPairTexts({
          tomlText: unifiedToml,
          jsonText: JSON.stringify({ version: 1, "seam-mutation": [] }),
        });
        assert.isTrue(Result.isFailure(jsonWrongFile));
        if (Result.isFailure(jsonWrongFile))
          assert.include(
            jsonWrongFile.failure.message,
            "seam-mutation belongs in proofseam.toml"
          );

        const seamOnlyBlock = `
[[seam-mutation]]
name = "cand_offset"
seam = "undeclared_seam"
side = "candidate"
file = "src/cand.py"
find = "x + 1"
replace = "x + 2"
oracle = { kind = "mbt", target = "tests/seam.mbt.test.ts", check = "seam step agrees" }
observation = { killed = true, exit_code = 1, killed_by = "seam step agrees" }
`;

        const validAbsTraceToml = `[[trace-diff]]
name = "step_seam"
reference = ["node", "src/ref.ts"]
candidate = ["python3", "src/cand.py"]
rows = 2
timeout_ms = 1000
max_bytes = 4096
fields = [{ name = "val", type = "float", comparator = "abs", epsilon = 0.1, range = { min = 0.0, max = 10.0 } }]
must_hit = [{ name = "hit", field = "val", value = 5.0, op = "gte" }]
faults = [{ name = "bump", field = "val", value = 1.0, tick = 0 }]
${seamOnlyBlock.replace('seam = "undeclared_seam"', 'seam = "step_seam"')}`;
        assert.isTrue(
          Result.isSuccess(decodeMutationUniquenessToml(validAbsTraceToml))
        );
        assert.isTrue(
          Result.isSuccess(
            decodeMutationUniquenessToml(
              validAbsTraceToml
                .replace("epsilon = 0.1", "epsilon = 6.0")
                .replace("value = 1.0", "value = 3.0")
            )
          )
        );
        assert.isTrue(
          Result.isSuccess(
            decodeMutationUniquenessToml(
              validAbsTraceToml
                .replace("rows = 2", "rows = 1")
                .replace("epsilon = 0.1", "epsilon = 3.5")
                .replace(
                  'must_hit = [{ name = "hit", field = "val", value = 5.0, op = "gte" }]',
                  'must_hit = [{ name = "hit", field = "val", value = 5.0 }]'
                )
            )
          )
        );

        const badTomls = [
          unifiedToml.replace('seam = "step_seam"', 'seam = "unknown_seam"'),
          "version = 1\n" + unifiedToml,
          unifiedToml + "\n[bogus]\na = 1\n",
          unifiedToml +
            '\n[[seam-mutation]]\nname = "cand_offset"\nseam = "step_seam"\nside = "candidate"\nfile = "src/cand.py"\nfind = "x"\nreplace = "y"\noracle = { kind = "mbt", target = "tests/seam.mbt.test.ts", check = "seam step agrees" }\n',
          `[[trace-diff]]\nname = "only_trace"\nreference = ["a"]\ncandidate = ["b"]\nrows = 1\ntimeout_ms = 100\nmax_bytes = 100\nfields = [{ name = "h", type = "boolean" }]\nmust_hit = [{ name = "m", field = "h", value = true }]\n`,
          '[[seam-mutation]]\nname = "bad_occ"\nseam = "s"\nside = "candidate"\nfile = "src/cand.py"\nfind = "x"\nreplace = "y"\noccurrence = 1.5\noracle = { kind = "mbt", target = "tests/seam.mbt.test.ts", check = "c" }\n',
          `trace-diff = [{}]\n${seamOnlyBlock}`,
          `trace-diff = []\n${seamOnlyBlock}`,
          `trace-diff = []\n[[proof-claim]]\nname = "step_gt_universal"\nfile = "lean/Seam.lean"\ntheorem = "step_gt"\nclaimed_scope = "universal"\n`,
          unifiedToml.replace(
            'must_hit = [{ name = "hit", field = "ok", value = true }]',
            "must_hit = []"
          ),
          unifiedToml.replace(
            'must_hit = [{ name = "hit", field = "ok", value = true }]',
            'must_hit = [{ name = "hit", field = "missing", value = true }]'
          ),
          unifiedToml.replace(
            'must_hit = [{ name = "hit", field = "ok", value = true }]',
            'must_hit = [{ name = "hit", field = "ok", value = "not_bool" }]'
          ),
          unifiedToml.replace(
            'must_hit = [{ name = "hit", field = "ok", value = true }]',
            'must_hit = [{ name = "hit", field = "ok", value = true, op = "gte" }]'
          ),
          validAbsTraceToml.replace("value = 5.0", "value = 0.0"),
          unifiedToml.replace(
            'fields = [{ name = "ok", type = "boolean" }]',
            'fields = [{ name = "ok", type = "boolean", comparator = "exact", epsilon = 0.1 }]'
          ),
          validAbsTraceToml.replace(", epsilon = 0.1", ""),
          validAbsTraceToml.replace("epsilon = 0.1", "epsilon = -0.1"),
          validAbsTraceToml.replace(
            'comparator = "abs", epsilon = 0.1',
            'comparator = "rel", epsilon = 1.0'
          ),
          validAbsTraceToml.replace(
            'comparator = "abs", epsilon = 0.1',
            'comparator = "angle", epsilon = 0.1'
          ),
          validAbsTraceToml.replace(
            'faults = [{ name = "bump", field = "val", value = 1.0, tick = 0 }]',
            ""
          ),
          validAbsTraceToml
            .replace("epsilon = 0.1", "epsilon = 6.0")
            .replace("value = 1.0", "value = 5.0"),
          validAbsTraceToml
            .replace("epsilon = 0.1", "epsilon = 5.0")
            .replace("value = 1.0", "value = 5.0"),
          validAbsTraceToml
            .replace("rows = 2", "rows = 1")
            .replace("epsilon = 0.1", "epsilon = 5.0")
            .replace(
              'must_hit = [{ name = "hit", field = "val", value = 5.0, op = "gte" }]',
              'must_hit = [{ name = "hit", field = "val", value = 5.0 }]'
            ),
          validAbsTraceToml
            .replace("rows = 2", "rows = 1")
            .replace("epsilon = 0.1", "epsilon = 5.0")
            .replace(
              'must_hit = [{ name = "hit", field = "val", value = 5.0, op = "gte" }]',
              'must_hit = [{ name = "hit", field = "val", value = 6.0, op = "lte" }]'
            ),
          validAbsTraceToml
            .replace("epsilon = 0.1", "epsilon = 5.0")
            .replace(
              'must_hit = [{ name = "hit", field = "val", value = 5.0, op = "gte" }]',
              'must_hit = [{ name = "lo", field = "val", value = 4.0 }, { name = "hi", field = "val", value = 6.0 }]'
            ),
          validAbsTraceToml.replace("epsilon = 0.1", "epsilon = 10.0"),
          unifiedToml.replace(
            'fields = [{ name = "ok", type = "boolean" }]',
            'fields = [{ name = "ok", type = "boolean", comparator = "bogus" }]'
          ),
        ] as const;

        const badMatrix = yield* exhaustive({
          axes: { bad: badTomls },
          prop: ({ bad }) =>
            Effect.sync(() => {
              assert.isTrue(
                Result.isFailure(decodeMutationUniquenessToml(bad)),
                bad
              );
            }),
        });
        assert.strictEqual(
          badMatrix._tag,
          "Passed",
          encodeTraceJson(badMatrix)
        );

        const wrongOwner = decodeMutationUniquenessToml(
          "version = 1\n" + unifiedToml
        );
        assert.isTrue(Result.isFailure(wrongOwner));
        if (Result.isFailure(wrongOwner)) {
          assert.include(wrongOwner.failure, "belongs in proofseam.json");
        }

        const badTraceRef = readTraceDeclarations(
          unifiedToml.replace('seam = "step_seam"', 'seam = "undeclared_seam"')
        );
        assert.isTrue(Result.isFailure(badTraceRef));
      })
  );
};
