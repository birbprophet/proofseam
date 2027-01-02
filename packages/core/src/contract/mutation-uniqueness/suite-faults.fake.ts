import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import {
  applyExactFault,
  evaluateMutationUniqueness,
  evaluateMutationUniquenessJson,
  evaluateMutationUniquenessWithSources,
  MAX_MUTATION_UNIQUENESS_FAULTS,
  MAX_MUTATION_UNIQUENESS_SOURCE_CHARS,
  MUTATION_UNIQUENESS_SCHEMA_VERSION,
  type MutationUniquenessInput,
} from "../mutation-uniqueness.ts";
import { encodeTraceJson } from "../transcript.ts";

const FILE_A = "src/math.ts";
const SOURCE_A = [
  "export function clampFee(amount: number, cap: number): number {",
  "  const min = 10;",
  "  if (amount < min) return min;",
  "  if (amount > cap) return cap;",
  "  return amount;",
  "}",
  "",
].join("\n");

const codesOf = (v: ReturnType<typeof evaluateMutationUniqueness>) =>
  Arr.dedupe(Arr.map(v.violations, (f) => f.code));

export const registerFaultUniquenessSuite = (): void => {
  it.live(
    "rejects no-op, byte-identical, duplicate, missing, and ambiguous planted faults deterministically",
    () =>
      Effect.gen(function* () {
        const cleanInput: MutationUniquenessInput = {
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          sources: [{ path: FILE_A, content: SOURCE_A }],
          faults: [
            {
              id: "raise-min",
              file: FILE_A,
              find: "const min = 10;",
              replace: "const min = 11;",
            },
            {
              id: "flip-cap",
              file: FILE_A,
              find: "amount > cap",
              replace: "amount >= cap",
            },
          ],
        };
        const clean = evaluateMutationUniqueness(cleanInput);
        assert.isTrue(clean.accepted, encodeTraceJson(clean));
        assert.strictEqual(clean.totals.faults, 2);
        assert.strictEqual(clean.totals.uniqueMutatedOutputs, 2);
        assert.strictEqual(clean.totals.violations, 0);

        const reversed = evaluateMutationUniqueness({
          ...cleanInput,
          faults: Arr.reverse(cleanInput.faults ?? []),
        });
        assert.strictEqual(reversed.inputDigest, clean.inputDigest);
        assert.strictEqual(reversed.sourcesDigest, clean.sourcesDigest);
        assert.strictEqual(reversed.verdictDigest, clean.verdictDigest);

        const byteIdentical = yield* checkTape({
          seed: 6621,
          runs: 32,
          gen: (t) => [t.next(), t.next()] as const,
          prop: ([a, b]) =>
            Effect.sync(() => {
              const targetVal = 10 + ((a >>> 0) % 50);
              const mutantVal = targetVal + 1 + ((b >>> 0) % 20);
              const src = `export const limit = ${String(targetVal)};\n`;
              const v = evaluateMutationUniqueness({
                schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
                sources: [{ path: FILE_A, content: src }],
                faults: [
                  {
                    id: "narrow",
                    file: FILE_A,
                    find: `= ${String(targetVal)}`,
                    replace: `= ${String(mutantVal)}`,
                  },
                  {
                    id: "wide-same-bytes",
                    file: FILE_A,
                    find: `limit = ${String(targetVal)};`,
                    replace: `limit = ${String(mutantVal)};`,
                  },
                ],
              });
              assert.isFalse(v.accepted);
              assert.include(codesOf(v), "duplicate-mutated-output");
              assert.strictEqual(v.totals.uniqueMutatedOutputs, 1);
            }),
        });
        assert.strictEqual(
          byteIdentical._tag,
          "Passed",
          encodeTraceJson(byteIdentical)
        );

        const failureCases = {
          empty: {
            input: { schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION },
            expected: "empty-input",
          },
          noopIdentical: {
            input: {
              schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
              sources: [{ path: FILE_A, content: SOURCE_A }],
              faults: [
                {
                  id: "same",
                  file: FILE_A,
                  find: "const min = 10;",
                  replace: "const min = 10;",
                },
              ],
            },
            expected: "noop-fault",
          },
          noopWhitespace: {
            input: {
              schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
              sources: [{ path: FILE_A, content: SOURCE_A }],
              faults: [
                {
                  id: "ws",
                  file: FILE_A,
                  find: "const min = 10;",
                  replace: "  const min = 10;  ",
                },
              ],
            },
            expected: "noop-fault",
          },
          duplicateSpec: {
            input: {
              schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
              sources: [{ path: FILE_A, content: SOURCE_A }],
              faults: [
                {
                  id: "a",
                  file: FILE_A,
                  find: "const min = 10;",
                  replace: "const min = 11;",
                },
                {
                  id: "b",
                  file: FILE_A,
                  find: "const min = 10;",
                  replace: "const min = 11;",
                },
              ],
            },
            expected: "duplicate-fault-spec",
          },
          duplicateId: {
            input: {
              schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
              sources: [{ path: FILE_A, content: SOURCE_A }],
              faults: [
                {
                  id: "dup",
                  file: FILE_A,
                  find: "const min = 10;",
                  replace: "const min = 11;",
                },
                {
                  id: "dup",
                  file: FILE_A,
                  find: "amount > cap",
                  replace: "amount >= cap",
                },
              ],
            },
            expected: "duplicate-fault-id",
          },
          missingTarget: {
            input: {
              schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
              sources: [{ path: FILE_A, content: SOURCE_A }],
              faults: [
                {
                  id: "miss",
                  file: FILE_A,
                  find: "nonexistentToken",
                  replace: "otherToken",
                },
              ],
            },
            expected: "target-missing",
          },
          ambiguousTarget: {
            input: {
              schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
              sources: [{ path: FILE_A, content: SOURCE_A }],
              faults: [
                {
                  id: "ambig",
                  file: FILE_A,
                  find: "return ",
                  replace: "return 0 + ",
                },
              ],
            },
            expected: "ambiguous-target",
          },
          occurrenceOutOfRange: {
            input: {
              schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
              sources: [{ path: FILE_A, content: SOURCE_A }],
              faults: [
                {
                  id: "oor",
                  file: FILE_A,
                  find: "return ",
                  replace: "return 0 + ",
                  occurrence: 9,
                },
              ],
            },
            expected: "occurrence-out-of-range",
          },
          missingSource: {
            input: {
              schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
              sources: [{ path: FILE_A, content: null }],
              faults: [
                {
                  id: "nosrc",
                  file: FILE_A,
                  find: "const min = 10;",
                  replace: "const min = 11;",
                },
              ],
            },
            expected: "source-missing",
          },
          duplicateSource: {
            input: {
              schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
              sources: [
                { path: FILE_A, content: SOURCE_A },
                { path: FILE_A, content: SOURCE_A },
              ],
              faults: [
                {
                  id: "dupsrc",
                  file: FILE_A,
                  find: "const min = 10;",
                  replace: "const min = 11;",
                },
              ],
            },
            expected: "duplicate-source-path",
          },
        };

        const matrix = yield* exhaustive({
          axes: {
            name: [
              "empty",
              "noopIdentical",
              "noopWhitespace",
              "duplicateSpec",
              "duplicateId",
              "missingTarget",
              "ambiguousTarget",
              "occurrenceOutOfRange",
              "missingSource",
              "duplicateSource",
            ] as const,
          },
          prop: ({ name }) =>
            Effect.sync(() => {
              const entry = failureCases[name];
              assert.isDefined(entry);
              const v = evaluateMutationUniqueness(entry.input);
              assert.isFalse(v.accepted, name);
              assert.include(codesOf(v), entry.expected, name);
            }),
        });
        assert.strictEqual(matrix._tag, "Passed", encodeTraceJson(matrix));

        const disambiguated = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          sources: [{ path: FILE_A, content: SOURCE_A }],
          faults: [
            {
              id: "ret-0",
              file: FILE_A,
              find: "return ",
              replace: "return 1 + ",
              occurrence: 0,
            },
            {
              id: "ret-1",
              file: FILE_A,
              find: "return ",
              replace: "return 1 + ",
              occurrence: 1,
            },
          ],
        });
        assert.isTrue(disambiguated.accepted, encodeTraceJson(disambiguated));
        assert.strictEqual(disambiguated.totals.uniqueMutatedOutputs, 2);

        const direct = applyExactFault({
          source: SOURCE_A,
          find: "const min = 10;",
          replace: "const min = 12;",
        });
        assert.isTrue(direct.applied);
        assert.strictEqual(direct.matchCount, 1);

        const proto = evaluateMutationUniquenessJson(
          `{"__proto__":{"polluted":true},"schemaVersion":"${MUTATION_UNIQUENESS_SCHEMA_VERSION}"}`
        );
        assert.isFalse(proto.accepted);
        assert.include(codesOf(proto), "prototype-pollution");

        const oversizedFaults = evaluateMutationUniqueness({
          schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
          sources: [{ path: FILE_A, content: SOURCE_A }],
          faults: Arr.makeBy(MAX_MUTATION_UNIQUENESS_FAULTS + 1, (i) => ({
            id: `f-${String(i)}`,
            file: FILE_A,
            find: "10",
            replace: String(i + 20),
          })),
        });
        assert.isFalse(oversizedFaults.accepted);
        assert.include(codesOf(oversizedFaults), "oversized-input");

        const oversizedSource = evaluateMutationUniquenessWithSources({
          input: {
            schemaVersion: MUTATION_UNIQUENESS_SCHEMA_VERSION,
            faults: [
              {
                id: "big",
                file: FILE_A,
                find: "a",
                replace: "b",
              },
            ],
          },
          sources: [
            {
              path: FILE_A,
              content: Str.repeat(MAX_MUTATION_UNIQUENESS_SOURCE_CHARS + 1)(
                "a"
              ),
            },
          ],
        });
        assert.isFalse(oversizedSource.accepted);
        assert.include(codesOf(oversizedSource), "oversized-input");
      })
  );
};
