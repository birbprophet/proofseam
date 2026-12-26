import * as A from "effect/Array";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";

export const WitnessReproFormat = "node-vitest-repro/1";
export const WitnessReproSnippet = S.Struct({
  format: S.Literal(WitnessReproFormat),
  kind: S.Literal("spec-drift"),
  subject: S.String,
  source: S.String,
});
export type WitnessReproSnippet = typeof WitnessReproSnippet.Type;

export interface SpecDriftReproInput {
  readonly name: string;
  readonly kind: string;
  readonly witness?:
    | {
        readonly input: string;
        readonly baseOutcome: string;
        readonly headOutcome: string;
      }
    | undefined;
}

const cj = (value: S.Json) => C.canonicalJson(value);
const q = (value: string) =>
  Str.replaceAll(
    "\u2029",
    "\\u2029"
  )(Str.replaceAll("\u2028", "\\u2028")(cj(value)));
const specLines = (
  name: string,
  input: string,
  baseOutcome: string,
  headOutcome: string
) => [
  `const subject = ${q(name)};`,
  `const witnessInput = ${q(input)};`,
  `const baseOutcome = ${q(baseOutcome)};`,
  `const headOutcome = ${q(headOutcome)};`,
  "const base = (_input) => baseOutcome;",
  "const head = (_input) => headOutcome;",
];

const harnessed = (
  constants: ReadonlyArray<string>,
  assertion: ReadonlyArray<string>,
  testName: string
) =>
  A.join(
    [
      'import assert from "node:assert/strict";',
      "",
      ...constants,
      "",
      "const repro = () => {",
      ...assertion,
      "};",
      "if (process.env.VITEST === undefined) repro();",
      "else {",
      '  const { test } = await import("vitest");',
      `  test(${q(testName)}, repro);`,
      "}",
    ],
    "\n"
  );

export const renderSpecDriftRepro = (
  finding: SpecDriftReproInput
): WitnessReproSnippet | undefined => {
  const witness = finding.witness;
  if (witness === undefined) return undefined;
  return {
    format: WitnessReproFormat,
    kind: "spec-drift",
    subject: finding.name,
    source: harnessed(
      specLines(
        finding.name,
        witness.input,
        witness.baseOutcome,
        witness.headOutcome
      ),
      [
        "  assert.strictEqual(",
        "    head(witnessInput),",
        "    base(witnessInput),",
        "    `${subject} diverges at ${witnessInput}: base=${baseOutcome} head=${headOutcome}`",
        "  );",
      ],
      `${finding.kind} ${finding.name}`
    ),
  };
};
