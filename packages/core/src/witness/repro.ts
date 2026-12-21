import * as A from "effect/Array";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../contract/index.ts";

export const WitnessReproFormat = "node-vitest-repro/1";
export const WitnessReproSnippet = S.Struct({
  format: S.Literal(WitnessReproFormat),
  kind: S.Literals([
    "spec-drift",
    "surface-b-counterexample",
    "surface-b-vacuity",
  ]),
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

export interface SurfaceBVacuityReproInput {
  readonly report: C.VacuityReport;
  readonly minimumKillPercent?: number | undefined;
}

const cj = (value: S.Json) => C.canonicalJson(value);
const q = (value: string) =>
  Str.replaceAll(
    "\u2029",
    "\\u2029"
  )(Str.replaceAll("\u2028", "\\u2028")(cj(value)));
const frozenJson = (value: S.Json) =>
  `Object.freeze(JSON.parse(${q(cj(value))}))`;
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

const witnessLine = (witness: C.WitnessEnvelope) =>
  `const witness = ${frozenJson(witness)};`;

const counterexampleBody = (
  witness: C.WitnessEnvelope,
  paired: boolean
): ReadonlyArray<string> => {
  if (paired)
    return [
      "const implementationUnderTest = (_input) => witness.observed;",
      "const expected = (_input) => witness.expected;",
    ];
  if (witness.kind === "trace")
    return [
      "const implementationUnderTest = (_input) => ({",
      "  property: witness.property,",
      "  events: witness.events,",
      "});",
    ];
  return [
    "const implementationUnderTest = (_input) => ({",
    "  property: witness.property,",
    "  observed: witness.observed,",
    "});",
  ];
};

export const renderSurfaceBCounterexampleRepro = (
  witness: C.WitnessEnvelope
): WitnessReproSnippet => {
  const subject = `${witness.seamId}/${witness.property}`;
  const constants = [
    witnessLine(witness),
    witness.kind === "counterexample"
      ? "const witnessInput = witness.input;"
      : "const witnessInput = witness.initialState;",
  ];
  const paired =
    witness.kind === "counterexample" &&
    witness.expected !== undefined &&
    witness.observed !== undefined;
  const body = counterexampleBody(witness, paired);
  const assertion = paired
    ? [
        "  assert.deepStrictEqual(",
        "    implementationUnderTest(witnessInput),",
        "    expected(witnessInput),",
        "    `Surface B counterexample ${witness.seamId}/${witness.property} diverges at ${JSON.stringify(witnessInput)}`",
        "  );",
      ]
    : [
        "  assert.strictEqual(",
        "    implementationUnderTest(witnessInput),",
        "    undefined,",
        "    `Surface B ${witness.kind} witness ${witness.seamId}/${witness.property} must stop reproducing`",
        "  );",
      ];
  return {
    format: WitnessReproFormat,
    kind: "surface-b-counterexample",
    subject,
    source: harnessed(
      [...constants, ...body],
      assertion,
      `Surface B ${subject}`
    ),
  };
};

export const renderSurfaceBVacuityRepro = ({
  report,
  minimumKillPercent = 90,
}: SurfaceBVacuityReproInput): WitnessReproSnippet => {
  if (
    !Number.isSafeInteger(minimumKillPercent) ||
    minimumKillPercent < 0 ||
    minimumKillPercent > 100
  )
    throw new RangeError("minimumKillPercent must be an integer from 0 to 100");
  const encoded = {
    candidateId: report.candidateId,
    preAndPostSat: report.preAndPostSat,
    preAndNotPostSat: report.preAndNotPostSat,
    mutantsTotal: report.mutantsTotal,
    mutantsKilled: report.mutantsKilled,
  };
  return {
    format: WitnessReproFormat,
    kind: "surface-b-vacuity",
    subject: report.candidateId,
    source: harnessed(
      [
        `const report = ${frozenJson(encoded)};`,
        `const minimumKillPercent = ${String(minimumKillPercent)};`,
        "const nonVacuous = (r) =>",
        "  r.preAndPostSat &&",
        "  r.preAndNotPostSat &&",
        "  Number.isSafeInteger(r.mutantsTotal) &&",
        "  Number.isSafeInteger(r.mutantsKilled) &&",
        "  r.mutantsTotal > 0 &&",
        "  r.mutantsKilled >= 0 &&",
        "  r.mutantsKilled <= r.mutantsTotal &&",
        "  BigInt(r.mutantsKilled) * 100n >=",
        "    BigInt(r.mutantsTotal) * BigInt(minimumKillPercent);",
      ],
      [
        "  assert.strictEqual(",
        "    nonVacuous(report),",
        "    true,",
        "    `Surface B vacuity report ${report.candidateId} must become non-vacuous`",
        "  );",
      ],
      `Surface B vacuity ${report.candidateId}`
    ),
  };
};
