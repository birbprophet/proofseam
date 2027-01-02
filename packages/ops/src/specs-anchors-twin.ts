import * as Arr from "effect/Array";
import * as S from "effect/Schema";
import * as Str from "effect/String";

export const TwinTestRef = S.Struct({
  path: S.NonEmptyString,
  test: S.NonEmptyString,
});

export const TwinVitestReport = S.Struct({
  testResults: S.Array(
    S.Struct({
      name: S.String,
      assertionResults: S.Array(
        S.Struct({ title: S.String, status: S.String })
      ),
    })
  ),
});

export const twinTestPattern = (test: string): string => {
  const literal = Str.replace(/[.*+?^${}()|[\]\\]/gu, "\\$&")(test);
  return `(?:^| )${literal}$`;
};

export const twinVitestArgs = (input: {
  readonly path: string;
  readonly test: string;
  readonly outputFile: string;
}): ReadonlyArray<string> => [
  "test",
  "run",
  input.path,
  "--maxWorkers=1",
  "--testNamePattern",
  twinTestPattern(input.test),
  "--reporter=json",
  `--outputFile=${input.outputFile}`,
];

export const hasSinglePassingTwin = (input: {
  readonly report: typeof TwinVitestReport.Type;
  readonly suitePath: string;
  readonly test: string;
}): boolean => {
  const matches = Arr.flatMap(input.report.testResults, (suite) =>
    suite.name === input.suitePath
      ? Arr.filter(suite.assertionResults, (a) => a.title === input.test)
      : []
  );
  return matches.length === 1 && matches[0]?.status === "passed";
};
