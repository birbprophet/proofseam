import * as Arr from "effect/Array";
import * as S from "effect/Schema";
import * as Str from "effect/String";

export const Test = S.Struct({
  title: S.String,
  mode: S.String,
  fails: S.Boolean,
  contextSafe: S.Boolean,
});
export type Test = typeof Test.Type;
export interface Reference {
  readonly file: string;
  readonly at: string;
  readonly name: string | undefined;
}

const pattern = (name: string) => {
  const literal = Str.replace(/[.*+?^${}()|[\]\\]/gu, "\\$&")(name);
  return new RegExp(
    `(?:^| > )${Str.replaceAll(" ", "(?: >)? ")(literal)}$`,
    "u"
  );
};

export const referenceProblems = ({
  references,
  files,
}: {
  readonly references: ReadonlyArray<Reference>;
  readonly files: ReadonlyMap<string, ReadonlyArray<Test>>;
}): ReadonlyArray<string> => {
  const patterns = new Map<string, RegExp>();
  return Arr.flatMap(references, ({ at, file, name }) => {
    if (name === undefined || Str.trim(name) === "")
      return [`${at}: missing test name`];
    const tests = files.get(file);
    const label = `${at}: "${name}" in ${file}`;
    if (tests === undefined) return [`${label}: unresolved suite`];
    const probe = patterns.get(name) ?? pattern(name);
    patterns.set(name, probe);
    const matches = Arr.filter(tests, ({ title }) => probe.test(title));
    const [test] = matches;
    if (test === undefined) return [`${label}: no match`];
    if (matches.length !== 1) return [`${label}: ${matches.length} matches`];
    if (test.fails || test.mode !== "run")
      return [`${label}: ${test.fails ? "fails" : test.mode}`];
    if (!test.contextSafe) return [`${label}: cannot rule out runtime skip`];
    return [];
  });
};
