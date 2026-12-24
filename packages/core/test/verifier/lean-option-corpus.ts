import * as Arr from "effect/Array";

const SAFE = [
  ["autoImplicit", "false"],
  ["relaxedAutoImplicit", "false"],
  ["linter.unusedVariables", "false"],
  ["linter.unusedVariables.funArgs", "true"],
  ["pp.all", "true"],
  ["format.unicode", "false"],
] as const;
const UNSAFE = [
  ["autoImplicit", "true"],
  ["relaxedAutoImplicit", "true"],
  ["debug.skipKernelTC", "true"],
  ["compiler.extract_closed", "false"],
  ["trustCompiler", "true"],
  ["sorry", "true"],
  ["warn.sorry", "false"],
  ["warningAsError", "false"],
  ["maxHeartbeats", "0"],
  ["maxRecDepth", "100000"],
  ["synthInstance.maxHeartbeats", "0"],
  ["pp.maxSteps", "1000000"],
  ["format.width", "9"],
  ["trace.Meta.synthInstance", "true"],
  ["linter", "false"],
  ["autoImplicit.linter.x", "false"],
  ["unknownOption", "false"],
  ["linter.unusedVariables", '"false"'],
  ["«autoImplicit»", "false"],
] as const;
export const ALL = [
  ...Arr.map(SAFE, ([name, value]) => ({ name, value, safe: true })),
  ...Arr.map(UNSAFE, ([name, value]) => ({ name, value, safe: false })),
];
export const GAPS = [
  " ",
  "\n  ",
  "/- autoImplicit false -/",
  " /- /- nested -/ linter.all false -/ ",
  " -- autoImplicit false\n",
] as const;
export const FORMS = ["command", "scoped", "term", "tactic"] as const;
export const place = ({
  form,
  option,
}: {
  readonly form: (typeof FORMS)[number];
  readonly option: string;
}) =>
  ({
    command: `${option}\ntheorem Main.ok : 1 = 1 := rfl\n`,
    scoped: `${option} in\ntheorem Main.ok : 1 = 1 := rfl\n`,
    term: `theorem Main.ok : 1 = 1 := ${option} in rfl\n`,
    tactic: `theorem Main.ok : 1 = 1 := by\n  ${option} in rfl\n`,
  })[form];
