import * as Arr from "effect/Array";

const SAFE = [
  ["autoImplicit", "false"],
  ["relaxedAutoImplicit", "false"],
  ["linter.unusedVariables", "false"],
  ["linter.unusedVariables.funArgs", "true"],
  ["pp.all", "true"],
  ["format.unicode", "false"],
  ["maxHeartbeats", "200000"],
  ["maxHeartbeats", "1000000"],
  ["maxRecDepth", "1000"],
  ["maxRecDepth", "10000"],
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
  ["maxHeartbeats", "1000001"],
  ["maxHeartbeats", "99999999999999999999999999"],
  ["maxHeartbeats", "0200000"],
  ["maxHeartbeats", "0x10"],
  ["maxHeartbeats", "200_000"],
  ["maxHeartbeats", "true"],
  ["maxHeartbeats", '"200000"'],
  ["«maxHeartbeats»", "200000"],
  ["maxRecDepth", "0"],
  ["maxRecDepth", "10001"],
  ["maxRecDepth", "false"],
  ["maxRecDepth", "100000"],
  ["synthInstance.maxHeartbeats", "0"],
  ["synthInstance.maxHeartbeats", "200000"],
  ["synthInstance.maxSize", "128"],
  ["autoImplicit", "0"],
  ["linter.maxHeartbeats", "5"],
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
