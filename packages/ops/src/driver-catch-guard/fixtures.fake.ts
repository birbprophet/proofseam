import * as Arr from "effect/Array";
import * as Result from "effect/Result";

import { scanLean } from "./scan.ts";

export const PRELUDE = `def die (s : String) : IO α := throw <| IO.userError s
def unresolved (what : String) : Meta.MetaM α := throw <| Exception.error .missing <| .tagged \`runtime.maxHeartbeats m!"{what} unresolved"
`;

export const reasons = (lean: string): ReadonlyArray<string> => {
  const scanned = scanLean(lean);
  return Result.isFailure(scanned)
    ? [scanned.failure]
    : Arr.map(scanned.success, ({ reason }) => reason);
};

export const helper = (body: string): string =>
  `${PRELUDE}def helper (m : Meta.MetaM Bool) : Meta.MetaM Bool := do\n${body}\n`;

export const isClosed = (lean: string): boolean => reasons(lean).length === 0;

export const NAMES = {
  die: 'die "stopped"',
  unresolved: 'unresolved "search"',
  throw: "throw e",
  pure: "pure .bad",
  saveState: "throw e",
  other: "throw e",
};

export const HOLES = {
  string: (term: string) => `IO.println s!"a {${term}} b"`,
  message: (term: string) => `throwError m!"{${term}}"`,
  format: (term: string) => `log f!"{${term}}"`,
  bare: (term: string) => `throwError "a {${term}} b"`,
  later: (term: string) => `IO.println s!"{x} \\{ {f "}"} {${term}}"`,
  wrapped: (term: string) => `IO.println s!"{\n    ${term}\n  }"`,
  nested: (term: string) => `IO.println s!"{s!"{${term}}"}"`,
  deep: (term: string) => `IO.println s!"{f (m!"{x}{g s!"{${term}}"}")}"`,
};
