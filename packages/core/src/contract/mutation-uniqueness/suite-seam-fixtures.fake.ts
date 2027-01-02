import * as Arr from "effect/Array";

import type {
  evaluateMutationUniqueness,
  MutationUniquenessSource,
  OracleKind,
  SeamMutationObservation,
} from "../mutation-uniqueness.ts";

export const REF_FILE = "src/ref.ts";
export const CAND_FILE = "src/cand.py";
export const MBT_ORACLE = "tests/seam.mbt.test.ts";
export const PROP_ORACLE = "tests/seam.prop.test.ts";
export const SPOCK_ORACLE = "formal/seam.spock";
const LEAN_FILE = "lean/Seam.lean";

const REF_SRC = "export const step = (x: number) => x + 1;\n";
export const CAND_SRC = "def step(x):\n    return x + 1\n";
const MBT_SRC =
  'import { it } from "@effect/vitest";\nit.live("seam step agrees", () => {});\n';
const PROP_SRC =
  'import { it } from "@effect/vitest";\nit.effect("step monotonicity", () => {});\n';
const SPOCK_SRC =
  "model seam_run {\n  invariant step_positive { count > 0 }\n}\n";
const LEAN_SRC = "theorem step_gt (x : Nat) : x + 1 > x := by omega\n";

export const BASE_SOURCES: ReadonlyArray<MutationUniquenessSource> = [
  { path: REF_FILE, content: REF_SRC },
  { path: CAND_FILE, content: CAND_SRC },
  { path: MBT_ORACLE, content: MBT_SRC },
  { path: PROP_ORACLE, content: PROP_SRC },
  { path: SPOCK_ORACLE, content: SPOCK_SRC },
  { path: LEAN_FILE, content: LEAN_SRC },
];

export const oracleFor = (kind: OracleKind) => {
  if (kind === "mbt")
    return { kind, target: MBT_ORACLE, check: "seam step agrees" };
  if (kind === "property")
    return { kind, target: PROP_ORACLE, check: "step monotonicity" };
  return { kind, target: SPOCK_ORACLE, check: "State::step_positive" };
};

export const killedObs = (check: string): SeamMutationObservation => ({
  killed: true,
  exitCode: 1,
  killedBy: check,
});

export const codesOf = (v: ReturnType<typeof evaluateMutationUniqueness>) =>
  Arr.dedupe(Arr.map(v.violations, (f) => f.code));
