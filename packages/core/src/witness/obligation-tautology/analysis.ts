import * as A from "effect/Array";
import * as Order from "effect/Order";

import { asJsNode } from "../ast-walker.ts";
import { parseSourceSync } from "../js-parse.ts";
import { canTriggerObligation } from "../obligation-helpers.ts";
import * as X from "../obligation-syntax.ts";
import type { AstNode } from "../obligation-values.ts";
import { runProgram } from "./program.ts";
import {
  type AnalysisInput,
  type BudgetState,
  type ObligationFinding,
  sharedConst,
} from "./shared.ts";

const { DEFAULT_WORK_LIMIT } = sharedConst;

const analyzeProgram = (
  input: AnalysisInput,
  budgetState: BudgetState,
  findings: Map<AstNode, ObligationFinding>,
  unresolved: Map<AstNode, ObligationFinding>
): ReadonlyArray<ObligationFinding> => {
  const {
    parsed,
    source,
    workLimit = DEFAULT_WORK_LIMIT,
    copiesEagerly = false,
  } = input;
  if (Number.isNaN(workLimit))
    return [{ kind: "unresolved", offset: 0, refusal: true }];
  if (parsed.internalFailure)
    return [{ kind: "unresolved", offset: 0, refusal: true }];
  if (parsed.errors.length > 0) return [{ kind: "unresolved", offset: 0 }];
  const program: AstNode = asJsNode({ ...parsed.program });
  const unhandled = X.findUnhandledObligationNodes(program);
  if (unhandled.length > 0)
    return A.sort(
      A.map(unhandled, (u): ObligationFinding => ({
        kind: "unresolved",
        offset: u.start ?? 0,
      })),
      Order.mapInput(Order.Number, (f: ObligationFinding) => f.offset)
    );
  if (!canTriggerObligation(program)) return [];
  runProgram({
    program,
    source,
    workLimit,
    copiesEagerly,
    budgetState,
    findings,
    unresolved,
  });
  return [];
};

const captureFailure = (run: () => void): ReadonlyArray<ObligationFinding> => {
  try {
    run();
    return [];
  } catch {
    return [{ kind: "unresolved", offset: 0 }];
  }
};

export const analyzeObligations = (
  input: AnalysisInput
): ReadonlyArray<ObligationFinding> => {
  const findings = new Map<AstNode, ObligationFinding>();
  const unresolved = new Map<AstNode, ObligationFinding>();
  const budgetState: BudgetState = { hit: undefined, offset: 0 };
  let preflight: ReadonlyArray<ObligationFinding> = [];
  const aborted = captureFailure(() => {
    preflight = analyzeProgram(input, budgetState, findings, unresolved);
  });
  const failures = A.map(aborted, (failure): ObligationFinding =>
    budgetState.hit !== undefined
      ? { ...failure, offset: budgetState.offset, budget: budgetState.hit }
      : { ...failure, refusal: true }
  );
  return A.sort(
    [...preflight, ...failures, ...findings.values(), ...unresolved.values()],
    Order.mapInput(Order.Number, (f: ObligationFinding) => f.offset)
  );
};
export const detectTautologicalObligations = (input: {
  readonly filename: string;
  readonly source: string;
  readonly workLimit?: number | undefined;
  readonly copiesEagerly?: boolean | undefined;
}): ReadonlyArray<ObligationFinding> =>
  analyzeObligations({ ...input, parsed: parseSourceSync(input) });
