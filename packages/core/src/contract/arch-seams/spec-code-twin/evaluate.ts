import * as Arr from "effect/Array";
import * as R from "effect/Result";
import * as Str from "effect/String";

import type { SeamRec } from "../../seam-value.ts";
import { parseStrictJson } from "../../strict-json.ts";
import { sha256Digest } from "../../text.ts";
import type {
  ArchSeamFinding,
  SpecCodeTwinSeamDecl,
  SpockContractClauseKind,
  SpockTraceObservation,
  TwinReceiptObservation,
} from "../schema.ts";
import { MAX_ARCH_SEAM_TRACE_STEPS } from "../schema.ts";
import { isRec, twinCodeOps } from "./code-inspect.ts";
import { type EvalValue, spockEvalOps, toEvalValue } from "./spock-eval.ts";
import { isTrivialContract, parseSpockSpec } from "./spock-parse.ts";

const { extractCodeSymbols, inspectTwinTestAst } = twinCodeOps;
const { evaluateSpockExpr } = spockEvalOps;

const stripActionQualifier = (action: string): string => {
  const parts = Str.split("::")(action);
  return parts[parts.length - 1] ?? action;
};

export const evaluateSpecCodeTwinSeam = (input: {
  readonly decl: SpecCodeTwinSeamDecl;
  readonly sourceMap: ReadonlyMap<string, string | null>;
  readonly observedCommits: ReadonlyMap<string, string>;
  readonly twinReceipts: ReadonlyArray<TwinReceiptObservation>;
  readonly spockTraces: ReadonlyArray<SpockTraceObservation>;
}): ReadonlyArray<ArchSeamFinding> => {
  const { decl, sourceMap } = input;
  const findings: Array<ArchSeamFinding> = [];
  const push = (
    code: ArchSeamFinding["code"],
    message: string,
    target?: string
  ) =>
    findings.push({
      code,
      seamKind: "spec-code-twin",
      seamName: decl.name,
      ...(target === undefined ? {} : { target }),
      message,
    });

  const specSrc = sourceMap.get(decl.spec);
  const codeSrc = sourceMap.get(decl.code);
  const twinSrc = sourceMap.get(decl.twin_test_path);
  const traceSrc = sourceMap.get(decl.trace);

  if (specSrc === undefined || specSrc === null)
    push("missing-source", `Missing Spock spec file: ${decl.spec}`, decl.spec);
  if (codeSrc === undefined || codeSrc === null)
    push("missing-source", `Missing code file: ${decl.code}`, decl.code);
  if (twinSrc === undefined || twinSrc === null)
    push(
      "missing-source",
      `Missing twin test file: ${decl.twin_test_path}`,
      decl.twin_test_path
    );
  if (traceSrc === undefined || traceSrc === null)
    push("missing-source", `Missing trace file: ${decl.trace}`, decl.trace);

  if (codeSrc !== undefined && codeSrc !== null) {
    if (decl.synced_sha256 !== undefined) {
      const actualSha = sha256Digest(codeSrc);
      if (actualSha !== decl.synced_sha256) {
        push(
          "sync-digest-mismatch",
          `Code SHA-256 ${actualSha} disagrees with synced_sha256 ${decl.synced_sha256}`,
          decl.code
        );
      }
    }
    if (decl.synced_commit !== undefined) {
      const observedCommit = input.observedCommits.get(decl.code);
      if (
        observedCommit === undefined ||
        observedCommit !== decl.synced_commit
      ) {
        push(
          "sync-commit-mismatch",
          `Code commit ${observedCommit ?? "<missing>"} disagrees with synced_commit ${decl.synced_commit}`,
          decl.code
        );
      }
    }
    const codeSymbols = extractCodeSymbols(decl.code, codeSrc);
    if (R.isFailure(codeSymbols)) {
      push(
        "missing-code-symbol",
        `Unable to parse code file ${decl.code}: ${codeSymbols.failure}`,
        decl.code
      );
    } else {
      for (const sym of decl.symbols) {
        if (!codeSymbols.success.has(sym)) {
          push(
            "missing-code-symbol",
            `Declared symbol '${sym}' not found in ${decl.code}`,
            decl.code
          );
        }
      }
    }
  }

  if (twinSrc !== undefined && twinSrc !== null) {
    const twin = inspectTwinTestAst(twinSrc, decl.twin_test_name);
    if (R.isFailure(twin)) {
      push(
        "missing-twin-test",
        `Unable to parse twin test file ${decl.twin_test_path}: ${twin.failure}`,
        decl.twin_test_path
      );
    } else {
      if (twin.success.matches === 0) {
        push(
          "missing-twin-test",
          `Exact twinTestRef '${decl.twin_test_name}' not found in ${decl.twin_test_path}`,
          decl.twin_test_path
        );
      } else if (twin.success.matches > 1) {
        push(
          "ambiguous-twin-test",
          `Duplicate twinTestRef '${decl.twin_test_name}' (${String(twin.success.matches)} matches) in ${decl.twin_test_path}`,
          decl.twin_test_path
        );
      } else if (twin.success.skippedMatches > 0) {
        push(
          "skipped-twin-test",
          `twinTestRef '${decl.twin_test_name}' is skipped, todo, or .only in ${decl.twin_test_path}`,
          decl.twin_test_path
        );
      }
    }
  }

  for (const receipt of input.twinReceipts) {
    if (
      receipt.path === decl.twin_test_path &&
      receipt.test === decl.twin_test_name
    ) {
      if (receipt.status !== "passed" || receipt.matches !== 1) {
        push(
          "twin-receipt-failed",
          `Twin test receipt for '${decl.twin_test_name}' reported status=${receipt.status}, matches=${String(receipt.matches)}`,
          decl.twin_test_path
        );
      }
    }
  }

  for (const spockObs of input.spockTraces) {
    if (spockObs.seamName === decl.name && !spockObs.ok) {
      push(
        "spock-trace-refused",
        spockObs.message ?? `Spock trace check failed for seam ${decl.name}`,
        decl.trace
      );
    }
  }

  if (specSrc === undefined || specSrc === null) return findings;
  const parsedSpec = parseSpockSpec(specSrc);
  if (R.isFailure(parsedSpec)) {
    push("invalid-spock-spec", parsedSpec.failure, decl.spec);
    return findings;
  }
  const spec = parsedSpec.success;
  if (!spec.models.has(decl.model)) {
    push(
      "missing-spock-model",
      `Spock model '${decl.model}' not found in ${decl.spec}`,
      decl.spec
    );
  }
  const presentClauseKinds = new Set<SpockContractClauseKind>(
    Arr.map(spec.allClauses, (c) => c.kind)
  );
  if (decl.require_contracts !== undefined) {
    for (const reqKind of decl.require_contracts) {
      if (!presentClauseKinds.has(reqKind)) {
        push(
          "missing-spock-contract",
          `Spock spec ${decl.spec} is missing required '${reqKind}' contract clause`,
          decl.spec
        );
      }
    }
  } else if (spec.allClauses.length === 0) {
    push(
      "missing-spock-contract",
      `Spock spec ${decl.spec} declares no requires/ensures/guarantees contract clauses`,
      decl.spec
    );
  }

  for (const clause of spec.allClauses) {
    if (isTrivialContract(clause.tokens)) {
      push(
        "trivial-spock-contract",
        `Spock ${clause.kind} clause is trivially 'true'`,
        decl.spec
      );
    }
  }

  if (traceSrc === undefined || traceSrc === null) return findings;
  const lines = Arr.filter(
    Str.split(traceSrc, /\r?\n/u),
    (ln) => Str.trim(ln) !== ""
  );
  if (lines.length === 0) {
    push("invalid-trace", `Trace file ${decl.trace} is empty`, decl.trace);
    return findings;
  }
  if (lines.length > MAX_ARCH_SEAM_TRACE_STEPS) {
    push(
      "invalid-trace",
      `Trace file ${decl.trace} exceeds maximum steps (${String(MAX_ARCH_SEAM_TRACE_STEPS)})`,
      decl.trace
    );
    return findings;
  }

  const globalGuarantees = Arr.filter(
    spec.allClauses,
    (c) => c.kind === "guarantees" && c.actionName === null
  );
  let prevState: SeamRec | undefined;

  for (let idx = 0; idx < lines.length; idx += 1) {
    const rawLine = lines[idx] ?? "";
    const parsedRow = parseStrictJson(rawLine);
    if (R.isFailure(parsedRow) || !isRec(parsedRow.success)) {
      push(
        "invalid-trace",
        `Trace step ${String(idx)} in ${decl.trace} is not a valid JSON object`,
        decl.trace
      );
      return findings;
    }
    const row = parsedRow.success;
    const rawAction = row["action"];
    const rawState = row["state"];
    const rawArgs = row["args"];
    if (typeof rawAction !== "string" || !isRec(rawState)) {
      push(
        "invalid-trace",
        `Trace step ${String(idx)} requires string 'action' and object 'state'`,
        decl.trace
      );
      return findings;
    }
    for (const field of spec.structFields) {
      if (!Object.hasOwn(rawState, field)) {
        push(
          "trace-missing-state-field",
          `Trace step ${String(idx)} missing Spock struct field '${field}'`,
          decl.trace
        );
      }
    }
    const actionKey = stripActionQualifier(rawAction);
    const actionDecl = spec.actions.get(actionKey);
    if (actionDecl === undefined) {
      push(
        "trace-unknown-action",
        `Trace step ${String(idx)} references unknown Spock action '${rawAction}'`,
        decl.trace
      );
    } else {
      const paramMap = new Map<string, EvalValue>();
      if (Arr.isArray(rawArgs)) {
        for (let p = 0; p < actionDecl.params.length; p += 1) {
          const pName = actionDecl.params[p];
          if (pName === undefined || p >= rawArgs.length) continue;
          const valRes = toEvalValue(rawArgs[p]);
          if (R.isSuccess(valRes)) paramMap.set(pName, valRes.success);
        }
      }
      const effectivePrev = prevState ?? rawState;
      for (const clause of actionDecl.clauses) {
        if (clause.kind === "requires" && prevState === undefined) continue;
        const evalRes = evaluateSpockExpr(clause.tokens, {
          prev: effectivePrev,
          next: rawState,
          params: paramMap,
          defaultState: clause.kind === "requires" ? "prev" : "next",
        });
        if (R.isFailure(evalRes)) {
          push(
            "unparseable-spock-contract",
            `Step ${String(idx)} (${rawAction}) ${clause.kind} error: ${evalRes.failure}`,
            decl.spec
          );
        } else if (evalRes.success !== true) {
          push(
            "trace-contract-violation",
            `Step ${String(idx)} (${rawAction}) violated ${clause.kind}: ${clause.exprText}`,
            decl.trace
          );
        }
      }
    }
    for (const gClause of globalGuarantees) {
      const evalRes = evaluateSpockExpr(gClause.tokens, {
        prev: prevState ?? rawState,
        next: rawState,
        params: new Map(),
        defaultState: "next",
      });
      if (R.isFailure(evalRes)) {
        push(
          "unparseable-spock-contract",
          `Step ${String(idx)} guarantees error: ${evalRes.failure}`,
          decl.spec
        );
      } else if (evalRes.success !== true) {
        push(
          "trace-contract-violation",
          `Step ${String(idx)} violated guarantees: ${gClause.exprText}`,
          decl.trace
        );
      }
    }
    prevState = rawState;
  }

  return findings;
};
