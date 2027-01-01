import * as Arr from "effect/Array";
import * as Str from "effect/String";

import { auditCommandOps, type ResponseTokens } from "./audit-commands.ts";
import { auditCommonOps } from "./audit-common.ts";
import { auditHttp404Ops } from "./audit-http404.ts";
import type {
  ShellCommand,
  ShellPipeline,
  ShellStatement,
  ShellWord,
} from "./shell.ts";

const hasStatusLikeVar = (tokens: ResponseTokens): boolean => {
  for (const v of tokens.vars) {
    const lower = Str.toLowerCase(v);
    if (Str.includes("status")(lower) || Str.includes("code")(lower)) {
      return true;
    }
  }
  return false;
};

const classify404Pipeline = (
  pipeline: ShellPipeline,
  tokens: ResponseTokens,
  allowInlineApi: boolean
): "positive" | "negative" | undefined => {
  const hasInlineApi =
    allowInlineApi &&
    Arr.some(
      pipeline.commands,
      (cmd) => !cmd.isPureAssignment && auditCommandOps.isGhApiProbe(cmd.words)
    );
  const refsResponse =
    hasInlineApi ||
    Arr.some(pipeline.commands, (cmd) =>
      auditCommandOps.commandReferencesResponse(cmd, tokens)
    );
  if (!refsResponse) return undefined;

  const statusLike = hasStatusLikeVar(tokens);

  for (const cmd of pipeline.commands) {
    if (cmd.isPureAssignment) continue;
    const grep = auditCommandOps.parseGrepCommand(cmd.words);
    if (!auditHttp404Ops.isGrepExclusively404(grep, statusLike)) continue;
    const inverted = pipeline.negated !== grep.invertMatch;
    return inverted ? "negative" : "positive";
  }

  if (pipeline.commands.length === 1) {
    const cmd = pipeline.commands[0];
    if (cmd.isPureAssignment) return undefined;
    const words = auditCommonOps.unwrapCommandPrefix(cmd.words);
    const head = words[0]?.value ?? "";
    let negated = pipeline.negated;

    if (head === "((" && words[2]?.value === "))") {
      const expr = Str.trim(words[1]?.value ?? "");
      for (const v of tokens.vars) {
        const varPat = `(?:\\$\\{${auditCommonOps.escapeRegex(v)}\\}|\\$${auditCommonOps.escapeRegex(v)}|${auditCommonOps.escapeRegex(v)})`;
        const eqRe = new RegExp(
          `^(?:${varPat}\\s*==\\s*404|404\\s*==\\s*${varPat})$`,
          "u"
        );
        const neRe = new RegExp(
          `^(?:${varPat}\\s*!=\\s*404|404\\s*!=\\s*${varPat})$`,
          "u"
        );
        if (eqRe.test(expr)) return negated ? "negative" : "positive";
        if (neRe.test(expr)) return negated ? "positive" : "negative";
      }
      return undefined;
    }

    if (head === "[" || head === "[[" || head === "test") {
      let inner = Arr.drop(words, 1);
      if (head === "[" && inner[inner.length - 1]?.value === "]") {
        inner = Arr.take(inner, inner.length - 1);
      } else if (head === "[[" && inner[inner.length - 1]?.value === "]]") {
        inner = Arr.take(inner, inner.length - 1);
      }
      while (inner[0]?.value === "!") {
        negated = !negated;
        inner = Arr.drop(inner, 1);
      }
      if (inner.length === 3) {
        const lhs = inner[0]?.value ?? "";
        const op = inner[1]?.value ?? "";
        const rhs = inner[2]?.value ?? "";
        const lhsRef = auditCommandOps.textReferencesResponse(lhs, tokens);
        const rhsRef = auditCommandOps.textReferencesResponse(rhs, tokens);
        if (head === "[[" && op === "=~") {
          if (
            lhsRef &&
            !rhsRef &&
            auditHttp404Ops.isExclusivelyHttp404Regex(
              rhs,
              false,
              false,
              statusLike
            )
          ) {
            return negated ? "negative" : "positive";
          }
          return undefined;
        }
        let other: string | undefined = undefined;
        if (lhsRef && !rhsRef) {
          other = rhs;
        } else if (rhsRef && !lhsRef) {
          other = lhs;
        }
        if (other === "404") {
          if (op === "=" || op === "==" || op === "-eq") {
            return negated ? "negative" : "positive";
          }
          if (op === "!=" || op === "-ne") {
            return negated ? "positive" : "negative";
          }
        }
      }
    }
  }

  return undefined;
};

const conditionGuaranteesOnNon404 = (
  condition: ReadonlyArray<ShellStatement>,
  tokens: ResponseTokens,
  allowInlineApi: boolean,
  targetPolarity: "negative" | "positive"
): boolean => {
  const pipelines: Array<ShellPipeline> = [];
  for (const st of condition) {
    if (st.kind !== "pipeline") return false;
    pipelines.push(st.pipeline);
  }
  const requiredConnector = targetPolarity === "negative" ? "||" : "&&";

  for (let i = 0; i < pipelines.length; i += 1) {
    const p = pipelines[i];
    if (p === undefined) continue;
    const pol = classify404Pipeline(p, tokens, allowInlineApi);
    if (pol !== targetPolarity) continue;
    const prevOk =
      i === 0 || pipelines[i - 1]?.connectorAfter === requiredConnector;
    if (!prevOk) continue;
    let afterOk = true;
    for (let j = i; j < pipelines.length - 1; j += 1) {
      if (pipelines[j]?.connectorAfter !== requiredConnector) {
        afterOk = false;
        break;
      }
    }
    if (afterOk) return true;
  }
  return false;
};

const statementAssignsVar = (
  stmt: ShellStatement,
  varName: string
): boolean => {
  if (stmt.kind !== "pipeline") return false;
  return Arr.some(
    stmt.pipeline.commands,
    (cmd) => cmd.isPureAssignment && cmd.assignmentTarget === varName
  );
};

const isGhReleaseMutation = (words: ReadonlyArray<ShellWord>): boolean => {
  const base = auditCommonOps.unwrapCommandPrefix(words);
  return (
    base.length >= 3 &&
    auditCommonOps.commandBaseName(base[0]?.value ?? "") === "gh" &&
    base[1]?.value === "release" &&
    (base[2]?.value === "create" ||
      base[2]?.value === "upload" ||
      base[2]?.value === "edit" ||
      base[2]?.value === "delete")
  );
};

const statementHasReleaseMutation = (stmt: ShellStatement): boolean => {
  if (stmt.kind === "pipeline") {
    return Arr.some(
      stmt.pipeline.commands,
      (cmd) =>
        (!cmd.isPureAssignment && isGhReleaseMutation(cmd.words)) ||
        Arr.some(
          cmd.subCommands,
          (sub) => !sub.isPureAssignment && isGhReleaseMutation(sub.words)
        )
    );
  }
  if (stmt.kind === "group") {
    return Arr.some(stmt.body, statementHasReleaseMutation);
  }
  return (
    Arr.some(
      stmt.branches,
      (b) =>
        Arr.some(b.condition, statementHasReleaseMutation) ||
        Arr.some(b.body, statementHasReleaseMutation)
    ) ||
    (stmt.elseBody !== undefined &&
      Arr.some(stmt.elseBody, statementHasReleaseMutation))
  );
};

const ASSIGN_BUILTINS = new Set([
  "local",
  "export",
  "readonly",
  "declare",
  "typeset",
]);

const propagateDerivedResponseVars = (
  cmd: ShellCommand,
  responseTokens: ResponseTokens
): void => {
  let words: ReadonlyArray<ShellWord> = [];
  if (cmd.isPureAssignment) {
    words = cmd.words;
  } else {
    const unwrapped = auditCommonOps.unwrapCommandPrefix(cmd.words);
    if (
      ASSIGN_BUILTINS.has(
        auditCommonOps.commandBaseName(unwrapped[0]?.value ?? "")
      )
    ) {
      words = Arr.drop(unwrapped, 1);
    }
  }
  for (const w of words) {
    const m = auditCommonOps.VAR_ASSIGN_RE.exec(w.value);
    if (m !== null) {
      const target = m[1] ?? "";
      const rhs = m[2] ?? "";
      if (
        target.length > 0 &&
        (auditCommandOps.textReferencesResponse(rhs, responseTokens) ||
          Arr.some(cmd.subCommands, (sub) =>
            auditCommandOps.commandReferencesResponse(sub, responseTokens)
          ))
      ) {
        responseTokens.vars.add(target);
      }
    }
  }
};

const verifyFailureBlockHasFailClosed404 = (
  failureBlock: ReadonlyArray<ShellStatement>,
  rcVar: string
): boolean => {
  let sawApiProbe = false;
  const responseTokens: ResponseTokens = {
    vars: new Set(),
    literals: new Set(),
  };

  for (let i = 0; i < failureBlock.length; i += 1) {
    const st = failureBlock[i];
    if (st === undefined) continue;

    if (st.kind === "pipeline") {
      if (statementHasReleaseMutation(st)) return false;
      for (const cmd of st.pipeline.commands) {
        if (!cmd.isPureAssignment && auditCommandOps.isGhApiProbe(cmd.words)) {
          sawApiProbe = true;
          for (const redir of cmd.redirects) {
            if (
              (redir.operator === ">" ||
                redir.operator === ">>" ||
                redir.operator === ">|") &&
              (redir.fd === "" || redir.fd === "1")
            ) {
              auditCommandOps.recordResponseTarget(
                redir.target,
                responseTokens
              );
            }
          }
        }
        for (const sub of cmd.subCommands) {
          if (
            !sub.isPureAssignment &&
            auditCommandOps.isGhApiProbe(sub.words)
          ) {
            sawApiProbe = true;
            if (sub.assignmentTarget !== undefined) {
              responseTokens.vars.add(sub.assignmentTarget);
            }
            if (cmd.assignmentTarget !== undefined) {
              responseTokens.vars.add(cmd.assignmentTarget);
            }
          }
        }
        if (sawApiProbe) {
          propagateDerivedResponseVars(cmd, responseTokens);
        }
      }

      if (
        st.pipeline.connectorAfter === "||" &&
        classify404Pipeline(st.pipeline, responseTokens, true) === "positive"
      ) {
        const nextStmt = failureBlock[i + 1];
        if (
          nextStmt !== undefined &&
          auditCommandOps.statementTerminates(nextStmt, true, rcVar)
        ) {
          return true;
        }
      }
      continue;
    }

    if (st.kind === "if") {
      const firstBranch = st.branches[0];
      if (firstBranch !== undefined) {
        if (
          !Arr.some(firstBranch.condition, statementHasReleaseMutation) &&
          conditionGuaranteesOnNon404(
            firstBranch.condition,
            responseTokens,
            true,
            "negative"
          ) &&
          auditCommandOps.blockTerminates(firstBranch.body, true, rcVar)
        ) {
          return true;
        }
        if (
          st.branches.length === 1 &&
          st.elseBody !== undefined &&
          !Arr.some(firstBranch.condition, statementHasReleaseMutation) &&
          conditionGuaranteesOnNon404(
            firstBranch.condition,
            responseTokens,
            true,
            "positive"
          ) &&
          auditCommandOps.blockTerminates(st.elseBody, true, rcVar)
        ) {
          return true;
        }
      }
    }

    if (statementHasReleaseMutation(st)) return false;
  }

  return false;
};

const hasStructuralFailClosed404 = (
  stmts: ReadonlyArray<ShellStatement>,
  stmtIdx: number,
  rcVar: string
): boolean => {
  if (stmtIdx < 0) return false;
  const afterCapture = Arr.drop(stmts, stmtIdx + 2);

  for (let k = 0; k < afterCapture.length; k += 1) {
    const st = afterCapture[k];
    if (st === undefined) continue;

    if (st.kind === "if") {
      const firstBranch = st.branches[0];
      if (firstBranch !== undefined) {
        const kind = auditCommandOps.classifyRcCheck(
          firstBranch.condition,
          rcVar
        );
        if (kind === "ne-zero") {
          if (verifyFailureBlockHasFailClosed404(firstBranch.body, rcVar)) {
            return true;
          }
        } else if (kind === "eq-zero") {
          if (st.branches.length === 1 && st.elseBody !== undefined) {
            if (verifyFailureBlockHasFailClosed404(st.elseBody, rcVar)) {
              return true;
            }
          } else if (
            st.branches.length === 1 &&
            st.elseBody === undefined &&
            auditCommandOps.blockTerminates(firstBranch.body, false, rcVar)
          ) {
            if (
              verifyFailureBlockHasFailClosed404(
                Arr.drop(afterCapture, k + 1),
                rcVar
              )
            ) {
              return true;
            }
          }
        }
      }
    } else if (
      st.kind === "pipeline" &&
      st.pipeline.connectorAfter === "&&" &&
      auditCommandOps.classifyRcCheck([st], rcVar) === "eq-zero"
    ) {
      const nextSt = afterCapture[k + 1];
      if (
        nextSt !== undefined &&
        auditCommandOps.statementTerminates(nextSt, false, rcVar)
      ) {
        if (
          verifyFailureBlockHasFailClosed404(
            Arr.drop(afterCapture, k + 2),
            rcVar
          )
        ) {
          return true;
        }
      }
    }

    if (statementHasReleaseMutation(st) || statementAssignsVar(st, rcVar)) {
      return false;
    }
  }

  return false;
};

export const auditReleaseFlowOps = {
  hasStructuralFailClosed404,
};
