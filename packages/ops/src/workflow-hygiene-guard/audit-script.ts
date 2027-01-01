import * as Arr from "effect/Array";

import { auditCommandOps } from "./audit-commands.ts";
import { auditCommonOps, type HygieneFinding } from "./audit-common.ts";
import { auditReleaseFlowOps } from "./audit-release-flow.ts";
import {
  parseShellScript,
  type ShellCommand,
  type ShellStatement,
} from "./shell.ts";

const auditSingleGhReleaseView = (input: {
  readonly file: string;
  readonly job: string;
  readonly step: string | undefined;
  readonly cmd: ShellCommand;
  readonly stmts: ReadonlyArray<ShellStatement>;
  readonly stmtIdx: number;
}): ReadonlyArray<HygieneFinding> => {
  const { cmd } = input;

  if (cmd.inConditional || cmd.negated) {
    return [
      {
        file: input.file,
        rule: "fail-closed-gh-release-view",
        job: input.job,
        step: input.step,
        line: cmd.line,
        message: `fail-open gh release view inside conditional/negation (must capture exit code and verify HTTP 404 before treating release as missing)`,
      },
    ];
  }

  if (cmd.insideSubstitution) {
    if (!cmd.outerIsPureAssignment) {
      return [
        {
          file: input.file,
          rule: "fail-closed-gh-release-view",
          job: input.job,
          step: input.step,
          line: cmd.line,
          message: `fail-open gh release view inside non-assignment command substitution suppresses exit status`,
        },
      ];
    }
    if (!cmd.isFinalInSubstitution) {
      return [
        {
          file: input.file,
          rule: "fail-closed-gh-release-view",
          job: input.job,
          step: input.step,
          line: cmd.line,
          message: `fail-open gh release view inside multi-command substitution suppresses exit status`,
        },
      ];
    }
  }

  if (cmd.inPipeline && !cmd.isLastInPipeline && !cmd.pipefail) {
    return [
      {
        file: input.file,
        rule: "fail-closed-gh-release-view",
        job: input.job,
        step: input.step,
        line: cmd.line,
        message: `fail-open piped gh release view without set -o pipefail suppresses exit status`,
      },
    ];
  }

  if (cmd.insideSubstitution) {
    if (cmd.pipelineConnectorAfter === "||" || cmd.connectorAfter === "||") {
      return [
        {
          file: input.file,
          rule: "fail-closed-gh-release-view",
          job: input.job,
          step: input.step,
          line: cmd.line,
          message: `fail-open gh release view || fallback inside command substitution`,
        },
      ];
    }
    if (cmd.pipelineConnectorAfter === "&&" || cmd.connectorAfter === "&&") {
      return [
        {
          file: input.file,
          rule: "fail-closed-gh-release-view",
          job: input.job,
          step: input.step,
          line: cmd.line,
          message: `fail-open gh release view chained with && inside command substitution`,
        },
      ];
    }
  }

  const effectiveConnector = cmd.insideSubstitution
    ? cmd.outerConnectorAfter
    : cmd.pipelineConnectorAfter;
  const effectiveNextWords = cmd.insideSubstitution
    ? cmd.outerNextWords
    : cmd.pipelineNextWords;

  if (effectiveConnector === "||") {
    const captureRaw =
      effectiveNextWords.length === 1 ? effectiveNextWords[0] : undefined;
    const captureMatch =
      captureRaw !== undefined
        ? auditCommonOps.RC_CAPTURE_RE.exec(captureRaw)
        : null;
    if (captureMatch === null) {
      return [
        {
          file: input.file,
          rule: "fail-closed-gh-release-view",
          job: input.job,
          step: input.step,
          line: cmd.line,
          message: `fail-open gh release view || fallback (must capture exit code into a variable and verify HTTP 404)`,
        },
      ];
    }
    const rcVar = captureMatch[1] ?? "";
    if (
      !auditReleaseFlowOps.hasStructuralFailClosed404(
        input.stmts,
        input.stmtIdx,
        rcVar
      )
    ) {
      return [
        {
          file: input.file,
          rule: "fail-closed-gh-release-view",
          job: input.job,
          step: input.step,
          line: cmd.line,
          message: `gh release view captures ${rcVar} without a fail-closed HTTP 404 check (verify HTTP 404 via gh api -i and exit non-zero otherwise)`,
        },
      ];
    }
    return [];
  }

  if (effectiveConnector === "&&") {
    return [
      {
        file: input.file,
        rule: "fail-closed-gh-release-view",
        job: input.job,
        step: input.step,
        line: cmd.line,
        message: `fail-open gh release view chained with && (suppresses set -e; capture exit code and verify HTTP 404)`,
      },
    ];
  }

  if (!cmd.errexit) {
    return [
      {
        file: input.file,
        rule: "fail-closed-gh-release-view",
        job: input.job,
        step: input.step,
        line: cmd.line,
        message: `bare gh release view with errexit disabled (set +e) fails open`,
      },
    ];
  }

  return [];
};

const auditGhReleaseView = (input: {
  readonly file: string;
  readonly job: string;
  readonly step: string | undefined;
  readonly statements: ReadonlyArray<ShellStatement>;
  readonly commands: ReadonlyArray<ShellCommand>;
}): ReadonlyArray<HygieneFinding> => {
  const findings: Array<HygieneFinding> = [];
  const audited = new Set<ShellCommand>();

  const walk = (stmts: ReadonlyArray<ShellStatement>): void => {
    for (let idx = 0; idx < stmts.length; idx += 1) {
      const st = stmts[idx];
      if (st === undefined) continue;
      if (st.kind === "if") {
        for (const branch of st.branches) {
          walk(branch.condition);
          walk(branch.body);
        }
        if (st.elseBody !== undefined) walk(st.elseBody);
        continue;
      }
      if (st.kind === "group") {
        walk(st.body);
        continue;
      }
      for (const cmd of st.pipeline.commands) {
        if (
          !cmd.isPureAssignment &&
          auditCommandOps.isGhReleaseView(cmd.words)
        ) {
          audited.add(cmd);
          for (const f of auditSingleGhReleaseView({
            file: input.file,
            job: input.job,
            step: input.step,
            cmd,
            stmts,
            stmtIdx: idx,
          })) {
            findings.push(f);
          }
        }
        for (const sub of cmd.subCommands) {
          if (
            !sub.isPureAssignment &&
            auditCommandOps.isGhReleaseView(sub.words)
          ) {
            audited.add(sub);
            for (const f of auditSingleGhReleaseView({
              file: input.file,
              job: input.job,
              step: input.step,
              cmd: sub,
              stmts,
              stmtIdx: idx,
            })) {
              findings.push(f);
            }
          }
        }
      }
    }
  };

  walk(input.statements);

  for (const cmd of input.commands) {
    if (
      audited.has(cmd) ||
      cmd.isPureAssignment ||
      !auditCommandOps.isGhReleaseView(cmd.words)
    ) {
      continue;
    }
    for (const f of auditSingleGhReleaseView({
      file: input.file,
      job: input.job,
      step: input.step,
      cmd,
      stmts: [],
      stmtIdx: -1,
    })) {
      findings.push(f);
    }
  }

  return findings;
};

const deduplicateFindings = (
  findings: ReadonlyArray<HygieneFinding>
): ReadonlyArray<HygieneFinding> => {
  const seen = new Set<string>();
  const out: Array<HygieneFinding> = [];
  for (const f of findings) {
    const key = `${f.file}|${f.rule}|${f.job ?? ""}|${f.step ?? ""}|${String(f.line ?? "")}|${f.message}`;
    if (!seen.has(key)) {
      seen.add(key);
      out.push(f);
    }
  }
  return out;
};

const auditScript = (input: {
  readonly file: string;
  readonly job: string;
  readonly step: string | undefined;
  readonly script: string;
  readonly macosCapable: boolean;
  readonly startLine?: number;
}): ReadonlyArray<HygieneFinding> => {
  const parsed = parseShellScript({
    script: input.script,
    startLine: input.startLine ?? 1,
  });
  const nonAssign = Arr.filter(parsed.commands, (cmd) => !cmd.isPureAssignment);
  const directFindings: ReadonlyArray<HygieneFinding> = [
    ...Arr.flatMap(nonAssign, (cmd) =>
      auditCommandOps.auditGrepCommand({
        file: input.file,
        job: input.job,
        step: input.step,
        cmd,
        macosCapable: input.macosCapable,
      })
    ),
    ...Arr.flatMap(nonAssign, (cmd) =>
      auditCommandOps.auditSha256sumCommand({
        file: input.file,
        job: input.job,
        step: input.step,
        cmd,
      })
    ),
    ...auditGhReleaseView({
      file: input.file,
      job: input.job,
      step: input.step,
      statements: parsed.statements,
      commands: parsed.commands,
    }),
  ];

  const heredocFindings = Arr.flatMap(parsed.executableHeredocs, (hd) =>
    auditScript({
      file: input.file,
      job: input.job,
      step: input.step,
      script: hd.script,
      macosCapable: input.macosCapable,
      startLine: hd.startLine,
    })
  );

  return deduplicateFindings([...directFindings, ...heredocFindings]);
};

export const auditScriptOps = {
  auditScript,
};
