import * as Arr from "effect/Array";
import * as Num from "effect/Number";
import * as Option from "effect/Option";

import { shellHeredocOps } from "./shell-heredoc.ts";
import { shellTokenOps } from "./shell-tokenize.ts";
import {
  type ExecutableHeredoc,
  type ParsedShellScript,
  type PipelineToken,
  type Segment,
  type ShellCommand,
  shellLexUtils,
  type ShellOptions,
  type ShellPipeline,
} from "./shell-types.ts";

const parseScriptInternal = (input: {
  readonly script: string;
  readonly startLine: number;
  readonly initialOptions: ShellOptions;
  readonly insideSubstitution: boolean;
  readonly outerConnectorAfter: string;
  readonly outerNextWords: ReadonlyArray<string>;
  readonly outerIsPureAssignment: boolean;
  readonly inheritedConditional: boolean;
  readonly inheritedNegated: boolean;
}): ParsedShellScript => {
  const { outerLines, heredocs } = shellHeredocOps.extractHeredocs(
    input.script,
    input.startLine
  );
  const joined = shellHeredocOps.joinContinuations(outerLines);
  const segments = Arr.flatMap(joined, shellTokenOps.tokenizeLine);
  const flowTokens = shellTokenOps.expandFlowTokens(
    segments,
    input.inheritedConditional,
    input.inheritedNegated
  );

  const grouped: Array<
    | {
        readonly kind: "keyword";
        readonly word: string;
        readonly line: number;
        readonly connectorAfter: string;
      }
    | {
        readonly kind: "rawPipeline";
        readonly items: ReadonlyArray<{
          readonly segment: Segment;
          readonly negated: boolean;
          readonly inConditional: boolean;
        }>;
      }
  > = [];

  let tokIdx = 0;
  while (tokIdx < flowTokens.length) {
    const tok = flowTokens[tokIdx];
    if (tok === undefined) break;
    if (tok.kind === "keyword") {
      grouped.push(tok);
      tokIdx += 1;
      continue;
    }
    const items: Array<{
      readonly segment: Segment;
      readonly negated: boolean;
      readonly inConditional: boolean;
    }> = [tok];
    tokIdx += 1;
    while (
      shellTokenOps.isPipeConnector(
        items[items.length - 1]?.segment.connectorAfter ?? ""
      ) &&
      tokIdx < flowTokens.length
    ) {
      const nextTok = flowTokens[tokIdx];
      if (nextTok === undefined || nextTok.kind !== "segment") break;
      items.push(nextTok);
      tokIdx += 1;
    }
    grouped.push({ kind: "rawPipeline", items });
  }

  let options = input.initialOptions;
  const allCommands: Array<ShellCommand> = [];
  const allPipelines: Array<ShellPipeline> = [];
  const executableHeredocs: Array<ExecutableHeredoc> = [];
  const pipelineTokens: Array<PipelineToken> = [];

  const lastPipelineGroupIdx = (() => {
    let last = -1;
    for (let i = 0; i < grouped.length; i += 1) {
      if (grouped[i]?.kind === "rawPipeline") last = i;
    }
    return last;
  })();

  for (let gIdx = 0; gIdx < grouped.length; gIdx += 1) {
    const entry = grouped[gIdx];
    if (entry === undefined) continue;
    if (entry.kind === "keyword") {
      pipelineTokens.push(entry);
      continue;
    }

    const nextGroup = grouped[gIdx + 1];
    const pipelineNextWords: ReadonlyArray<string> =
      nextGroup !== undefined && nextGroup.kind === "rawPipeline"
        ? Arr.map(nextGroup.items[0]?.segment.words ?? [], (w) => w.raw)
        : [];
    const pipelineNegated = entry.items[0]?.negated ?? false;
    const pipelineConditional = entry.items[0]?.inConditional ?? false;
    const pipelineConnectorAfter =
      entry.items[entry.items.length - 1]?.segment.connectorAfter ?? "";
    const inPipeline = entry.items.length > 1;
    const isFinalInSubstitution =
      input.insideSubstitution && gIdx === lastPipelineGroupIdx;
    const builtCommands: Array<ShellCommand> = [];

    for (let pIdx = 0; pIdx < entry.items.length; pIdx += 1) {
      const item = entry.items[pIdx];
      if (item === undefined) continue;
      const seg = item.segment;
      const isLastInPipeline = pIdx === entry.items.length - 1;
      const nextInPipe = entry.items[pIdx + 1];
      const nextWordsForSub: ReadonlyArray<string> = isLastInPipeline
        ? pipelineNextWords
        : Arr.map(nextInPipe?.segment.words ?? [], (w) => w.raw);

      let assignmentTarget: string | undefined = undefined;
      let cmdStart = 0;
      while (cmdStart < seg.words.length) {
        const raw = seg.words[cmdStart]?.raw ?? "";
        const target = shellLexUtils.isVarAssign(raw);
        if (target === undefined) break;
        assignmentTarget = target;
        cmdStart += 1;
      }

      const cmdWords = Arr.drop(seg.words, cmdStart);
      const isPureAssignment = cmdWords.length === 0 && seg.words.length > 0;
      const effectiveWords = isPureAssignment ? seg.words : cmdWords;

      if (!isPureAssignment && effectiveWords.length > 0) {
        options = shellTokenOps.updateShellOptions(options, effectiveWords);
      }

      const subCommands: Array<ShellCommand> = [];
      for (const sub of seg.substitutions) {
        const parsedSub = parseScriptInternal({
          script: sub.text,
          startLine: sub.line,
          initialOptions: options,
          insideSubstitution: true,
          outerConnectorAfter: isLastInPipeline
            ? pipelineConnectorAfter
            : seg.connectorAfter,
          outerNextWords: nextWordsForSub,
          outerIsPureAssignment: isPureAssignment && !inPipeline,
          inheritedConditional: pipelineConditional,
          inheritedNegated: pipelineNegated,
        });
        for (const subCmd of parsedSub.commands) {
          const enriched: ShellCommand = {
            ...subCmd,
            assignmentTarget: subCmd.assignmentTarget ?? sub.assignmentTarget,
          };
          subCommands.push(enriched);
          allCommands.push(enriched);
        }
        for (const subHd of parsedSub.executableHeredocs) {
          executableHeredocs.push(subHd);
        }
      }

      if (effectiveWords.length > 0 || seg.redirects.length > 0) {
        const cmd: ShellCommand = {
          line: seg.line,
          endLine: seg.endLine,
          words: effectiveWords,
          redirects: seg.redirects,
          connectorAfter: seg.connectorAfter,
          pipelineConnectorAfter,
          pipelineNextWords,
          inPipeline,
          isLastInPipeline,
          outerConnectorAfter: input.outerConnectorAfter,
          outerNextWords: input.outerNextWords,
          outerIsPureAssignment: input.outerIsPureAssignment,
          isFinalInSubstitution: isFinalInSubstitution && isLastInPipeline,
          inConditional: pipelineConditional,
          negated: pipelineNegated,
          errexit: options.errexit,
          pipefail: options.pipefail,
          insideSubstitution: input.insideSubstitution,
          assignmentTarget,
          isPureAssignment,
          subCommands,
        };
        builtCommands.push(cmd);
        allCommands.push(cmd);
      }
    }

    if (builtCommands.length > 0) {
      const pipeline: ShellPipeline = {
        line: builtCommands[0]?.line ?? input.startLine,
        endLine:
          builtCommands[builtCommands.length - 1]?.endLine ?? input.startLine,
        commands: builtCommands,
        negated: pipelineNegated,
        connectorAfter: pipelineConnectorAfter,
        inConditional: pipelineConditional,
      };
      allPipelines.push(pipeline);
      pipelineTokens.push({ kind: "pipeline", pipeline });
    }
  }

  for (const hd of heredocs) {
    const ownerPipeline = Arr.findFirst(
      allPipelines,
      (p) =>
        Num.between(hd.headerLine, { minimum: p.line, maximum: p.endLine }) &&
        Arr.some(p.commands, (cmd) =>
          Arr.some(
            cmd.redirects,
            (r) =>
              (r.operator === "<<" || r.operator === "<<-") &&
              r.target === hd.delimiter
          )
        )
    );

    const writtenTargets = new Set(
      Option.isSome(ownerPipeline)
        ? shellHeredocOps.collectWrittenTargetsFromPipeline(ownerPipeline.value)
        : []
    );

    const executedLater =
      writtenTargets.size > 0 &&
      Arr.some(
        allCommands,
        (cmd) =>
          cmd.line >= hd.headerLine &&
          shellHeredocOps.commandExecutesAnyTarget(cmd, writtenTargets)
      );

    const isExecutable =
      (Option.isSome(ownerPipeline) &&
        shellHeredocOps.pipelineFeedsShellInterpreter(ownerPipeline.value)) ||
      shellHeredocOps.hasShellShebang(hd.bodyLines) ||
      executedLater;

    if (isExecutable && hd.bodyLines.length > 0) {
      executableHeredocs.push({
        startLine: hd.startLine,
        script: Arr.join(
          Arr.map(hd.bodyLines, (ln) => ln.text),
          "\n"
        ),
      });
    }

    if (!hd.quoted && hd.bodyLines.length > 0) {
      const heredocSubs = shellHeredocOps.scanUnquotedHeredocSubstitutions(
        hd.bodyLines
      );
      for (const sub of heredocSubs) {
        const parsedSub = parseScriptInternal({
          script: sub.text,
          startLine: sub.line,
          initialOptions: options,
          insideSubstitution: true,
          outerConnectorAfter: "",
          outerNextWords: [],
          outerIsPureAssignment: false,
          inheritedConditional: false,
          inheritedNegated: false,
        });
        for (const subCmd of parsedSub.commands) {
          allCommands.push(subCmd);
        }
        for (const subHd of parsedSub.executableHeredocs) {
          executableHeredocs.push(subHd);
        }
      }
    }
  }

  const statements = shellTokenOps.parsePipelineTokens(pipelineTokens);
  return {
    commands: allCommands,
    statements,
    executableHeredocs,
  };
};

export const parseShellScript = (input: {
  readonly script: string;
  readonly startLine?: number;
}): ParsedShellScript =>
  parseScriptInternal({
    script: input.script,
    startLine: input.startLine ?? 1,
    initialOptions: { errexit: true, pipefail: false },
    insideSubstitution: false,
    outerConnectorAfter: "",
    outerNextWords: [],
    outerIsPureAssignment: false,
    inheritedConditional: false,
    inheritedNegated: false,
  });
