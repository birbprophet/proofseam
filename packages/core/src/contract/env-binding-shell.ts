import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Str from "effect/String";

import { envSchemaOps } from "./env-binding-schema.ts";

const { BINDING_NAME_RE } = envSchemaOps;

const SHELL_GLOB_RE = /[*?[\]]/u;
const EVAL_STRIP_KEYWORD_RE =
  /(?<![A-Za-z0-9_$])(?:unset|env)(?![A-Za-z0-9_$])/u;
const MAX_SHELL_SCAN_QUEUE = 256;

interface ShellToken {
  readonly value: string;
  readonly quoted: boolean;
  readonly dynamic: boolean;
  readonly assignment: boolean;
}

export interface ShellStripScan {
  readonly strippedNames: ReadonlySet<string>;
  readonly unresolvedReasons: ReadonlyArray<string>;
}

const isShellSeparator = (ch: string): boolean =>
  ch === "\n" ||
  ch === ";" ||
  ch === "&" ||
  ch === "|" ||
  ch === "(" ||
  ch === ")" ||
  ch === "{" ||
  ch === "}";

const isShellSpace = (ch: string): boolean =>
  ch === " " || ch === "\t" || ch === "\r";

const extractCommandSubstitution = (
  content: string,
  startIdx: number,
  skipCont: (content: string, idx: number) => number
): { readonly body: string; readonly endIdx: number } => {
  let depth = 1;
  let i = startIdx;
  const n = content.length;
  while (i < n && depth > 0) {
    const cont = skipCont(content, i);
    if (cont !== i) {
      i = cont;
      continue;
    }
    const ch = content[i];
    if (ch === "'") {
      i += 1;
      while (i < n && content[i] !== "'") i += 1;
      if (i < n) i += 1;
      continue;
    }
    if (ch === "\\") {
      i += 2;
      continue;
    }
    if (ch === "$" && content[i + 1] === "(") {
      depth += 1;
      i += 2;
      continue;
    }
    if (ch === ")") {
      depth -= 1;
      if (depth === 0)
        return { body: Str.slice(startIdx, i)(content), endIdx: i + 1 };
      i += 1;
      continue;
    }
    i += 1;
  }
  return { body: Str.slice(startIdx)(content), endIdx: n };
};

const extractBacktickSubstitution = (
  content: string,
  startIdx: number
): { readonly body: string; readonly endIdx: number } => {
  let i = startIdx;
  const n = content.length;
  while (i < n) {
    const ch = content[i];
    if (ch === "\\") {
      i += 2;
      continue;
    }
    if (ch === "`")
      return { body: Str.slice(startIdx, i)(content), endIdx: i + 1 };
    i += 1;
  }
  return { body: Str.slice(startIdx)(content), endIdx: n };
};

const readShellWord = (args: {
  readonly content: string;
  readonly start: number;
  readonly nestedBodies: Array<string>;
  readonly skipCont: (content: string, idx: number) => number;
}): { readonly token: ShellToken | undefined; readonly nextIdx: number } => {
  const { content, nestedBodies, skipCont } = args;
  const n = content.length;
  let i = args.start;
  let value = "";
  let quoted = false;
  let dynamic = false;
  let assignment = false;
  let sawQuoteBeforeEq = false;
  let wordStarted = false;
  while (i < n) {
    const innerCont = skipCont(content, i);
    if (innerCont !== i) {
      i = innerCont;
      continue;
    }
    const cur = content[i] ?? "";
    if (isShellSpace(cur) || isShellSeparator(cur)) break;
    if (cur === "#" && !wordStarted) break;
    if (cur === "'") {
      if (!assignment) sawQuoteBeforeEq = true;
      quoted = true;
      wordStarted = true;
      i += 1;
      while (i < n && content[i] !== "'") {
        value += content[i] ?? "";
        i += 1;
      }
      if (i < n) i += 1;
      continue;
    }
    if (cur === '"') {
      if (!assignment) sawQuoteBeforeEq = true;
      quoted = true;
      wordStarted = true;
      i += 1;
      while (i < n) {
        const dqCont = skipCont(content, i);
        if (dqCont !== i) {
          i = dqCont;
          continue;
        }
        const dc = content[i] ?? "";
        if (dc === '"') {
          i += 1;
          break;
        }
        if (dc === "\\" && i + 1 < n) {
          const next = content[i + 1] ?? "";
          if (next === '"' || next === "\\" || next === "$" || next === "`") {
            value += next;
            i += 2;
            continue;
          }
        }
        if (dc === "$" && content[i + 1] === "(") {
          dynamic = true;
          const sub = extractCommandSubstitution(content, i + 2, skipCont);
          nestedBodies.push(sub.body);
          value += Str.slice(i, sub.endIdx)(content);
          i = sub.endIdx;
          continue;
        }
        if (dc === "`") {
          dynamic = true;
          const sub = extractBacktickSubstitution(content, i + 1);
          nestedBodies.push(sub.body);
          value += Str.slice(i, sub.endIdx)(content);
          i = sub.endIdx;
          continue;
        }
        if (dc === "$") dynamic = true;
        value += dc;
        i += 1;
      }
      continue;
    }
    if (cur === "\\" && i + 1 < n) {
      if (!assignment) sawQuoteBeforeEq = true;
      wordStarted = true;
      value += content[i + 1] ?? "";
      i += 2;
      continue;
    }
    if (cur === "$" && content[i + 1] === "(") {
      wordStarted = true;
      dynamic = true;
      const sub = extractCommandSubstitution(content, i + 2, skipCont);
      nestedBodies.push(sub.body);
      value += Str.slice(i, sub.endIdx)(content);
      i = sub.endIdx;
      continue;
    }
    if (cur === "`") {
      wordStarted = true;
      dynamic = true;
      const sub = extractBacktickSubstitution(content, i + 1);
      nestedBodies.push(sub.body);
      value += Str.slice(i, sub.endIdx)(content);
      i = sub.endIdx;
      continue;
    }
    if (cur === "$") dynamic = true;
    if (cur === "=" && !assignment && !sawQuoteBeforeEq && wordStarted) {
      if (/^[A-Za-z_][A-Za-z0-9_]*$/u.test(value)) assignment = true;
    }
    wordStarted = true;
    value += cur;
    i += 1;
  }
  return {
    token: wordStarted ? { value, quoted, dynamic, assignment } : undefined,
    nextIdx: i,
  };
};

const isEnvCommandName = (name: string): boolean =>
  name === "env" || name === "/usr/bin/env" || name === "/bin/env";

const SHELL_CONTROL_KEYWORDS = new Set<string>([
  "if",
  "then",
  "elif",
  "else",
  "do",
  "while",
  "until",
  "!",
  "time",
]);

const envOperandAssignmentName = (value: string): string | null => {
  const eq = Option.getOrElse(Str.indexOf("=")(value), () => -1);
  if (eq <= 0) return null;
  const name = Str.slice(0, eq)(value);
  return BINDING_NAME_RE.test(name) ? name : null;
};

const skipPrefixCommands = (
  cmd: ReadonlyArray<ShellToken>,
  startIdx: number,
  declaredNames: ReadonlyArray<string>,
  strippedNames: Set<string>,
  unresolvedReasons: Array<string>,
  initialPendingIgnoreEnv: boolean
): { readonly idx: number; readonly pendingIgnoreEnv: boolean } => {
  let idx = startIdx;
  let pendingIgnoreEnv = initialPendingIgnoreEnv;
  while (idx < cmd.length) {
    const head = cmd[idx];
    if (head === undefined) break;
    if (pendingIgnoreEnv && !isEnvCommandName(head.value)) {
      if (declaredNames.length === 0)
        unresolvedReasons.push("exec -c with no declared bindings");
      for (const name of declaredNames) strippedNames.add(name);
      pendingIgnoreEnv = false;
    }
    if (head.assignment) {
      idx += 1;
      continue;
    }
    if (!head.quoted && head.value === "time") {
      idx += 1;
      while (idx < cmd.length) {
        const flag = cmd[idx];
        if (flag === undefined) break;
        if (flag.value === "--") {
          idx += 1;
          break;
        }
        if (flag.value === "-p") {
          idx += 1;
          continue;
        }
        break;
      }
      continue;
    }
    if (!head.quoted && SHELL_CONTROL_KEYWORDS.has(head.value)) {
      idx += 1;
      continue;
    }
    if (head.value === "command" || head.value === "builtin") {
      idx += 1;
      while (idx < cmd.length) {
        const flag = cmd[idx];
        if (flag === undefined) break;
        if (flag.value === "--") {
          idx += 1;
          break;
        }
        if (/^-[A-Za-z]+$/u.test(flag.value)) {
          idx += 1;
          continue;
        }
        break;
      }
      continue;
    }
    if (head.value === "exec") {
      idx += 1;
      while (idx < cmd.length) {
        const flag = cmd[idx];
        if (flag === undefined) break;
        if (flag.value === "--") {
          idx += 1;
          break;
        }
        if (flag.value === "-a") {
          idx += 2;
          continue;
        }
        if (/^-[A-Za-z]+$/u.test(flag.value)) {
          const aIdx = Option.getOrElse(Str.indexOf("a")(flag.value), () => -1);
          const flagsBeforeArg =
            aIdx >= 0
              ? Str.slice(1, aIdx)(flag.value)
              : Str.slice(1)(flag.value);
          if (Str.includes("c")(flagsBeforeArg)) pendingIgnoreEnv = true;
          if (aIdx >= 0 && aIdx === flag.value.length - 1) {
            idx += 2;
            continue;
          }
          idx += 1;
          continue;
        }
        break;
      }
      continue;
    }
    break;
  }
  return { idx, pendingIgnoreEnv };
};

const scanUnsetArgs = (
  cmd: ReadonlyArray<ShellToken>,
  startIdx: number,
  strippedNames: Set<string>,
  unresolvedReasons: Array<string>
): void => {
  let idx = startIdx;
  let stopFlags = false;
  let sawFunc = false;
  let sawVar = false;
  while (idx < cmd.length) {
    const arg = cmd[idx];
    if (arg === undefined) break;
    if (!stopFlags && arg.value === "--") {
      stopFlags = true;
      idx += 1;
      continue;
    }
    if (!stopFlags && /^-[vf]+$/u.test(arg.value)) {
      if (Str.includes("f")(arg.value)) sawFunc = true;
      if (Str.includes("v")(arg.value)) sawVar = true;
      idx += 1;
      continue;
    }
    if (!stopFlags && Str.startsWith("-")(arg.value)) {
      unresolvedReasons.push(`unresolved unset option: ${arg.value}`);
      idx += 1;
      continue;
    }
    if (arg.dynamic && !stopFlags) {
      unresolvedReasons.push(`dynamic unset target: ${arg.value}`);
      idx += 1;
      continue;
    }
    if (sawFunc && !sawVar) {
      idx += 1;
      continue;
    }
    if (arg.dynamic || (!arg.quoted && SHELL_GLOB_RE.test(arg.value)))
      unresolvedReasons.push(`dynamic unset target: ${arg.value}`);
    else if (BINDING_NAME_RE.test(arg.value)) strippedNames.add(arg.value);
    idx += 1;
  }
};

const parseEnvArgs = (
  cmd: ReadonlyArray<ShellToken>,
  startIdx: number,
  initialIgnoreEnv: boolean,
  unresolvedReasons: Array<string>
): {
  readonly idx: number;
  readonly ignoreEnv: boolean;
  readonly envUnsets: ReadonlySet<string>;
  readonly reSupplied: ReadonlySet<string>;
} => {
  let idx = startIdx;
  let stopFlags = false;
  let ignoreEnv = initialIgnoreEnv;
  const envUnsets = new Set<string>();
  const reSupplied = new Set<string>();
  while (idx < cmd.length) {
    const arg = cmd[idx];
    if (arg === undefined) break;
    if (!stopFlags && arg.value === "--") {
      stopFlags = true;
      idx += 1;
      continue;
    }
    if (
      !stopFlags &&
      (arg.value === "-i" ||
        arg.value === "--ignore-environment" ||
        arg.value === "-")
    ) {
      ignoreEnv = true;
      idx += 1;
      continue;
    }
    if (!stopFlags && (arg.value === "-u" || arg.value === "--unset")) {
      idx += 1;
      const target = cmd[idx];
      if (target === undefined) {
        unresolvedReasons.push("env -u missing operand");
        break;
      }
      if (target.dynamic || !BINDING_NAME_RE.test(target.value))
        unresolvedReasons.push(`unresolved env -u target: ${target.value}`);
      else envUnsets.add(target.value);
      idx += 1;
      continue;
    }
    if (!stopFlags && Str.startsWith("--unset=")(arg.value)) {
      const target = Str.slice(8)(arg.value);
      if (arg.dynamic || !BINDING_NAME_RE.test(target))
        unresolvedReasons.push(`unresolved env --unset target: ${arg.value}`);
      else envUnsets.add(target);
      idx += 1;
      continue;
    }
    if (!stopFlags && Str.startsWith("-u")(arg.value) && arg.value.length > 2) {
      const target = Str.slice(2)(arg.value);
      if (arg.dynamic || !BINDING_NAME_RE.test(target))
        unresolvedReasons.push(`unresolved env -u target: ${arg.value}`);
      else envUnsets.add(target);
      idx += 1;
      continue;
    }
    if (
      !stopFlags &&
      (arg.value === "-S" || Str.startsWith("--split-string")(arg.value))
    ) {
      unresolvedReasons.push(`unresolved env split-string flag: ${arg.value}`);
      idx += 1;
      continue;
    }
    if (!stopFlags && (arg.value === "-C" || arg.value === "--chdir")) {
      idx += 2;
      continue;
    }
    if (!stopFlags && /^-[A-Za-z]+$/u.test(arg.value)) {
      if (Str.includes("i")(arg.value)) ignoreEnv = true;
      if (Str.includes("u")(arg.value)) {
        idx += 1;
        const target = cmd[idx];
        if (target === undefined) {
          unresolvedReasons.push("env -u missing operand");
          break;
        }
        if (target.dynamic || !BINDING_NAME_RE.test(target.value))
          unresolvedReasons.push(`unresolved env -u target: ${target.value}`);
        else envUnsets.add(target.value);
      }
      idx += 1;
      continue;
    }
    if (!stopFlags && Str.startsWith("-")(arg.value) && arg.value.length > 1) {
      if (arg.dynamic)
        unresolvedReasons.push(`dynamic env option: ${arg.value}`);
      idx += 1;
      continue;
    }
    const assigned = envOperandAssignmentName(arg.value);
    if (assigned !== null) {
      reSupplied.add(assigned);
      idx += 1;
      continue;
    }
    break;
  }
  return { idx, ignoreEnv, envUnsets, reSupplied };
};

const scanEvalArgs = (
  cmd: ReadonlyArray<ShellToken>,
  idx: number,
  unresolvedReasons: Array<string>
): void => {
  const rest = cmd.slice(idx + 1);
  const joined = Arr.join(
    Arr.map(rest, (t) => t.value),
    " "
  );
  if (Arr.some(rest, (t) => t.dynamic) || EVAL_STRIP_KEYWORD_RE.test(joined))
    unresolvedReasons.push(`unresolved eval stripping: ${joined}`);
};

const skipLineComment = (
  content: string,
  start: number,
  out: Array<string>
): number => {
  let i = start;
  const n = content.length;
  while (i < n && content[i] !== "\n") {
    out.push(" ");
    i += 1;
  }
  return i;
};

const skipBlockComment = (
  content: string,
  start: number,
  out: Array<string>
): number => {
  let i = start + 2;
  const n = content.length;
  out.push(" ", " ");
  while (i < n && !(content[i] === "*" && content[i + 1] === "/")) {
    out.push(content[i] === "\n" ? "\n" : " ");
    i += 1;
  }
  if (i + 1 < n) {
    out.push(" ", " ");
    i += 2;
  }
  return i;
};

const skipQuotedLiteral = (
  content: string,
  start: number,
  quote: string,
  out: Array<string>
): number => {
  let i = start + 1;
  const n = content.length;
  out.push(" ");
  while (i < n) {
    const cur = content[i];
    if (cur === "\\" && i + 1 < n) {
      out.push(" ", content[i + 1] === "\n" ? "\n" : " ");
      i += 2;
      continue;
    }
    out.push(cur === "\n" ? "\n" : " ");
    i += 1;
    if (cur === quote) break;
  }
  return i;
};

const runShellScan = (args: {
  readonly content: string;
  readonly declaredNames: ReadonlyArray<string>;
  readonly tokenize: (text: string) => {
    readonly commands: ReadonlyArray<ReadonlyArray<ShellToken>>;
    readonly nestedBodies: ReadonlyArray<string>;
  };
  readonly onEnv: (
    ignoreEnv: boolean,
    reSupplied: ReadonlySet<string>,
    strippedNames: Set<string>,
    unresolvedReasons: Array<string>
  ) => void;
  readonly onHead: (
    head: ShellToken,
    cmd: ReadonlyArray<ShellToken>,
    idx: number,
    unresolvedReasons: Array<string>
  ) => void;
}): ShellStripScan => {
  const strippedNames = new Set<string>();
  const unresolvedReasons: Array<string> = [];
  const queue: Array<string> = [args.content];
  let processed = 0;
  while (queue.length > 0) {
    processed += 1;
    if (processed > MAX_SHELL_SCAN_QUEUE) {
      unresolvedReasons.push(
        "shell command nesting exceeded scanner queue limit"
      );
      break;
    }
    const text = queue.shift();
    if (text === undefined) continue;
    const { commands, nestedBodies } = args.tokenize(text);
    for (const body of nestedBodies) queue.push(body);
    for (const cmd of commands) {
      let idx = 0;
      let pendingIgnoreEnv = false;
      while (idx < cmd.length) {
        const skipped = skipPrefixCommands(
          cmd,
          idx,
          args.declaredNames,
          strippedNames,
          unresolvedReasons,
          pendingIgnoreEnv
        );
        idx = skipped.idx;
        pendingIgnoreEnv = skipped.pendingIgnoreEnv;
        const head = cmd[idx];
        if (head === undefined) break;
        if (head.value === "unset") {
          scanUnsetArgs(cmd, idx + 1, strippedNames, unresolvedReasons);
          break;
        }
        if (isEnvCommandName(head.value)) {
          const parsed = parseEnvArgs(
            cmd,
            idx + 1,
            pendingIgnoreEnv,
            unresolvedReasons
          );
          idx = parsed.idx;
          pendingIgnoreEnv = false;
          for (const name of parsed.envUnsets) strippedNames.add(name);
          args.onEnv(
            parsed.ignoreEnv,
            parsed.reSupplied,
            strippedNames,
            unresolvedReasons
          );
          if (idx < cmd.length) continue;
          break;
        }
        args.onHead(head, cmd, idx, unresolvedReasons);
        break;
      }
      if (pendingIgnoreEnv) {
        if (args.declaredNames.length === 0)
          unresolvedReasons.push("exec -c with no declared bindings");
        for (const name of args.declaredNames) strippedNames.add(name);
      }
    }
  }
  return { strippedNames, unresolvedReasons };
};

interface TokState {
  readonly commands: Array<Array<ShellToken>>;
  readonly nestedBodies: Array<string>;
  current: Array<ShellToken>;
}

const makeTokState = (): TokState => ({
  commands: [],
  nestedBodies: [],
  current: [],
});

const stepToken = (
  content: string,
  i: number,
  st: TokState,
  skipCont: (content: string, idx: number) => number
): number => {
  const cont = skipCont(content, i);
  if (cont !== i) return cont;
  const ch = content[i] ?? "";
  if (isShellSpace(ch)) return i + 1;
  if (isShellSeparator(ch)) {
    if (st.current.length > 0) {
      st.commands.push(st.current);
      st.current = [];
    }
    return i + 1;
  }
  const w = readShellWord({
    content,
    start: i,
    nestedBodies: st.nestedBodies,
    skipCont,
  });
  if (w.token !== undefined) st.current.push(w.token);
  return w.nextIdx;
};

const finishTok = (st: TokState) => {
  if (st.current.length > 0) st.commands.push(st.current);
  return { commands: st.commands, nestedBodies: st.nestedBodies };
};

export const envShellOps = {
  makeTokState,
  stepToken,
  finishTok,
  scanEvalArgs,
  skipLineComment,
  skipBlockComment,
  skipQuotedLiteral,
  runShellScan,
};
