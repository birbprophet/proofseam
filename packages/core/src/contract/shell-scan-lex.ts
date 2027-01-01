import * as Option from "effect/Option";
import * as Str from "effect/String";

export interface Part {
  readonly start: number;
  readonly end: number;
  readonly text: string;
}

export interface Statement {
  readonly opens: boolean;
  readonly closes: boolean;
  readonly caseEnd: boolean;
  readonly parts: ReadonlyArray<Part>;
  readonly operators: ReadonlyArray<string>;
}

export interface Frame {
  readonly kind: string;
  readonly members: Array<Element>;
  readonly lost: boolean;
  readonly defines: boolean;
  tested: boolean;
  settled: boolean;
  total: boolean;
  falls: boolean;
  condition: boolean;
  dead: boolean;
}

export interface Element {
  readonly start: number;
  readonly end: number;
  readonly writes: boolean;
  readonly setup: boolean;
  readonly external: boolean;
  enforced: boolean;
  live: boolean;
}

export interface Heredoc {
  readonly tabs: boolean;
  readonly delimiter: string;
}

export type Outcome = "always" | "never" | "fixed" | "runtime";

export const INERT = new Set([
  "echo",
  "printf",
  ":",
  "true",
  "cat",
  "export",
  "alias",
  "type",
  "which",
]);

export const WRAPPERS = new Set([
  "command",
  "builtin",
  "env",
  "sudo",
  "time",
  "nohup",
  "exec",
]);

export const CONDITIONS = new Set(["if", "elif", "while", "until"]);
export const HEADED = new Set(["for", "select", "case"]);
export const CLOSERS = new Set(["fi", "done", "esac", "}"]);
export const COMPOUND =
  /^(?:!\s*)*(?:if|while|until|for|select|case|\{)(?:\s|$)/u;
export const ASSIGNMENT = /^[A-Za-z_][A-Za-z0-9_]*\+?=/u;
export const CONTROL = /exit|return|exec|break|continue|set|trap/u;
export const VARIABLE = /^_?\$[^/]*$/u;
export const LOOKUP = /(?:^|\s)command\s+-[vV]/u;
export const FUNCTION = /(^|\s)([\w-]+)\s*$/u;
export const HEREDOC =
  /^<<(-?)[ \t]*((?:\\.|'[^']*'|"[^"]*"|[^\s;&|<>()'"\\])+)/u;
const OPAQUE = /(?:^|\s)#|<<|\$'|\bcase\b/u;
export const COMMAND_START =
  /^(?:(?:if|elif|while|until|then|do|else|time|!|\{)(?:\s+|$))*$/u;
export const PREFIX =
  /^(?:\\\n|\s|(?:if|elif|while|until|then|do|else|!|\{)\s|[A-Za-z_]\w*\+?=(?:[^\s'"`()\\]|'[^']*'|"[^"`(\\]*")*\s|(?:command(?:\s+-p)?|time(?:\s+-p)?|env(?:\s+-i)?|sudo(?:\s+-[En])*|nohup|builtin|timeout\s+\d+[smhd]?)(?:\s+--)?\s)*(?:[^\s'"`$()\\]*\/)?$/u;
export const SETUP = new Set([
  "alias",
  "cd",
  "declare",
  "getopts",
  "hash",
  "let",
  "local",
  "popd",
  "pushd",
  "read",
  "readonly",
  "set",
  "shift",
  "shopt",
  "trap",
  "typeset",
  "ulimit",
  "umask",
  "unalias",
  "unset",
]);
export const FAILS =
  /^(?:exit\s+[1-9][0-9]*|exit\s+_?\$\?_?|return\s+[1-9]|false)$/u;
export const COLLECTS = /\$!|\bwait\b/u;
export const LOOPS = ["while", "until", "for", "select"];
export const CONTINUES = new Map<string, ReadonlyArray<string>>([
  ["then", ["if"]],
  ["elif", ["if"]],
  ["else", ["if"]],
  ["fi", ["if"]],
  ["do", LOOPS],
  ["done", LOOPS],
  ["esac", ["case"]],
  ["}", ["{"]],
]);
export const BUILTINS = new Set([
  ".",
  "bg",
  "break",
  "caller",
  "continue",
  "coproc",
  "disown",
  "eval",
  "exit",
  "false",
  "fg",
  "jobs",
  "kill",
  "return",
  "source",
  "times",
  "wait",
]);
export const TESTS = new Set(["[", "[[", "test", "let"]);
export const SUCCEEDS = new Set([":", "true", "echo", "printf"]);
export const RUNTIME_TEST = /\$|(?:^|\s)-[b-mp-yA-Z]\s/u;

const indexFrom = (text: string, needle: string, from: number): number =>
  Option.match(Str.indexOf(needle)(Str.slice(from)(text)), {
    onNone: () => -1,
    onSome: (index) => index + from,
  });

const nameOf = (word: string): string =>
  Str.replaceAll(/^.*\/|["'\\_]/gu, "")(word);

const unquoted = (word: string): string =>
  Str.replaceAll(/["'\\_]/gu, "")(word);

const takesName = (option: string | undefined): boolean =>
  /^[-+][a-z]*o$/u.test(option ?? "");

const nestedEnd = (input: {
  readonly text: string;
  readonly from: number;
  readonly open: string;
  readonly close: string;
  readonly quoted: boolean;
}): number => {
  const { text, from, open, close, quoted } = input;
  let depth = 0;
  let quote = "";
  for (let at = from; at < text.length; at += 1) {
    const ch = text[at] ?? "";
    if (ch === "\\" && quote !== "'") at += 1;
    else if (quote !== "") quote = ch === quote ? "" : quote;
    else if (ch === '"' || (ch === "'" && !quoted)) quote = ch;
    else if (ch === open) depth += 1;
    else if (ch === close) {
      depth -= 1;
      if (depth === 0)
        return (open === "{" ? /\$'/u : OPAQUE).test(
          Str.slice(from + 1, at)(text)
        )
          ? text.length
          : at + 1;
    }
  }
  return text.length;
};

const parenEnd = (text: string, from: number): number =>
  nestedEnd({ text, from, open: "(", close: ")", quoted: false });

const braceEnd = (text: string, from: number, quoted: boolean): number =>
  nestedEnd({ text, from, open: "{", close: "}", quoted });

const backtickEnd = (text: string, from: number): number => {
  for (let at = from + 1; at < text.length; at += 1) {
    if (text[at] === "\\") at += 1;
    else if (text[at] === "`") return at + 1;
  }
  return text.length;
};

const testEnd = (text: string, from: number): number => {
  let quote = "";
  for (let at = from; at < text.length; at += 1) {
    const ch = text[at] ?? "";
    if (ch === "\\" && quote !== "'") at += 1;
    else if (quote !== "") quote = ch === quote ? "" : quote;
    else if (ch === "'" || ch === '"') quote = ch;
    else if (/^\s\]\](?:[\s;&|)]|$)/u.test(Str.slice(at, at + 4)(text)))
      return at + 3;
  }
  return text.length;
};

const afterHeredoc = (
  text: string,
  from: number,
  { tabs, delimiter }: Heredoc
): number => {
  let at = from;
  while (at < text.length) {
    const next = indexFrom(text, "\n", at);
    const end = next < 0 ? text.length : next;
    const line = Str.slice(at, end)(text);
    if ((tabs ? Str.replace(/^\t+/u, "")(line) : line) === delimiter)
      return end;
    at = end + 1;
  }
  return text.length;
};

export const shellScanLex = {
  afterHeredoc,
  backtickEnd,
  braceEnd,
  indexFrom,
  nameOf,
  parenEnd,
  takesName,
  testEnd,
  unquoted,
};
