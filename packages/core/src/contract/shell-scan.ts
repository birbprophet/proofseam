import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Str from "effect/String";

interface Part {
  readonly start: number;
  readonly end: number;
  readonly text: string;
}
interface Statement {
  readonly opens: boolean;
  readonly closes: boolean;
  readonly caseEnd: boolean;
  readonly parts: ReadonlyArray<Part>;
  readonly operators: ReadonlyArray<string>;
}
interface Frame {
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
interface Element {
  readonly start: number;
  readonly end: number;
  readonly writes: boolean;
  readonly setup: boolean;
  readonly external: boolean;
  enforced: boolean;
  live: boolean;
}

const INERT = new Set([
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
const WRAPPERS = new Set([
  "command",
  "builtin",
  "env",
  "sudo",
  "time",
  "nohup",
  "exec",
]);
const CONDITIONS = new Set(["if", "elif", "while", "until"]);
const HEADED = new Set(["for", "select", "case"]);
const CLOSERS = new Set(["fi", "done", "esac", "}"]);
const COMPOUND = /^(?:!\s*)*(?:if|while|until|for|select|case|\{)(?:\s|$)/u;
const ASSIGNMENT = /^[A-Za-z_][A-Za-z0-9_]*\+?=/u;
const CONTROL = /exit|return|exec|break|continue|set|trap/u;
const VARIABLE = /^_?\$[^/]*$/u;
const LOOKUP = /(?:^|\s)command\s+-[vV]/u;
const FUNCTION = /(^|\s)([\w-]+)\s*$/u;
const HEREDOC = /^<<(-?)[ \t]*((?:\\.|'[^']*'|"[^"]*"|[^\s;&|<>()'"\\])+)/u;
const OPAQUE = /(?:^|\s)#|<<|\$'|\bcase\b/u;
const COMMAND_START =
  /^(?:(?:if|elif|while|until|then|do|else|time|!|\{)(?:\s+|$))*$/u;
const PREFIX =
  /^(?:\\\n|\s|(?:if|elif|while|until|then|do|else|!|\{)\s|[A-Za-z_]\w*\+?=(?:[^\s'"`()\\]|'[^']*'|"[^"`(\\]*")*\s|(?:command(?:\s+-p)?|time(?:\s+-p)?|env(?:\s+-i)?|sudo(?:\s+-[En])*|nohup|builtin|timeout\s+\d+[smhd]?)(?:\s+--)?\s)*(?:[^\s'"`$()\\]*\/)?$/u;
const SETUP = new Set([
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
const FAILS = /^(?:exit\s+[1-9][0-9]*|exit\s+_?\$\?_?|return\s+[1-9]|false)$/u;
const COLLECTS = /\$!|\bwait\b/u;
const LOOPS = ["while", "until", "for", "select"];
const CONTINUES = new Map<string, ReadonlyArray<string>>([
  ["then", ["if"]],
  ["elif", ["if"]],
  ["else", ["if"]],
  ["fi", ["if"]],
  ["do", LOOPS],
  ["done", LOOPS],
  ["esac", ["case"]],
  ["}", ["{"]],
]);
const BUILTINS = new Set([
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
const TESTS = new Set(["[", "[[", "test", "let"]);
const SUCCEEDS = new Set([":", "true", "echo", "printf"]);
const RUNTIME_TEST = /\$|(?:^|\s)-[b-mp-yA-Z]\s/u;

const indexFrom = (text: string, needle: string, from: number): number =>
  Option.match(Str.indexOf(needle)(Str.slice(from)(text)), {
    onNone: () => -1,
    onSome: (index) => index + from,
  });
const nameOf = (word: string): string =>
  Str.replaceAll(/^.*\/|["'\\_]/gu, "")(word);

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

interface Heredoc {
  readonly tabs: boolean;
  readonly delimiter: string;
}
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

const scan = (text: string) => {
  const data = Arr.makeBy(text.length, () => false);
  const statements: Array<Statement> = [];
  const heredocs: Array<Heredoc> = [];
  let parts: Array<Part> = [];
  let operators: Array<string> = [];
  let source = "";
  let start = 0;
  let quote = "";
  let closes = false;
  let ansi = false;
  let at = 0;
  const endPart = (end: number) => {
    parts.push({ start, end, text: Str.trim(source) });
    source = "";
  };
  const endStatement = (end: number, opens = false, caseEnd = false) => {
    endPart(end);
    statements.push({ opens, closes, caseEnd, parts, operators });
    closes = false;
    parts = [];
    operators = [];
  };
  const hide = (end: number) => {
    data.fill(true, at, end);
    at = end;
  };
  while (at < text.length) {
    const ch = text[at] ?? "";
    const next = text[at + 1] ?? "";
    const before = text[at - 1] ?? "\n";
    if (ansi && ch === "\\") {
      source += "_";
      hide(at + 2);
      continue;
    }
    if (ch === "\\" && quote !== "'") {
      if (next === "\n") source += " ";
      else source += /[A-Za-z0-9]/u.test(next) ? next : "_";
      if (quote !== "") hide(at + 2);
      else at += 2;
      continue;
    }
    const opener = quote === "" ? /[$<>]/u : /\$/u;
    if (quote !== "'" && ch === "(" && opener.test(before)) {
      source += "_";
      hide(parenEnd(text, at));
      continue;
    }
    if (quote !== "'" && ch === "{" && before === "$") {
      source += "_";
      hide(braceEnd(text, at, quote !== ""));
      continue;
    }
    if (quote !== "'" && ch === "`") {
      source += "$_";
      hide(backtickEnd(text, at));
      continue;
    }
    if (quote !== "" || ch === "'" || ch === '"') {
      if (quote === "") {
        quote = ch;
        ansi = ch === "'" && Str.endsWith("$")(source);
      } else if (ch === quote) {
        quote = "";
        ansi = false;
      }
      source += /[A-Za-z0-9_./:$?-]/u.test(ch) ? ch : "_";
      hide(at + 1);
      continue;
    }
    if (ch === "#" && /[\s;&|()]/u.test(before)) {
      const end = indexFrom(text, "\n", at);
      hide(end < 0 ? text.length : end);
      continue;
    }
    const heredoc = before === "<" ? null : HEREDOC.exec(Str.slice(at)(text));
    if (heredoc !== null) {
      heredocs.push({
        tabs: heredoc[1] === "-",
        delimiter: Str.replaceAll(/\\(.)|["']/gu, "$1")(heredoc[2] ?? ""),
      });
      at += heredoc[0].length;
      continue;
    }
    if (ch === "(" && next === ")" && FUNCTION.test(source)) {
      source = Str.replace(FUNCTION, "$1function $2 ")(source);
      at += 2;
      continue;
    }
    const starts = COMMAND_START.test(Str.trimStart(source));
    if (ch === "(" && (!starts || next === "(")) {
      source += "$_";
      hide(parenEnd(text, at));
      continue;
    }
    if (starts && /^\[\[\s/u.test(Str.slice(at, at + 3)(text))) {
      const end = testEnd(text, at);
      source += Str.replaceAll(/[&|;<>()\n]/gu, "_")(Str.slice(at, end)(text));
      at += 2;
      hide(end);
      continue;
    }
    if (ch === "\n") {
      if (operators.length === 0 || Str.trim(source) !== "") endStatement(at);
      at += 1;
      for (const delimiter of heredocs.splice(0))
        hide(afterHeredoc(text, at, delimiter));
      start = at;
      continue;
    }
    if (ch === ";" || ch === "(" || ch === ")") {
      endStatement(at, ch === "(", ch === ";" && next === ";");
      closes = ch === ")";
      at += ch === ";" && next === ";" ? 2 : 1;
      start = at;
      continue;
    }
    const redirect =
      ch === "&" && (before === ">" || before === "<" || next === ">");
    if ((ch === "&" && !redirect) || (ch === "|" && before !== ">")) {
      const operator = next === ch || next === "&" ? `${ch}${next}` : ch;
      endPart(at);
      operators.push(operator);
      at += operator.length;
      start = at;
      if (operator === "&") endStatement(at);
      continue;
    }
    source += ch;
    at += 1;
  }
  endStatement(text.length);
  return { data, statements, closed: quote === "" };
};

const unquoted = (word: string): string =>
  Str.replaceAll(/["'\\_]/gu, "")(word);
const wordsOf = (command: string): ReadonlyArray<string> => {
  const words: Array<string> = [];
  let operand = false;
  for (const word of Str.split(/\s+/u)(command)) {
    if (word === "") continue;
    const [, kept = "", redirect] =
      /^(.*?)((?:(?<![^<>&])(?:\d+|\{\w+\})|&)?[<>].*)$/u.exec(word) ?? [];
    if (redirect === undefined) {
      if (!operand) words.push(word);
      operand = false;
      continue;
    }
    if (kept !== "" && !operand) words.push(kept);
    operand = /[<>][|&]?$/u.test(redirect);
  }
  return words;
};

const replacesShell = (command: string): boolean =>
  Arr.some(
    Arr.takeWhile(
      wordsOf(command),
      (word) =>
        ASSIGNMENT.test(word) ||
        WRAPPERS.has(unquoted(word)) ||
        Str.startsWith("-")(word)
    ),
    (word) => unquoted(word) === "exec"
  );

const commandWords = (text: string): ReadonlyArray<string> => {
  let words = wordsOf(text);
  for (let wrapped = false; ; words = Arr.drop(words, 1)) {
    const word = words[0] ?? "";
    if (WRAPPERS.has(unquoted(word))) wrapped = true;
    else if (!ASSIGNMENT.test(word) && !(wrapped && Str.startsWith("-")(word)))
      break;
  }
  return words;
};

type Outcome = "always" | "never" | "fixed" | "runtime";
const outcomeOf = (command: string): Outcome => {
  const [word] = commandWords(command);
  if (word === undefined)
    return Str.includes("$")(command) ? "runtime" : "always";
  const name = nameOf(word);
  if (name === "false") return "never";
  if (SUCCEEDS.has(name)) return "always";
  return TESTS.has(name) && !RUNTIME_TEST.test(command) ? "fixed" : "runtime";
};
const conditionOutcome = (input: {
  readonly texts: ReadonlyArray<string>;
  readonly operators: ReadonlyArray<string>;
  readonly negated: boolean;
}): Outcome => {
  const { texts, operators, negated } = input;
  const outcomes = Arr.map(
    Arr.filter(
      texts,
      (text, at) =>
        (text !== "" && !Str.startsWith("|")(operators[at] ?? "")) ||
        operators[at] === "||"
    ),
    outcomeOf
  );
  if (Arr.every(outcomes, (outcome) => outcome === "runtime")) return "runtime";
  const [only] = outcomes;
  if (outcomes.length > 1 || only === undefined || only === "fixed")
    return "fixed";
  return (only === "always") === negated ? "never" : "always";
};

const insideCompound = (command: string): string => {
  let rest = command;
  while (COMPOUND.test(rest) || /^!(?:\s|$)/u.test(rest)) {
    const [word] = Str.split(/\s+/u)(rest);
    if (HEADED.has(word)) return "";
    rest = Str.trim(Str.slice(word.length)(rest));
  }
  return rest;
};

const takesName = (option: string | undefined): boolean =>
  /^[-+][a-z]*o$/u.test(option ?? "");

const loopLevels = (count: string | undefined): number => {
  const digits = Str.replaceAll(/["'_]/gu, "")(count ?? "1");
  return /^[1-9][0-9]*$/u.test(digits)
    ? Number(digits)
    : Number.POSITIVE_INFINITY;
};

const swallows = (input: {
  readonly texts: ReadonlyArray<string>;
  readonly operators: ReadonlyArray<string>;
  readonly last: boolean;
  readonly pipefail: boolean;
}): boolean =>
  Arr.some(input.operators, (operator, at) => {
    if (operator === "||") return !FAILS.test(input.texts[at + 1] ?? "");
    if (operator === "&&") return !input.last;
    return operator === "&" || !input.pipefail;
  });

const endsWord = (input: {
  readonly run: string;
  readonly required: string;
  readonly from: number;
  readonly data: ReadonlyArray<boolean>;
}): boolean => {
  const { run, required, from, data } = input;
  if (/\\\s?$/u.test(required)) return false;
  let end = from + required.length;
  if (/\s$/u.test(required)) return data[end - 1] === false;
  while (run[end] === "\\" && run[end + 1] === "\n") end += 2;
  return data[end] !== true && /[\s;&|()<>]/u.test(run[end] ?? " ");
};

const startsCommand = (input: {
  readonly run: string;
  readonly required: string;
  readonly from: number;
  readonly element: Element;
}): boolean => {
  const { run, required, from, element } = input;
  if (Str.startsWith("-")(required)) {
    const before = Str.slice(element.start, from)(run);
    const words = Str.replaceAll(/\\\n/gu, "")(before);
    return (
      element.external &&
      /(?:^|[^\\])\s$/u.test(words) &&
      !/(?:[<>][|&]?|<<-)$/u.test(Str.trimEnd(words))
    );
  }
  const skipped = /^[\s;&|(){}!]*/u.exec(required)?.[0].length ?? 0;
  return PREFIX.test(
    Str.slice(element.start, Math.max(element.start, from + skipped))(run)
  );
};

const collect = (text: string, shell: string | undefined) => {
  const { data, statements, closed: terminated } = scan(text);
  const elements: Array<Element> = [];
  const frames: Array<Frame> = [];
  const frameOf = (kind: string, lost: boolean, defines = false): Frame => ({
    kind,
    defines,
    members: [],
    lost,
    tested: false,
    settled: kind === "{",
    total: false,
    falls: false,
    condition: false,
    dead: false,
  });
  const root = frameOf("", false);
  let pipefail = shell === "bash";
  let errexit = true;
  let inFunction = false;
  let balanced = terminated;
  const top = () => frames[frames.length - 1] ?? root;
  const settle = (frame: Frame, given: Outcome) => {
    if (given === "runtime" && !frame.tested) return;
    const outcome = frame.tested ? "fixed" : given;
    frame.tested = true;
    const enters = frame.kind === "until" ? "never" : "always";
    if (outcome !== enters) frame.dead = true;
    if (outcome === enters || outcome === "fixed") frame.settled = true;
  };
  const leave = (how: "succeed" | "fail" | "loop", outer = 0, levels = 1) => {
    let loops = 0;
    for (let at = frames.length - 1 - outer; at >= 0; at -= 1) {
      const frame = frames[at];
      if (frame === undefined) return;
      frame.dead = true;
      if (frame.kind === "(" || frame.defines) return;
      if (frame.lost && how === "fail") return;
      if (Arr.contains(LOOPS, frame.kind)) loops += 1;
      if (how === "loop" && loops === levels) return;
      if (!frame.condition && !frame.settled) return;
    }
    root.dead = true;
  };
  const nextBranch = () => {
    const frame = top();
    if (!frame.dead) frame.falls = true;
    frame.dead = frame.settled;
    frame.tested = false;
  };
  const open = (kind: string, lost: boolean) => {
    if (top().condition) settle(top(), "fixed");
    frames.push(frameOf(kind, lost || inFunction, inFunction));
    inFunction = false;
  };
  const lastBusy = Option.getOrElse(
    Arr.findLastIndex(statements, (s) =>
      Arr.some(s.parts, (part) => part.text !== "")
    ),
    () => -1
  );
  let previous: ReadonlyArray<Element> = [];
  for (const [index, statement] of statements.entries()) {
    const { operators } = statement;
    const last = index >= lastBusy;
    const texts = Arr.map(statement.parts, (part) => part.text);
    let head = texts[0] ?? "";
    let closed: Frame | undefined;
    let negated = false;
    let inlinePattern = "";
    const close = () => {
      const frame = top();
      if (!frame.dead) frame.falls = true;
      if (frame.total && !frame.falls) leave("succeed", 1);
      closed = frames.pop();
    };
    if (statement.closes && top().kind === "case") {
      for (const element of previous) element.enforced = false;
      for (const element of previous) element.live = false;
    }
    const listed = elements.length;
    if (statement.closes) {
      if (top().kind === "(") close();
      else if (top().kind !== "case") balanced = false;
    }
    for (;;) {
      const [word] = Str.split(/\s+/u)(head);
      const rest = Str.trim(Str.slice(word.length)(head));
      const within = CONTINUES.get(word);
      if (within !== undefined && !Arr.contains(within, top().kind))
        balanced = false;
      if (CONDITIONS.has(word)) {
        if (word === "elif") nextBranch();
        else open(word, negated);
        top().condition = true;
        negated = false;
        head = rest;
      } else if (word === "then" || word === "do") {
        top().condition = false;
        head = rest;
      } else if (word === "else") {
        nextBranch();
        top().condition = false;
        top().total = true;
        head = rest;
      } else if (HEADED.has(word)) {
        open(word, negated || word === "select");
        const fixed = !/[$*?~]/u.test(Str.replace(/\sin(?:\s.*)?$/u, "")(rest));
        if (word === "case")
          inlinePattern = Str.trim(Str.replace(/^.*?\sin(?=\s|$)/u, "")(rest));
        if (word === "case" && fixed) settle(top(), "fixed");
        if (word === "for") {
          const [, list = ""] = Str.split(/\sin(?:\s+|$)/u)(rest);
          if (list === "") top().dead = true;
          top().settled = !/[$*?]/u.test(list);
        }
        head = "";
      } else if (word === "function") {
        inFunction = true;
        head = Str.endsWith("{")(rest) ? "{" : "";
      } else if (word === "{") {
        open(word, negated);
        head = rest;
      } else if (word === "!") {
        negated = !negated;
        head = rest;
      } else if (CLOSERS.has(word)) {
        close();
        head = rest;
      } else break;
    }
    const live = [head, ...Arr.drop(texts, 1)];
    const flow = { texts: live, operators, last, pipefail };
    if (top().condition && Arr.some(live, (command) => command !== ""))
      settle(top(), conditionOutcome({ texts: live, operators, negated }));
    const pattern = top().kind === "(" ? frames[frames.length - 2] : top();
    if (
      pattern?.kind === "case" &&
      Arr.some([...live, inlinePattern], (part) => /^\*+$/u.test(part))
    ) {
      pattern.total = true;
      pattern.settled = true;
    }
    if (closed !== undefined) {
      const after = Str.slice(statement.parts[0]?.end ?? 0)(text);
      const ends =
        operators[operators.length - 1] === "&" && COLLECTS.test(after)
          ? Arr.dropRight(operators, 1)
          : operators;
      const lost =
        Arr.some(ends, (operator) => operator === "&&" || operator === "||") ||
        swallows({ ...flow, operators: ends });
      for (const member of closed.members) {
        if (lost || top().condition) member.enforced = false;
        top().members.push(member);
      }
    }
    const reachable = () =>
      !root.dead && !Arr.some(frames, (f) => f.lost || f.dead || f.condition);
    let skipped = false;
    const lost = swallows(flow) || !(errexit || last);
    for (const [at, part] of statement.parts.entries()) {
      const command = live[at] ?? "";
      const inner = at > 0 ? insideCompound(command) : command;
      const [name = "", ...args] = commandWords(inner);
      const builtin = unquoted(name);
      if (command === "" || (closed !== undefined && at === 0)) continue;
      const leaves =
        builtin === "exit" ||
        builtin === "return" ||
        replacesShell(inner) ||
        (builtin === "eval" && CONTROL.test(unquoted(inner)));
      const succeeds = leaves && !FAILS.test(Arr.join([builtin, ...args], " "));
      const runs = reachable() && !skipped && !lost && !succeeds;
      const executable =
        name !== "" &&
        !Str.startsWith("!")(name) &&
        !VARIABLE.test(name) &&
        !LOOKUP.test(command) &&
        !INERT.has(nameOf(name));
      const element: Element = {
        start: part.start,
        end: part.end,
        setup: SETUP.has(nameOf(name)),
        external:
          !SETUP.has(nameOf(name)) &&
          !TESTS.has(nameOf(name)) &&
          !BUILTINS.has(nameOf(name)),
        writes: runs && />(?!&|\s*\/dev\/null)/u.test(command),
        enforced: runs && !(at === 0 && negated) && executable,
        live: reachable() && !skipped && !succeeds && executable,
      };
      elements.push(element);
      if (at > 0 && Str.startsWith("function ")(command)) {
        element.enforced = false;
        if (Str.endsWith("{")(command)) open("{", true);
        else inFunction = true;
      }
      if (at > 0 && COMPOUND.test(command)) {
        element.enforced = false;
        for (const word of Str.split(/\s+/u)(command)) {
          if (word === "!") continue;
          if (!COMPOUND.test(word)) break;
          open(word, true);
          top().settled = true;
          if (HEADED.has(word)) break;
        }
      }
      top().members.push(element);
      let ended = unquoted(Str.split(/\s+/u)(inner)[0]) !== "set";
      if (builtin === "set")
        for (const [i, arg] of args.entries()) {
          const on = Str.startsWith("-")(arg);
          const option = takesName(arg) ? args[i + 1] : undefined;
          if (!on && !Str.startsWith("+")(arg) && !takesName(args[i - 1]))
            ended = true;
          if (arg === "--" || arg === "-") ended = true;
          if (on && (ended || frames.length > 0 || operators.length > 0))
            continue;
          if (/^[-+][a-z]*e/u.test(arg) || option === "errexit") errexit = on;
          if (option === "pipefail") pipefail = on;
        }
      if (builtin === "trap" && !/exit_[1-9]/u.test(command))
        root.dead ||= /exit(?:_|$)/u.test(command);
      if (leaves && (operators.length === 0 || succeeds))
        leave(succeeds ? "succeed" : "fail");
      if (builtin === "break" || builtin === "continue")
        leave("loop", 0, loopLevels(args[0]));
      const outcome = conditionOutcome({
        texts: [command],
        operators: [],
        negated: at === 0 && negated,
      });
      skipped ||=
        operators[at] === "&&" &&
        (leaves || outcome === "never" || outcome === "fixed");
    }
    if (statement.opens) open("(", negated || operators.length > 0);
    if (statement.caseEnd) nextBranch();
    previous = Arr.drop(elements, listed);
  }
  if (!balanced || frames.length > 0)
    for (const element of elements) element.enforced = false;
  return { data, elements };
};

export const commandEnforced = (input: {
  readonly run: string;
  readonly required: string | undefined;
  readonly shell: string | undefined;
}): boolean => {
  const { run, required, shell } = input;
  const { data, elements } = collect(run, shell);
  if (required === undefined)
    return Arr.some(elements, (e) => (e.enforced && !e.setup) || e.writes);
  let matched = false;
  for (
    let from = indexFrom(run, required, 0);
    from >= 0;
    from = indexFrom(run, required, from + 1)
  ) {
    const end = from + required.length;
    const touched = Arr.filter(elements, (e) => e.start < end && from < e.end);
    const [element] = touched;
    if (
      element !== undefined &&
      data[from] === false &&
      endsWord({ run, required, from, data }) &&
      startsCommand({ run, required, from, element }) &&
      touched.length > 0
    ) {
      if (Arr.some(touched, (e) => e.live && !e.enforced)) return false;
      if (Arr.every(touched, (e) => e.enforced)) matched = true;
    }
  }
  return matched;
};
