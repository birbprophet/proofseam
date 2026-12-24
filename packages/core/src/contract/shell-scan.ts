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
  condition: boolean;
  dead: boolean;
}
interface Element {
  readonly start: number;
  readonly end: number;
  readonly writes: boolean;
  enforced: boolean;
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
const VARIABLE = /^_?\$[^/]*$/u;
const LOOKUP = /(?:^|\s)command\s+-[vV]/u;
const FUNCTION = /(^|\s)([\w-]+)\s*$/u;
const HEREDOC = /^<<-?\s*(["']?)([A-Za-z_][A-Za-z0-9_]*)\1/u;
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
const NEVER = /^(?:false|!\s*(?:true|:))$/u;
const ALWAYS = /^(?:true|:|!\s*false)$/u;

const indexFrom = (text: string, needle: string, from: number): number =>
  Option.match(Str.indexOf(needle)(Str.slice(from)(text)), {
    onNone: () => -1,
    onSome: (index) => index + from,
  });
const nameOf = (word: string): string =>
  Str.replaceAll(/^.*\/|["'\\_]/gu, "")(word);

const substitutionEnd = (text: string, from: number): number => {
  let depth = 0;
  let quote = "";
  for (let at = from; at < text.length; at += 1) {
    const ch = text[at] ?? "";
    if (ch === "\\" && quote !== "'") at += 1;
    else if (quote !== "") quote = ch === quote ? "" : quote;
    else if (ch === "'" || ch === '"') quote = ch;
    else if (ch === "(") depth += 1;
    else if (ch === ")") {
      depth -= 1;
      if (depth === 0)
        return /\bcase\b/u.test(Str.slice(from, at)(text))
          ? text.length
          : at + 1;
    }
  }
  return text.length;
};

const afterHeredoc = (
  text: string,
  from: number,
  delimiter: string
): number => {
  let at = from;
  while (at < text.length) {
    const next = indexFrom(text, "\n", at);
    const end = next < 0 ? text.length : next;
    if (Str.trim(Str.slice(at, end)(text)) === delimiter) return end;
    at = end + 1;
  }
  return text.length;
};

const scan = (text: string) => {
  const data = Arr.makeBy(text.length, () => false);
  const statements: Array<Statement> = [];
  const heredocs: Array<string> = [];
  let parts: Array<Part> = [];
  let operators: Array<string> = [];
  let source = "";
  let start = 0;
  let quote = "";
  let closes = false;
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
      hide(substitutionEnd(text, at));
      continue;
    }
    if (quote !== "'" && ch === "`") {
      const end = indexFrom(text, "`", at + 1);
      source += "_";
      hide(end < 0 ? text.length : end + 1);
      continue;
    }
    if (quote !== "" || ch === "'" || ch === '"') {
      if (quote === "") quote = ch;
      else if (ch === quote) quote = "";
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
      heredocs.push(heredoc[2] ?? "");
      at += heredoc[0].length;
      continue;
    }
    if (ch === "(" && next === ")" && FUNCTION.test(source)) {
      source = Str.replace(FUNCTION, "$1function $2 ")(source);
      at += 2;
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

const commandWords = (text: string): ReadonlyArray<string> => {
  let words = Arr.filter(Str.split(/\s+/u)(text), (word) => word !== "");
  while (ASSIGNMENT.test(words[0] ?? "") || WRAPPERS.has(words[0] ?? ""))
    words = Arr.drop(words, 1);
  return words;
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

const collect = (text: string, shell: string | undefined) => {
  const { data, statements, closed: terminated } = scan(text);
  const elements: Array<Element> = [];
  const frames: Array<Frame> = [];
  const frameOf = (kind: string, lost: boolean): Frame => ({
    kind,
    members: [],
    lost,
    condition: false,
    dead: false,
  });
  const root = frameOf("", false);
  let pipefail = shell === "bash";
  let errexit = true;
  let inFunction = false;
  let balanced = terminated;
  const top = () => frames[frames.length - 1] ?? root;
  const open = (kind: string, lost: boolean) => {
    frames.push(frameOf(kind, lost || inFunction));
    inFunction = false;
  };
  const lastBusy = Option.getOrElse(
    Arr.findLastIndex(statements, (s) =>
      Arr.some(s.parts, (part) => part.text !== "")
    ),
    () => -1
  );
  for (const [index, statement] of statements.entries()) {
    const { operators } = statement;
    const last = index >= lastBusy;
    const texts = Arr.map(statement.parts, (part) => part.text);
    let head = texts[0] ?? "";
    let closed: Frame | undefined;
    let negated = false;
    const close = () => {
      closed = frames.pop();
    };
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
        if (word !== "elif") open(word, negated);
        top().condition = true;
        const never = word === "until" ? ALWAYS : NEVER;
        top().dead ||= operators.length === 0 && never.test(rest);
        head = rest;
      } else if (word === "then" || word === "do") {
        top().condition = false;
        head = rest;
      } else if (word === "else") {
        top().condition = false;
        top().dead = false;
        head = rest;
      } else if (HEADED.has(word)) {
        open(word, negated);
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
    const reachable =
      !root.dead && !Arr.some(frames, (f) => f.lost || f.dead || f.condition);
    const lost = swallows(flow) || !(errexit || last);
    for (const [at, part] of statement.parts.entries()) {
      const command = live[at] ?? "";
      const [name = "", ...args] = commandWords(command);
      if (command === "" || (closed !== undefined && at === 0)) continue;
      const leaves =
        name === "exit" || name === "return" || /^exec\s/u.test(command);
      const succeeds = leaves && !FAILS.test(command);
      const runs = reachable && !lost && !succeeds;
      const element: Element = {
        start: part.start,
        end: part.end,
        writes: runs && />(?!&|\s*\/dev\/null)/u.test(command),
        enforced:
          runs &&
          name !== "" &&
          !(at === 0 && negated) &&
          !Str.startsWith("!")(name) &&
          !VARIABLE.test(name) &&
          !LOOKUP.test(command) &&
          !INERT.has(nameOf(name)),
      };
      elements.push(element);
      if (at > 0 && name === "function") {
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
          if (HEADED.has(word)) break;
        }
      }
      top().members.push(element);
      if (name === "set")
        for (const [i, arg] of args.entries()) {
          const on = Str.startsWith("-")(arg);
          const option = /^[-+][a-z]*o$/u.test(arg) ? args[i + 1] : undefined;
          if (on && (frames.length > 0 || operators.length > 0)) continue;
          if (/^[-+][a-z]*e/u.test(arg) || option === "errexit") errexit = on;
          if (option === "pipefail") pipefail = on;
        }
      if (name === "trap" && !/exit_[1-9]/u.test(command))
        root.dead ||= /exit(?:_|$)/u.test(command);
      if (leaves && (operators.length === 0 || succeeds)) top().dead = true;
    }
    if (statement.opens) open("(", negated || operators.length > 0);
    if (statement.caseEnd) top().dead = false;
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
    return Arr.some(elements, (e) => e.enforced || e.writes);
  for (
    let from = indexFrom(run, required, 0);
    from >= 0;
    from = indexFrom(run, required, from + 1)
  ) {
    const end = from + required.length;
    const touched = Arr.filter(elements, (e) => e.start < end && from < e.end);
    const leading = Str.slice(touched[0]?.start ?? from, from)(run);
    const printed = Arr.some(Str.split(/\s+/u)(leading), (word) =>
      INERT.has(nameOf(word))
    );
    if (
      !printed &&
      data[from] === false &&
      touched.length > 0 &&
      Arr.every(touched, (e) => e.enforced)
    )
      return true;
  }
  return false;
};
