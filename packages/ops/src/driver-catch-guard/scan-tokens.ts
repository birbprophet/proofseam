import * as Arr from "effect/Array";
import * as Str from "effect/String";

export interface Token {
  readonly text: string;
  readonly literal: string;
  readonly holes: ReadonlyArray<ReadonlyArray<Token>>;
  readonly kind: "word" | "string" | "char" | "symbol";
  readonly line: number;
  readonly column: number;
}

interface Span {
  readonly start: number;
  readonly end: number;
}

export interface Lexeme {
  readonly kind: Token["kind"];
  readonly end: number;
  readonly holes?: ReadonlyArray<Span>;
}

export interface Place {
  readonly index: number;
  readonly line: number;
  readonly lineStart: number;
  readonly lineAscii: boolean;
}

export interface Finding {
  readonly line: number;
  readonly declaration: string;
  readonly reason: string;
}

export const WORD_Y =
  /(?:«[^«»\n]+»|[\p{L}_][\p{L}\p{N}_'!?₀-₉]*)(?:\.(?:«[^«»\n]+»|[\p{L}_][\p{L}\p{N}_'!?₀-₉]*))*/uy;
export const RAW_STRING_Y = /r(#*)"/uy;
export const DECIMAL = /^\d[\d_]*$/u;
export const SWALLOWERS: ReadonlySet<string> = new Set([
  "observing",
  "observing?",
  "commitIfNoEx",
  "commitIfNoEx?",
  "commitWhenSome?",
  "commitWhenSomeNoEx?",
  "toIO'",
  "toBaseIO",
  "toOption",
  "orElse",
  "orElse'",
  "orElseLazy",
  "orelse",
  "firstM",
  "isDefEqGuarded",
  "isExprDefEqGuarded",
  "isTypeCorrect",
  "optional",
  "unsafeIO",
  "unsafeEIO",
  "unsafeBaseIO",
]);
export const CLOSER: ReadonlyMap<string, string> = new Map([
  ["(", ")"],
  ["[", "]"],
  ["{", "}"],
  ["⟨", "⟩"],
  ["⦃", "⦄"],
  ["‹", "›"],
]);
export const OPEN: ReadonlySet<string> = new Set(CLOSER.keys());
export const CLOSE: ReadonlySet<string> = new Set(CLOSER.values());
export const PROTECTED: ReadonlySet<string> = new Set([
  "die",
  "unresolved",
  "throw",
  "pure",
  "saveState",
]);
export const DECLARED: ReadonlySet<string> = new Set([":=", "where", "|"]);
export const BOUND: ReadonlySet<string> = new Set([":=", "←", "|"]);
export const DECLARATIONS: ReadonlySet<string> = new Set([
  "def",
  "abbrev",
  "instance",
  "structure",
  "inductive",
]);
export const STATE_SEARCH = "splitAndRefute";
export const ABORTS: ReadonlyMap<string, ReadonlyArray<string>> = new Map([
  [
    "die",
    Str.split(" ")("def die ( s : String ) : IO α := throw <| IO.userError s"),
  ],
  [
    "unresolved",
    [
      ...Str.split(" ")(
        "def unresolved ( what : String ) : Meta.MetaM α := throw <| Exception.error . missing <| . tagged ` runtime.maxHeartbeats m!"
      ),
      '"{what} unresolved"',
    ],
  ],
]);
const RESULT_MATCH = Str.split(" ")(
  "with | . ok ( ( v , _ ) , _ ) => pure v | . error e => die ( ← e.toMessageData.toString )"
);
const COMMAND_MATCH = Str.split(" ")(
  "with | . error e => die ( ← e.toMessageData.toString ) |"
);
const SAME_CHECK = Str.split(" ")(
  "unless same matches . ok true do throw <| IO.userError"
);
export const AUDITED_FORMS: ReadonlyArray<ReadonlyArray<string>> = [
  [
    "elab",
    '"import_state% "',
    ...Str.split(" ")(
      "n : ident : term => Term.mkConst ( mkPrivateNameCore ` Lean.Environment n.getId )"
    ),
  ],
  Str.split(" ")(
    "private local instance : MonadEnv ( ReaderT Environment IO ) := ⟨ read , fun _ => pure ( ) ⟩"
  ),
  ["open", "Lean"],
  ["open", "Lean", "Elab"],
  ...Arr.map(
    ["checkEntries", "checkSimpEntries", "checkGeneratedEntries", "codeRecord"],
    (name) => ["attribute", "[", "implemented_by", `${name}Unsafe`, "]", name]
  ),
];
export const TARGET_STOPS: ReadonlySet<string> = new Set([
  ",",
  ";",
  ":=",
  "=>",
  "←",
  "|",
  ...OPEN,
]);
export const TYPE_STOPS: ReadonlySet<string> = new Set([
  ",",
  ";",
  "=>",
  "←",
  "|",
  ":",
]);
export const BLOCK_LEADS: ReadonlySet<string> = new Set([
  "do",
  "where",
  "try",
  "repeat",
]);
export const BRANCH_LEADS: ReadonlySet<string> = new Set([
  ";",
  "=>",
  "then",
  "else",
  "with",
]);
const SIBLING_ENDS: ReadonlySet<string> = new Set([
  ",",
  "def",
  "partial",
  "unsafe",
  "private",
  "abbrev",
  "structure",
  "inductive",
  "attribute",
  "open",
  "elab",
  "mutual",
  "end",
]);
export const AUDITED: ReadonlySet<string> = new Set([
  "elab",
  "open",
  "instance",
  "attribute",
]);
export const PLACEHOLDER = "\u{E000}";

const stringEnd = (source: string, start: number): number => {
  let index = start + 1;
  while (index < source.length) {
    if (source[index] === "\\") index += 2;
    else if (source[index] === '"') return index + 1;
    else index += 1;
  }
  return -1;
};

const isBlank = (char: string | undefined): boolean =>
  char === " " || char === "\n";

const matchAt = (re: RegExp, source: string, index: number) => {
  re.lastIndex = index;
  return re.exec(source);
};

const moveTo = (source: string, from: Place, index: number): Place => {
  let { line, lineStart, lineAscii } = from;
  for (let at = from.index; at < index; at += 1) {
    const ch = source[at];
    if (ch === "\n") {
      line += 1;
      lineStart = at + 1;
      lineAscii = true;
    } else if (ch !== undefined && ch >= "\x80") {
      lineAscii = false;
    }
  }
  return { index, line, lineStart, lineAscii };
};

const outsideHoles = (
  source: string,
  span: Span,
  holes: ReadonlyArray<Span>
): string =>
  holes.length === 0
    ? Str.slice(span.start, span.end)(source)
    : Arr.join(
        Arr.map([...holes, { start: span.end, end: 0 }], ({ start }, nth) =>
          Str.slice(holes[nth - 1]?.end ?? span.start, start)(source)
        ),
        " "
      );

const lastName = (text: string): string =>
  Str.replaceAll(/[«»]/gu, "")(Str.split(".")(text).at(-1) ?? text);

const matchesAt = (
  tokens: ReadonlyArray<Token>,
  start: number,
  expected: ReadonlyArray<string>
): boolean =>
  start >= 0 &&
  Arr.every(expected, (text, offset) => tokens[start + offset]?.text === text);

const groupEnd = (tokens: ReadonlyArray<Token>, start: number): number => {
  if (!OPEN.has(tokens[start]?.text ?? "")) return start + 1;
  let depth = 0;
  for (let at = start; at < tokens.length; at += 1) {
    const text = tokens[at]?.text ?? "";
    if (OPEN.has(text)) depth += 1;
    if (CLOSE.has(text)) depth -= 1;
    if (depth === 0) return at + 1;
  }
  return -1;
};

const groupStart = (tokens: ReadonlyArray<Token>, end: number): number => {
  let depth = 0;
  for (let at = end; at >= 0; at -= 1) {
    const text = tokens[at]?.text ?? "";
    if (CLOSE.has(text)) depth += 1;
    if (OPEN.has(text)) depth -= 1;
    if (depth === 0) return at;
  }
  return -1;
};

const zoneEnd = (
  tokens: ReadonlyArray<Token>,
  start: number,
  ends: ReadonlySet<string>
): number => {
  let at = start;
  while (at < tokens.length) {
    const text = tokens[at]?.text ?? "";
    if (ends.has(text) || CLOSE.has(text)) return at;
    at = groupEnd(tokens, at);
    if (at < 0) return tokens.length;
  }
  return at;
};

const isFirstOnLine = (tokens: ReadonlyArray<Token>, at: number): boolean =>
  (tokens[at - 1]?.line ?? 0) < (tokens[at]?.line ?? 0);

const stepBack = (tokens: ReadonlyArray<Token>, at: number): number =>
  OPEN.has(tokens[at - 1]?.text ?? "") ? at - 1 : groupStart(tokens, at - 1);

const isPlainField = (tokens: ReadonlyArray<Token>, at: number): boolean =>
  tokens[at]?.kind === "word" &&
  (tokens[at + 1]?.text === ":" || tokens[at + 1]?.text === ":=");

const hasSibling = (tokens: ReadonlyArray<Token>, at: number): boolean =>
  tokens[zoneEnd(tokens, at + 1, SIBLING_ENDS)]?.text === ",";

const isResultChecked = (tokens: ReadonlyArray<Token>, at: number): boolean => {
  if (tokens[at]?.text === "EIO.toIO'")
    return matchesAt(tokens, groupEnd(tokens, at + 1), COMMAND_MATCH);
  if (tokens[at]?.text !== "toIO'" || tokens[at - 1]?.text !== ".")
    return false;
  const start = groupStart(tokens, at - 2);
  return (
    (matchesAt(tokens, start - 2, ["match", "←"]) &&
      matchesAt(tokens, at + 1, RESULT_MATCH)) ||
    (matchesAt(tokens, start - 3, ["let", "same", "←"]) &&
      matchesAt(tokens, at + 1, SAME_CHECK))
  );
};

const isLookupFallback = (tokens: ReadonlyArray<Token>, at: number): boolean =>
  matchesAt(tokens, at - 2, ["locals.find?", "name"]) &&
  matchesAt(tokens, at + 1, ["env.find?", "name"]);

const readInterpolated = (
  source: string,
  start: number,
  holeEnd: (src: string, at: number) => number
): Lexeme => {
  const holes: Array<Span> = [];
  let index = start + 1;
  while (index >= 0 && index < source.length) {
    if (source[index] === "\\") index += 2;
    else if (source[index] === '"')
      return { kind: "string", end: index + 1, holes };
    else if (source[index] === "{") {
      const end = holeEnd(source, index + 1);
      holes.push({ start: index + 1, end: end - 1 });
      index = end;
    } else index += 1;
  }
  return { kind: "string", end: -1, holes: [] };
};

const patternEnd = (
  tokens: ReadonlyArray<Token>,
  start: number,
  patternEnds: ReadonlySet<string>
): number => {
  const end = zoneEnd(tokens, start, patternEnds);
  return tokens[end]?.text === "=>" ? end : start;
};

const definesArguments = (
  tokens: ReadonlyArray<Token>,
  start: number,
  statements: ReadonlySet<string>
): boolean => {
  let at = start;
  while (at >= 0 && at < tokens.length) {
    const token = tokens[at];
    const text = token?.text ?? "";
    if (text === ":" || text === ":=" || text === "←" || text === "@")
      return true;
    if (
      statements.has(text) ||
      token?.kind === "string" ||
      (token?.kind === "symbol" && !OPEN.has(text))
    )
      return false;
    at = groupEnd(tokens, at);
  }
  return false;
};

const headerEnds = (
  tokens: ReadonlyArray<Token>,
  bindingEnds: ReadonlyMap<string, ReadonlySet<string>>,
  isLead: (text: string) => boolean
): ReadonlySet<number> =>
  new Set(
    Arr.flatMap(tokens, ({ text }, at) => {
      const ends = bindingEnds.get(text);
      return ends === undefined || !isLead(text)
        ? []
        : [zoneEnd(tokens, at + 1, ends)];
    })
  );

const isRuntimeCatchClosed = (
  tokens: ReadonlyArray<Token>,
  at: number,
  failingBodyLength: (
    toks: ReadonlyArray<Token>,
    start: number,
    binder: string
  ) => number
): boolean => {
  const handler = groupEnd(tokens, at + 1);
  const binder = tokens[handler + 2];
  if (
    handler < 0 ||
    binder?.kind !== "word" ||
    !matchesAt(tokens, handler, ["(", "fun", binder.text, "=>"])
  )
    return false;
  const body = handler + 4;
  const failing = failingBodyLength(tokens, body, binder.text);
  return failing > 0 && tokens[body + failing]?.text === ")";
};

export const scanTokenOps = {
  definesArguments,
  groupEnd,
  groupStart,
  hasSibling,
  headerEnds,
  isBlank,
  isFirstOnLine,
  isLookupFallback,
  isPlainField,
  isResultChecked,
  isRuntimeCatchClosed,
  lastName,
  matchAt,
  matchesAt,
  moveTo,
  outsideHoles,
  patternEnd,
  readInterpolated,
  stepBack,
  stringEnd,
  zoneEnd,
};
