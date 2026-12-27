import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Result from "effect/Result";
import * as Str from "effect/String";

interface Token {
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

interface Lexeme {
  readonly kind: Token["kind"];
  readonly end: number;
  readonly holes?: ReadonlyArray<Span>;
}

interface Place {
  readonly index: number;
  readonly line: number;
  readonly lineStart: number;
  readonly lineAscii: boolean;
}

interface Finding {
  readonly line: number;
  readonly declaration: string;
  readonly reason: string;
}

const WORD =
  /^(?:«[^«»\n]+»|[\p{L}_][\p{L}\p{N}_'!?₀-₉]*)(?:\.(?:«[^«»\n]+»|[\p{L}_][\p{L}\p{N}_'!?₀-₉]*))*/u;
const WORD_Y =
  /(?:«[^«»\n]+»|[\p{L}_][\p{L}\p{N}_'!?₀-₉]*)(?:\.(?:«[^«»\n]+»|[\p{L}_][\p{L}\p{N}_'!?₀-₉]*))*/uy;
export const isLeanWord = (text: string): boolean =>
  WORD.exec(text)?.[0] === text;
const CHAR_Y = /'(?:\\(?:x[\da-fA-F]{2}|u[\da-fA-F]{4}|[\\'"nrt])|[^\\'\n])'/uy;
const RAW_STRING_Y = /r(#*)"/uy;
const REFUSED = /^(?:--|\/-|\s)/u;
const NUMBER_Y = /\d[\p{L}\p{N}_]*/uy;
const DECIMAL = /^\d[\d_]*$/u;
const SYMBOL_Y = /(?:<\|>|<\|\||<\|(?!\|)|\|>|=>|:=|::|←|->)/uy;
const CATCHING = /catch/iu;
const SWALLOWERS: ReadonlySet<string> = new Set([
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
const INTERPOLATES = /(?:^|[^\p{L}\p{N}_'!?.»])[fms]!$/u;
const UNSUPPORTED: ReadonlySet<string> = new Set(
  Str.split(" ")(
    "Prop Sort StateRefT add_decl_doc assert! assert_not_exists assert_not_imported at axiom bif binder_predicate builtin_cbv_simproc builtin_cbv_simproc_decl builtin_dsimproc builtin_dsimproc_decl builtin_grind_propagator builtin_initialize builtin_simproc builtin_simproc_decl by by? by_elab calc cbv_eval cbv_simproc cbv_simproc_decl class coinductive coinductive_fixpoint dbg_trace debug_assert! declare_bitwise_int_theorems declare_bitwise_uint_theorems declare_command_config_elab declare_command_config_elab_legacy declare_config_elab declare_config_elab_legacy declare_core_config_elab declare_decidable_int_quantifiers declare_decidable_uint_quantifiers declare_eval_bin declare_eval_bin_bitwise declare_eval_bin_bool_pred declare_int_theorems declare_simp_like_tactic declare_sint_simprocs declare_syntax_cat declare_term_config_elab declare_uint_simprocs declare_uint_theorems decreasing_by def_eval_config_item deprecated_module deprecated_syntax docs_to_verso dsimproc dsimproc_decl elab_rules elab_stx_quot eval_prec eval_prio example exists export extends finally forall from generalizing grind_annotated grind_pattern grind_propagator have haveI hiding idbg include include_str inductive_fixpoint inferInstanceAs infix infixl infixr init_grind_norm init_quot initialize leading_parser letI let_delayed let_expr let_fun let_tmp logNamedError logNamedErrorAt logNamedWarning logNamedWarningAt macro macro_rules match_expr max_prec meta mod_cast monotonicity_by namespace nat_lit no_index nofun nomatch noncomputable nonrec norm_cast_add_elim notation omit opaque panic! partial_fixpoint postfix prefix println! protected public recall recall? recommended_spelling register_builtin_option register_error_explanation register_grind_attr register_label_attr register_linter_set register_option register_parser_alias register_simp_attr register_sym_dsimp register_sym_simp register_sym_simp_attr register_tactic_tag register_try?_tactic renaming reportDbgIssue! reportEMatchIssue! reportIssue! reprove run_cmd run_elab run_meta seal section set_library_suggestions set_option show show_panel_widgets show_term show_term_elab simproc simproc_decl sorry suffices syntax tactic_alt tactic_extension tactic_name tactic_tag termination_by termination_by? test_extern theorem throwErrorAt throwNamedError throwNamedErrorAt trailing_parser unif_hint universe unlock_limits unreachable! unseal until using using! variable with_annotate_term with_weak_namespace without_expected_type ∀ ∃ ↦"
  )
);
const CLOSER: ReadonlyMap<string, string> = new Map([
  ["(", ")"],
  ["[", "]"],
  ["{", "}"],
  ["⟨", "⟩"],
  ["⦃", "⦄"],
  ["‹", "›"],
]);
const OPEN: ReadonlySet<string> = new Set(CLOSER.keys());
const CLOSE: ReadonlySet<string> = new Set(CLOSER.values());
const PROTECTED: ReadonlySet<string> = new Set([
  "die",
  "unresolved",
  "throw",
  "pure",
  "saveState",
]);
const DECLARED: ReadonlySet<string> = new Set([":=", "where", "|"]);
const BOUND: ReadonlySet<string> = new Set([":=", "←", "|"]);
const BINDING_ENDS: ReadonlyMap<string, ReadonlySet<string>> = new Map([
  ...Arr.map(
    ["def", "abbrev", "instance", "structure", "inductive", "rec", "where"],
    (lead) => [lead, DECLARED] as const
  ),
  ...Arr.map(["let", "mut"], (lead) => [lead, BOUND] as const),
  ["fun", new Set(["=>"])],
  ["catch", new Set(["=>"])],
]);
const STATEMENTS: ReadonlySet<string> = new Set([
  ...BINDING_ENDS.keys(),
  "for",
  "if",
  "then",
  "else",
  "do",
  "match",
  "with",
  "return",
  "unless",
  "while",
  "try",
  "break",
  "continue",
]);
const DECLARATIONS: ReadonlySet<string> = new Set([
  "def",
  "abbrev",
  "instance",
  "structure",
  "inductive",
]);
const STATE_SEARCH = "splitAndRefute";
const ABORTS: ReadonlyMap<string, ReadonlyArray<string>> = new Map([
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
const PATTERN_ENDS: ReadonlySet<string> = new Set([
  "=>",
  ":=",
  "←",
  "|",
  ...STATEMENTS,
]);
const SAME_CHECK = Str.split(" ")(
  "unless same matches . ok true do throw <| IO.userError"
);

const AUDITED_FORMS: ReadonlyArray<ReadonlyArray<string>> = [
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
const TARGET_STOPS: ReadonlySet<string> = new Set([
  ",",
  ";",
  ":=",
  "=>",
  "←",
  "|",
  ...OPEN,
]);
const TYPE_STOPS: ReadonlySet<string> = new Set([
  ",",
  ";",
  "=>",
  "←",
  "|",
  ":",
]);
const BLOCK_LEADS: ReadonlySet<string> = new Set([
  "do",
  "where",
  "try",
  "repeat",
]);
const BRANCH_LEADS: ReadonlySet<string> = new Set([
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
const PLACEHOLDER = "\u{E000}";

const stringEnd = (source: string, start: number): number => {
  let index = start + 1;
  while (index < source.length) {
    if (source[index] === "\\") index += 2;
    else if (source[index] === '"') return index + 1;
    else index += 1;
  }
  return -1;
};

const nest = (expected: Array<string>, text: string): boolean => {
  const closer = CLOSER.get(text);
  if (closer !== undefined) expected.push(closer);
  return !CLOSE.has(text) || expected.pop() === text;
};

const isBlank = (char: string | undefined): boolean =>
  char === " " || char === "\n";

const holeEnd = (source: string, start: number): number => {
  const expected = ["}"];
  let index = start;
  while (index >= 0 && index < source.length) {
    if (!nest(expected, source[index] ?? "")) return -1;
    if (expected.length === 0) return index + 1;
    index = isBlank(source[index]) ? index + 1 : tokenAt(source, index).end;
  }
  return -1;
};

const readInterpolated = (source: string, start: number): Lexeme => {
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

const readString = (source: string, start: number): Lexeme => {
  const read = readInterpolated(source, start);
  return INTERPOLATES.test(Str.slice(Math.max(0, start - 3), start)(source)) ||
    read.end === stringEnd(source, start)
    ? read
    : { ...read, end: -1 };
};

const matchAt = (re: RegExp, source: string, index: number) => {
  re.lastIndex = index;
  return re.exec(source);
};

const tokenAt = (source: string, index: number): Lexeme => {
  const rest = Str.slice(index, index + 2)(source);
  if (REFUSED.test(rest)) return { kind: "symbol", end: -1 };
  const ch = source[index];
  if (ch === '"') return readString(source, index);
  if (ch === "r") {
    const raw = matchAt(RAW_STRING_Y, source, index);
    if (raw !== null) {
      const close = `"${raw[1] ?? ""}`;
      const searchStart = index + raw[0].length;
      const offset = Str.indexOf(close)(Str.slice(searchStart)(source));
      return {
        kind: "string",
        end: Option.isNone(offset)
          ? -1
          : searchStart + offset.value + close.length,
      };
    }
  }
  if (ch === "'") {
    const char = matchAt(CHAR_Y, source, index);
    if (char !== null) return { kind: "char", end: index + char[0].length };
  }
  if (ch !== undefined && ch >= "0" && ch <= "9") {
    const number = matchAt(NUMBER_Y, source, index)?.[0];
    if (number !== undefined)
      return {
        kind: "word",
        end: DECIMAL.test(number) ? index + number.length : -1,
      };
  }
  const word = matchAt(WORD_Y, source, index);
  if (word !== null) return { kind: "word", end: index + word[0].length };
  const symbol = matchAt(SYMBOL_Y, source, index);
  if (symbol !== null) return { kind: "symbol", end: index + symbol[0].length };
  const point = String.fromCodePoint(
    Option.getOrElse(Str.codePointAt(index)(source), () => 0)
  );
  return {
    kind: "symbol",
    end:
      point === "'" || point === "«" || point === "»"
        ? -1
        : index + point.length,
  };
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

const lexLean = (
  source: string,
  from: Place = { index: 0, line: 1, lineStart: 0, lineAscii: true },
  stop: number = source.length
): Result.Result<ReadonlyArray<Token>, string> => {
  const tokens: Array<Token> = [];
  let place = from;
  while (place.index < stop) {
    const { index, line, lineStart, lineAscii } = place;
    if (isBlank(source[index])) place = moveTo(source, place, index + 1);
    else {
      const { kind, end, holes = [] } = tokenAt(source, index);
      if (end < 0) return Result.fail(`line ${String(line)}: unreadable token`);
      const inner: Array<ReadonlyArray<Token>> = [];
      for (const hole of holes) {
        const lexed = lexLean(
          source,
          moveTo(source, place, hole.start),
          hole.end
        );
        if (Result.isFailure(lexed)) return lexed;
        inner.push(lexed.success);
      }
      const text = Str.slice(index, end)(source);
      tokens.push({
        text,
        literal:
          holes.length === 0
            ? text
            : outsideHoles(source, { start: index, end }, holes),
        holes: inner,
        kind,
        line,
        column: lineAscii
          ? index - lineStart
          : Array.from(Str.slice(lineStart, index)(source)).length,
      });
      place = moveTo(source, place, end);
    }
  }
  return Result.succeed(tokens);
};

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

const patternEnd = (tokens: ReadonlyArray<Token>, start: number): number => {
  const end = zoneEnd(tokens, start, PATTERN_ENDS);
  return tokens[end]?.text === "=>" ? end : start;
};

const generatorStart = (tokens: ReadonlyArray<Token>, end: number): number => {
  let at = end;
  while (at > 0) {
    const text = tokens[at - 1]?.text ?? "";
    if (text === "," || PATTERN_ENDS.has(text) || OPEN.has(text)) return at;
    at = groupStart(tokens, at - 1);
  }
  return 0;
};

const definesArguments = (
  tokens: ReadonlyArray<Token>,
  start: number
): boolean => {
  let at = start;
  while (at >= 0 && at < tokens.length) {
    const token = tokens[at];
    const text = token?.text ?? "";
    if (text === ":" || text === ":=" || text === "←" || text === "@")
      return true;
    if (
      STATEMENTS.has(text) ||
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
  isLead: (text: string) => boolean
): ReadonlySet<number> =>
  new Set(
    Arr.flatMap(tokens, ({ text }, at) => {
      const ends = BINDING_ENDS.get(text);
      return ends === undefined || !isLead(text)
        ? []
        : [zoneEnd(tokens, at + 1, ends)];
    })
  );

const isFirstOnLine = (tokens: ReadonlyArray<Token>, at: number): boolean =>
  (tokens[at - 1]?.line ?? 0) < (tokens[at]?.line ?? 0);

const stepBack = (tokens: ReadonlyArray<Token>, at: number): number =>
  OPEN.has(tokens[at - 1]?.text ?? "") ? at - 1 : groupStart(tokens, at - 1);

const isClosedType = (
  tokens: ReadonlyArray<Token>,
  colon: number,
  before: number
): boolean => {
  let at = colon + 1;
  while (at > 0 && at < before) {
    const text = tokens[at]?.text ?? "";
    if (text === ":=") return true;
    if (STATEMENTS.has(text) || TYPE_STOPS.has(text)) return false;
    at = groupEnd(tokens, at);
  }
  return false;
};

const isInsideType = (
  tokens: ReadonlyArray<Token>,
  start: number,
  sites: ReadonlySet<number>
): boolean => {
  let at = start;
  while (at > 0) {
    if (OPEN.has(tokens[at - 1]?.text ?? "")) return false;
    at = groupStart(tokens, at - 1);
    const text = tokens[at]?.text ?? "";
    if (DECLARATIONS.has(text)) return false;
    if (text === ":" && !sites.has(at) && !isClosedType(tokens, at, start))
      return true;
  }
  return true;
};

const isPlainField = (tokens: ReadonlyArray<Token>, at: number): boolean =>
  tokens[at]?.kind === "word" &&
  (tokens[at + 1]?.text === ":" || tokens[at + 1]?.text === ":=");

const startsLine = (tokens: ReadonlyArray<Token>, start: number): boolean => {
  if (!isFirstOnLine(tokens, start)) return false;
  const { column = 0 } = tokens[start] ?? {};
  const lines = [start];
  const listed: Array<number> = [];
  let first = start;
  let at = start;
  while (at > 0 && !OPEN.has(tokens[at - 1]?.text ?? "")) {
    const next = at;
    at = stepBack(tokens, at);
    if (tokens[at]?.text === ",") listed.push(next);
    if (!isFirstOnLine(tokens, at)) continue;
    if (Str.includes(PLACEHOLDER)(tokens[at]?.text ?? "")) return false;
    const indent = tokens[at]?.column ?? 0;
    if (indent < column) break;
    if (indent !== column) continue;
    lines.push(at);
    first = at;
  }
  const lead = tokens[first - 1]?.text ?? "";
  const isPlain = (field: number): boolean => isPlainField(tokens, field);
  if (!Arr.every(listed, isPlain)) return false;
  return lead === "where" || lead === "with" || OPEN.has(lead)
    ? Arr.every(lines, isPlain)
    : BLOCK_LEADS.has(lead) || BRANCH_LEADS.has(lead);
};

const startsStatement = (
  tokens: ReadonlyArray<Token>,
  start: number,
  sites: ReadonlySet<number>
): boolean => {
  const before = tokens[start - 1]?.text ?? "";
  const isLed =
    before === "," ||
    OPEN.has(before) ||
    BLOCK_LEADS.has(before) ||
    BRANCH_LEADS.has(before);
  return (
    (isLed || startsLine(tokens, start)) && !isInsideType(tokens, start, sites)
  );
};

const isPlainTarget = (
  tokens: ReadonlyArray<Token>,
  at: number,
  sites: ReadonlySet<number>
): boolean => {
  const isName = (index: number): boolean => {
    const name = tokens[index];
    return (
      name?.kind === "word" &&
      !STATEMENTS.has(name.text) &&
      startsStatement(tokens, index, sites)
    );
  };
  if (isName(at - 1)) return true;
  let start = at;
  while (start > 0) {
    start = stepBack(tokens, start);
    const text = tokens[start]?.text ?? "";
    if (text === ":") return isName(start - 1);
    if (STATEMENTS.has(text) || TARGET_STOPS.has(text)) return false;
  }
  return false;
};

const hasSibling = (tokens: ReadonlyArray<Token>, at: number): boolean =>
  tokens[zoneEnd(tokens, at + 1, SIBLING_ENDS)]?.text === ",";

const mayBind = (text: string): boolean =>
  PROTECTED.has(lastName(text)) || Str.includes(PLACEHOLDER)(text);

const bindingSites = (tokens: ReadonlyArray<Token>): ReadonlySet<number> => {
  const sites = new Set<number>();
  const mark = (start: number, end: number): void => {
    for (let at = start; at < end; at += 1) sites.add(at);
  };
  for (const [at, { text }] of tokens.entries()) {
    const ends = BINDING_ENDS.get(text);
    if (ends !== undefined) mark(at + 1, zoneEnd(tokens, at + 1, ends));
    if (text === "in") mark(generatorStart(tokens, at), at);
    if (text === "|") mark(at + 1, patternEnd(tokens, at + 1));
    if (mayBind(text) && definesArguments(tokens, at + 1)) sites.add(at);
  }
  return sites;
};

const isRebound = (
  tokens: ReadonlyArray<Token>,
  at: number,
  sites: ReadonlySet<number>
): boolean => {
  const name = lastName(tokens[at]?.text ?? "");
  if (!PROTECTED.has(name) || tokens[at - 1]?.text === ".") return false;
  const abort = ABORTS.get(name);
  if (abort === undefined) return sites.has(at);
  if (matchesAt(tokens, at - 1, abort)) return false;
  const next = tokens[at + 1];
  return (
    sites.has(at) ||
    !(next?.kind === "string" || next?.text === "s!" || next?.text === "(")
  );
};

const failingBodyLength = (
  tokens: ReadonlyArray<Token>,
  start: number,
  binder: string
): number => {
  const head = tokens[start]?.text ?? "";
  const next = tokens[start + 1];
  if (head === "throw" && binder !== "_" && next?.text === binder) return 2;
  if (ABORTS.has(head) && next?.kind === "string") return 2;
  if (head !== "pure" && head !== "return") return 0;
  if (next?.text === "UStat.bad") return 2;
  return matchesAt(tokens, start + 1, [".", "bad"]) ? 3 : 0;
};

const endsHandler = (
  tokens: ReadonlyArray<Token>,
  bodyStart: number,
  bodyEnd: number
): boolean => {
  const body = tokens[bodyStart];
  const last = tokens[bodyEnd - 1];
  const next = tokens[bodyEnd];
  if (body === undefined || last === undefined) return false;
  if (next === undefined || CLOSE.has(next.text)) return true;
  return (
    next.kind === "word" &&
    next.text !== "matches" &&
    next.line > last.line &&
    next.column < body.column
  );
};

const isCatchClosed = (
  tokens: ReadonlyArray<Token>,
  at: number,
  tryAt: number,
  declaration: string
): boolean => {
  const binder = tokens[at + 1];
  if (binder?.kind !== "word" || tokens[at + 2]?.text !== "=>") return false;
  const body = at + 3;
  const failing = failingBodyLength(tokens, body, binder.text);
  if (failing > 0) return endsHandler(tokens, body, body + failing);
  const saved = tokens[tryAt - 3]?.text ?? "";
  return (
    declaration === STATE_SEARCH &&
    matchesAt(tokens, tryAt - 4, ["let", saved, "←", "saveState"]) &&
    tokens[body]?.text === `${saved}.restore` &&
    endsHandler(tokens, body, body + 1)
  );
};

const isRuntimeCatchClosed = (
  tokens: ReadonlyArray<Token>,
  at: number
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

const AUDITED: ReadonlySet<string> = new Set([
  "elab",
  "open",
  "instance",
  "attribute",
]);

const isAuditedForm = (tokens: ReadonlyArray<Token>, at: number): boolean =>
  Arr.some(AUDITED_FORMS, (form) => {
    const lead = form.indexOf(tokens[at]?.text ?? "");
    const end = tokens[at - lead + form.length]?.text ?? "";
    return lead >= 0 && matchesAt(tokens, at - lead, form) && end === "def";
  });

const checkMention = (
  tokens: ReadonlyArray<Token>,
  at: number,
  sites: ReadonlySet<number>
): string | undefined => {
  const token = tokens[at];
  if (token === undefined) return undefined;
  if (token.kind === "string")
    return CATCHING.test(token.literal)
      ? "exception handler inside a string"
      : undefined;
  if (token.text === "<|>")
    return isLookupFallback(tokens, at) ? undefined : "unaudited <|> fallback";
  if (UNSUPPORTED.has(token.text) || /[λΠΣ]/u.test(token.text))
    return `unsupported syntax ${token.text}`;
  if (token.text === "@" && tokens[at + 1]?.text === "[")
    return "unsupported attribute";
  if (Str.includes(PLACEHOLDER)(token.text) && sites.has(at))
    return "placeholder where a name is bound";
  if (token.kind !== "word") return undefined;
  if (AUDITED.has(token.text) && !isAuditedForm(tokens, at))
    return `unaudited ${token.text}`;
  const name = lastName(token.text);
  if (isRebound(tokens, at, sites)) return `${name} is redefined`;
  if (name === "tryCatchRuntimeEx")
    return isRuntimeCatchClosed(tokens, at)
      ? undefined
      : "tryCatchRuntimeEx handler does not fail closed";
  if (name === "toIO'")
    return isResultChecked(tokens, at)
      ? undefined
      : "toIO' result is not checked by an audited form";
  if (token.text !== "catch" && (CATCHING.test(name) || SWALLOWERS.has(name)))
    return `unaudited exception primitive ${name}`;
  return undefined;
};

const scanTokens = (
  tokens: ReadonlyArray<Token>,
  owner: string
): ReadonlyArray<Finding> => {
  const findings: Array<Finding> = [];
  const tries: Array<{ readonly at: number; readonly depth: number }> = [];
  const expected: Array<string> = [];
  const sites = bindingSites(tokens);
  const headers = headerEnds(tokens, () => true);
  const types = headerEnds(
    tokens,
    (text) => text === "structure" || text === "inductive"
  );
  let declaration = owner;
  const report = (at: number, reason: string): void => {
    findings.push({ line: tokens[at]?.line ?? 0, declaration, reason });
  };
  for (const [at, token] of tokens.entries()) {
    if (!nest(expected, token.text)) report(at, "mismatched delimiter");
    if (DECLARATIONS.has(token.text)) declaration = tokens[at + 1]?.text ?? "";
    if (token.text === "where" && !types.has(at))
      report(at, "unsupported where clause");
    if (token.text === "rec" && hasSibling(tokens, at))
      report(at, "unsupported recursive sibling");
    if (token.text === "|" && expected.at(-1) === "}")
      report(at, "unsupported field equation");
    if (
      token.text === ":=" &&
      !headers.has(at) &&
      !isPlainTarget(tokens, at, sites)
    )
      report(at, "unsupported header before :=");
    if (token.text === "try") tries.push({ at, depth: expected.length });
    if (token.text === "catch") {
      const opened = tries.pop();
      if (opened === undefined || opened.depth !== expected.length)
        report(at, "catch without a matching try");
      else if (!isCatchClosed(tokens, at, opened.at, declaration))
        report(at, "catch handler does not fail closed");
    }
    for (const hole of token.holes)
      findings.push(...scanTokens(hole, declaration));
    const reason = checkMention(tokens, at, sites);
    if (reason !== undefined) report(at, reason);
  }
  if (expected.length > 0) report(tokens.length - 1, "unclosed delimiter");
  for (const { at } of tries) report(at, "try without a catch");
  return findings;
};

export const scanLean = (
  source: string
): Result.Result<ReadonlyArray<Finding>, string> =>
  Result.map(lexLean(source), (tokens) => scanTokens(tokens, ""));
