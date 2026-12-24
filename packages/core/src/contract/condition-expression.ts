import * as Arr from "effect/Array";
import * as Str from "effect/String";

type Literal = string | number | boolean | null;
type Value =
  | { readonly kind: "literal"; readonly value: Literal }
  | { readonly kind: "truthy" | "falsy" | "unknown" };

const MAX_DEPTH = 50;
const UNKNOWN: Value = { kind: "unknown" };
const literal = (value: Literal): Value => ({ kind: "literal", value });
const NUMBER =
  /^(?:0x[0-9a-fA-F]+|0o[0-7]+|[-+]?(?:\d+\.?\d*|\.\d+)(?:[eE][-+]?\d+)?)$/u;
const TOKEN =
  /\s*('(?:[^']|'')*'|&&|\|\||[!=<>]=|[!<>()[\],*]|[-+]?(?:\d|\.\d)[\w.]*(?:(?<=[eE])[-+]\d+)?|[A-Za-z_][\w-]*|\.)/uy;
const KEYWORDS = new Map<string, Literal>([
  ["true", true],
  ["false", false],
  ["null", null],
  ["NaN", Number.NaN],
  ["Infinity", Number.POSITIVE_INFINITY],
]);
const LEVELS: ReadonlyArray<ReadonlyArray<string>> = [
  ["||"],
  ["&&"],
  ["==", "!="],
  ["<", "<=", ">", ">="],
];

const truthOf = (value: Value): boolean | undefined => {
  if (value.kind === "literal")
    return !(
      value.value === false ||
      value.value === 0 ||
      Number.isNaN(value.value) ||
      value.value === "" ||
      value.value === null
    );
  return value.kind === "unknown" ? undefined : value.kind === "truthy";
};
const numberOf = (value: Literal): number => {
  if (typeof value !== "string") return Number(value);
  const text = Str.trim(value);
  return text === "" || NUMBER.test(text) || /^[-+]?Infinity$/u.test(text)
    ? Number(text)
    : Number.NaN;
};
const compare = (operator: string, left: Value, right: Value): Value => {
  if (left.kind !== "literal" || right.kind !== "literal") return UNKNOWN;
  const texts =
    typeof left.value === "string" && typeof right.value === "string";
  const fold = (value: Literal): string | number =>
    texts ? Str.toUpperCase(String(value)) : numberOf(value);
  const [a, b] = [fold(left.value), fold(right.value)];
  if (operator === "==") return literal(a === b);
  if (operator === "!=") return literal(a !== b);
  if (operator === "<") return literal(a < b);
  if (operator === "<=") return literal(a <= b);
  return literal(operator === ">" ? a > b : a >= b);
};
const combine = (operator: string, left: Value, right: Value): Value => {
  if (operator !== "&&" && operator !== "||")
    return compare(operator, left, right);
  const stops = operator === "||";
  const first = truthOf(left);
  if (first !== undefined) return first === stops ? left : right;
  return truthOf(right) === stops
    ? { kind: stops ? "truthy" : "falsy" }
    : UNKNOWN;
};

const tokensOf = (text: string): ReadonlyArray<string> | undefined => {
  const tokens: Array<string> = [];
  const pattern = new RegExp(TOKEN.source, TOKEN.flags);
  const source = Str.trimEnd(text);
  while (pattern.lastIndex < source.length) {
    const [, token] = pattern.exec(source) ?? [];
    if (token === undefined) return undefined;
    tokens.push(token);
  }
  return tokens;
};

const evaluate = (
  tokens: ReadonlyArray<string>
): Value | "invalid" | "too-deep" => {
  let at = 0;
  let depth = 0;
  let fault: "invalid" | "too-deep" | undefined;
  const fail = (reason: "invalid" | "too-deep"): Value => {
    fault ??= reason;
    at = tokens.length;
    return UNKNOWN;
  };
  const expect = (token: string) => {
    if (tokens[at] === token) at += 1;
    else fail("invalid");
  };
  const nested = (parse: () => Value): Value => {
    if (depth >= MAX_DEPTH) return fail("too-deep");
    depth += 1;
    const value = parse();
    depth -= 1;
    return value;
  };
  const operand = (): Value => {
    const token = tokens[at];
    if (token === undefined) return fail("invalid");
    at += 1;
    if (token === "!")
      return nested(() => {
        const truth = truthOf(operand());
        return truth === undefined ? UNKNOWN : literal(!truth);
      });
    if (token === "(") {
      const value = nested(() => binary(0));
      expect(")");
      return value;
    }
    if (Str.startsWith("'")(token))
      return literal(Str.replaceAll("''", "'")(Str.slice(1, -1)(token)));
    if (NUMBER.test(token)) return literal(Number(token));
    if (!/^[A-Za-z_]/u.test(token)) return fail("invalid");
    const keyword = KEYWORDS.get(token);
    if (keyword !== undefined) return literal(keyword);
    return reference(token);
  };
  const reference = (name: string): Value => {
    let value: Value = UNKNOWN;
    if (tokens[at] === "(") {
      at += 1;
      const empty = tokens[at] === ")";
      while (!empty && fault === undefined) {
        nested(() => binary(0));
        if (tokens[at] !== ",") break;
        at += 1;
      }
      expect(")");
      const called = Str.toLowerCase(name);
      if (empty && called === "always") value = literal(true);
      if (empty && called === "never") value = literal(false);
    }
    while (tokens[at] === "." || tokens[at] === "[") {
      value = UNKNOWN;
      at += 1;
      if (tokens[at - 1] === "[") {
        if (tokens[at] === "*") at += 1;
        else nested(() => binary(0));
        expect("]");
      } else if (/^(?:\*|[A-Za-z_])/u.test(tokens[at] ?? "")) at += 1;
      else fail("invalid");
    }
    return value;
  };
  const binary = (level: number): Value => {
    const operators = LEVELS[level];
    if (operators === undefined) return operand();
    let value = binary(level + 1);
    for (
      let operator = tokens[at];
      operator !== undefined && Arr.contains(operators, operator);
      operator = tokens[at]
    ) {
      at += 1;
      value = combine(operator, value, binary(level + 1));
    }
    return value;
  };
  const value = binary(0);
  if (at < tokens.length) fail("invalid");
  return fault ?? value;
};

export const conditionNeverHolds = (condition: string): boolean => {
  const text = Str.trim(condition);
  const inner = /^\$\{\{([\s\S]*)\}\}$/u.exec(text)?.[1] ?? text;
  if (Str.trim(inner) === "") return true;
  const tokens = tokensOf(inner);
  if (tokens === undefined) return false;
  const value = evaluate(tokens);
  if (value === "too-deep") return true;
  return value !== "invalid" && truthOf(value) === false;
};
