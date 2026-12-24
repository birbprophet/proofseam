import * as Arr from "effect/Array";
import * as Str from "effect/String";

type Literal = string | number | boolean | null;
type Value =
  | { readonly kind: "one-of"; readonly values: ReadonlyArray<Literal> }
  | { readonly kind: "truthy" | "unknown" };

const MAX_DEPTH = 50;
const MAX_VALUES = 16;
const FALSY: ReadonlyArray<Literal> = [false, 0, "", null, Number.NaN];
const UNKNOWN: Value = { kind: "unknown" };
const BOOLEAN: Value = { kind: "one-of", values: [true, false] };
const literal = (value: Literal): Value => ({
  kind: "one-of",
  values: [value],
});
const holds = (value: Literal): boolean =>
  !Arr.some(FALSY, (falsy) => Object.is(falsy, value) || falsy === value);
const oneOf = (values: ReadonlyArray<Literal>): Value => {
  const kept = [
    ...new Map(
      Arr.map(values, (v) => [`${typeof v}:${String(v)}`, v] as const)
    ).values(),
  ];
  if (kept.length <= MAX_VALUES) return { kind: "one-of", values: kept };
  return Arr.every(kept, holds) ? { kind: "truthy" } : UNKNOWN;
};
const NUMBER =
  /^(?:0x[0-9a-fA-F]{1,7}|0o[0-7]{1,10}|[-+]?(?:\d+\.?\d*|\.\d+)(?:[eE][-+]?\d+)?)$/u;
const TOKEN =
  /\s*('(?:[^']|'')*'|&&|\|\||[!=<>]=|[!<>()[\],*]|[-+]?(?:\d|\.\d)[\w.]*(?:(?<=[eE])[-+]\d+)?|[A-Za-z_][\w-]*|\.)/uy;
const KEYWORDS = new Map<string, Literal>([
  ["true", true],
  ["false", false],
  ["null", null],
  ["NaN", Number.NaN],
  ["Infinity", Number.POSITIVE_INFINITY],
]);
const STATUS = new Set(["success", "failure", "cancelled"]);
const LEVELS: ReadonlyArray<ReadonlyArray<string>> = [
  ["||"],
  ["&&"],
  ["==", "!="],
  ["<", "<=", ">", ">="],
];

const truthOf = (value: Value): boolean | undefined => {
  if (value.kind !== "one-of")
    return value.kind === "truthy" ? true : undefined;
  if (Arr.every(value.values, holds)) return true;
  return Arr.some(value.values, holds) ? undefined : false;
};
const numberOf = (value: Literal): number => {
  if (typeof value !== "string") return Number(value);
  const text = Str.trim(value);
  return text === "" || NUMBER.test(text) || /^[-+]?Infinity$/u.test(text)
    ? Number(text)
    : Number.NaN;
};
const isPortable = (value: Literal): boolean =>
  typeof value !== "string" ||
  (/^[\0-\x7f]*$/u.test(value) &&
    (NUMBER.test(Str.trim(value)) || !/^\s*[-+]?0[xo]/iu.test(value)));
const relate = (
  operator: string,
  left: Literal,
  right: Literal
): ReadonlyArray<boolean> => {
  if (!isPortable(left) || !isPortable(right)) return [true, false];
  const texts = typeof left === "string" && typeof right === "string";
  const fold = (value: Literal): string | number =>
    texts ? Str.toUpperCase(String(value)) : numberOf(value);
  const [a, b] = [fold(left), fold(right)];
  if (operator === "==") return [a === b];
  if (operator === "!=") return [a !== b];
  if (operator === "<") return [a < b];
  if (operator === "<=") return [a <= b];
  return [operator === ">" ? a > b : a >= b];
};
const compare = (operator: string, left: Value, right: Value): Value => {
  if (left.kind !== "one-of" || right.kind !== "one-of") return BOOLEAN;
  return oneOf(
    Arr.flatMap(left.values, (a) =>
      Arr.flatMap(right.values, (b) => relate(operator, a, b))
    )
  );
};
const combine = (operator: string, left: Value, right: Value): Value => {
  if (operator !== "&&" && operator !== "||")
    return compare(operator, left, right);
  const stops = operator === "||";
  const first = truthOf(left);
  if (first !== undefined) return first === stops ? left : right;
  if (stops && left.kind !== "one-of")
    return truthOf(right) === true ? { kind: "truthy" } : UNKNOWN;
  const stopped =
    left.kind === "one-of"
      ? Arr.filter(left.values, (value) => holds(value) === stops)
      : FALSY;
  if (right.kind === "one-of") return oneOf([...stopped, ...right.values]);
  return stops && right.kind === "truthy" ? right : UNKNOWN;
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
        return truth === undefined ? BOOLEAN : literal(!truth);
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
      if (empty && STATUS.has(called)) value = BOOLEAN;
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

export const conditionRefused = (condition: string): boolean => {
  const text = Str.trim(condition);
  const inner = /^\$\{\{([\s\S]*)\}\}$/u.exec(text)?.[1] ?? text;
  if (Str.trim(inner) === "") return true;
  const tokens = tokensOf(inner);
  if (tokens === undefined) return false;
  const value = evaluate(tokens);
  if (value === "too-deep") return true;
  return value !== "invalid" && truthOf(value) === false;
};
