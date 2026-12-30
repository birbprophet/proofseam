import * as Arr from "effect/Array";
import * as Str from "effect/String";

export type ArithWidth = 2 | 4 | 8 | 64;
export type ArithOp = "add" | "sub" | "mul" | "div" | "shl" | "shr" | "mix";
export type ArithOverflowMode = "wrap" | "sat" | "chk" | "panic";

export type ArithOutcome =
  | { readonly kind: "val"; readonly value: bigint }
  | { readonly kind: "none" }
  | { readonly kind: "panic" };

export interface ArithCase {
  readonly op: ArithOp;
  readonly width: ArithWidth;
  readonly mode: ArithOverflowMode;
  readonly args: ReadonlyArray<bigint>;
}

export interface ArithParityDeclaration {
  readonly name: string;
  readonly width: ArithWidth;
  readonly op: ArithOp;
  readonly expectedMode: ArithOverflowMode;
  readonly minCases: number;
  readonly requiredLimits: ReadonlyArray<bigint>;
  readonly exhaustive?: boolean;
}

export interface ArithDivergence {
  readonly index: number;
  readonly args: ReadonlyArray<string>;
  readonly lean: string;
  readonly rust: string;
}

export type ArithParityVerdict =
  | {
      readonly status: "equivalent";
      readonly name: string;
      readonly expectedMode: ArithOverflowMode;
      readonly casesChecked: number;
      readonly limitsCovered: ReadonlyArray<string>;
    }
  | {
      readonly status: "diverged";
      readonly name: string;
      readonly expectedMode: ArithOverflowMode;
      readonly casesChecked: number;
      readonly divergenceCount: number;
      readonly smallestFailure: ArithDivergence;
    }
  | {
      readonly status: "refused";
      readonly name: string;
      readonly code:
        | "insufficient-cases"
        | "limits-not-reached"
        | "incomplete-exhaustive-coverage"
        | "invalid-declaration"
        | "malformed-output";
      readonly message: string;
    };

export const ARITH_OPS: ReadonlyArray<ArithOp> = [
  "add",
  "sub",
  "mul",
  "div",
  "shl",
  "shr",
  "mix",
];
export const ARITH_MODES: ReadonlyArray<ArithOverflowMode> = [
  "wrap",
  "sat",
  "chk",
  "panic",
];

const U64_MAX = (1n << 64n) - 1n;
const U64_SHIFT_CAP = 256n;
const DECIMAL_RE = /^(?:0|[1-9]\d*)$/u;

export const maxForArithWidth = (width: ArithWidth): bigint =>
  (1n << BigInt(width)) - 1n;

export const arityOfArithOp = (op: ArithOp): 2 | 3 => (op === "mix" ? 3 : 2);

export const u64RequiredLimits = (op: ArithOp): ReadonlyArray<bigint> => {
  const base: ReadonlyArray<bigint> = [
    0n,
    1n,
    2n,
    3n,
    (1n << 32n) - 1n,
    1n << 32n,
    (1n << 53n) - 1n,
    1n << 53n,
    (1n << 53n) + 1n,
    (1n << 63n) - 1n,
    1n << 63n,
    (1n << 63n) + 1n,
    U64_MAX - 1n,
    U64_MAX,
  ];
  if (op === "shl" || op === "shr")
    return Arr.dedupe([...base, 31n, 32n, 62n, 63n, 64n, 65n, 128n]);
  return base;
};

export const formatArithOutcome = (o: ArithOutcome): string => {
  if (o.kind === "none") return "none";
  if (o.kind === "panic") return "panic";
  return `val ${o.value.toString()}`;
};

export const parseArithOutcome = (line: string): ArithOutcome | undefined => {
  const trimmed = Str.trim(line);
  if (trimmed === "none") return { kind: "none" };
  if (trimmed === "panic") return { kind: "panic" };
  if (!Str.startsWith("val ")(trimmed)) return undefined;
  const raw = Str.slice(4)(trimmed);
  if (!DECIMAL_RE.test(raw)) return undefined;
  return { kind: "val", value: BigInt(raw) };
};

export const formatArithInputLine = (c: ArithCase): string =>
  `${c.mode} ${String(c.width)} ${c.op} ${Arr.join(
    Arr.map(c.args, (a) => a.toString()),
    " "
  )}`;

export const evalUnboundedLeanNat = (i: {
  readonly op: ArithOp;
  readonly args: ReadonlyArray<bigint>;
}): ArithOutcome | undefined => {
  const { op, args } = i;
  const [a = 0n, b = 0n, c = 0n] = args;
  if (a < 0n || b < 0n || c < 0n) return undefined;
  switch (op) {
    case "add":
      return { kind: "val", value: a + b };
    case "sub":
      return { kind: "val", value: a >= b ? a - b : 0n };
    case "mul":
      return { kind: "val", value: a * b };
    case "div":
      return { kind: "val", value: b === 0n ? 0n : a / b };
    case "shl":
      if (b > U64_SHIFT_CAP) return undefined;
      return { kind: "val", value: a << b };
    case "shr":
      return { kind: "val", value: a >> b };
    case "mix":
      return { kind: "val", value: (a + b) * c };
  }
};

export const evalBoundedArith = (i: {
  readonly mode: ArithOverflowMode;
  readonly width: ArithWidth;
  readonly op: ArithOp;
  readonly args: ReadonlyArray<bigint>;
}): ArithOutcome => {
  const { mode, width, op, args } = i;
  const w = BigInt(width);
  const max = maxForArithWidth(width);
  const mod = 1n << w;
  const [a = 0n, b = 0n, c = 0n] = args;
  const wrapVal = (v: bigint): ArithOutcome => ({
    kind: "val",
    value: ((v % mod) + mod) % mod,
  });
  const satVal = (v: bigint): ArithOutcome => {
    if (v < 0n) return { kind: "val", value: 0n };
    if (v > max) return { kind: "val", value: max };
    return { kind: "val", value: v };
  };
  const chkVal = (v: bigint): ArithOutcome =>
    v >= 0n && v <= max ? { kind: "val", value: v } : { kind: "none" };
  const panicVal = (v: bigint): ArithOutcome =>
    v >= 0n && v <= max ? { kind: "val", value: v } : { kind: "panic" };
  if (op === "div") {
    if (b === 0n) return mode === "chk" ? { kind: "none" } : { kind: "panic" };
    return { kind: "val", value: a / b };
  }
  if (op === "shl") {
    if (mode === "wrap") return wrapVal(a << (b % w));
    if (mode === "sat") {
      if (a === 0n) return { kind: "val", value: 0n };
      if (b >= w) return { kind: "val", value: max };
      return satVal(a << b);
    }
    if (b >= w) return mode === "chk" ? { kind: "none" } : { kind: "panic" };
    const shifted = (a << b) & max;
    return { kind: "val", value: shifted };
  }
  if (op === "shr") {
    if (mode === "wrap") return { kind: "val", value: a >> (b % w) };
    if (mode === "sat") return { kind: "val", value: b >= w ? 0n : a >> b };
    if (b >= w) return mode === "chk" ? { kind: "none" } : { kind: "panic" };
    return { kind: "val", value: a >> b };
  }
  if (op === "mix") {
    if (mode === "wrap") return wrapVal((a + b) * c);
    if (mode === "sat") {
      const sum = a + b > max ? max : a + b;
      return satVal(sum * c);
    }
    if (a + b > max)
      return mode === "chk" ? { kind: "none" } : { kind: "panic" };
    return mode === "chk" ? chkVal((a + b) * c) : panicVal((a + b) * c);
  }
  let exact = a * b;
  if (op === "add") exact = a + b;
  else if (op === "sub") exact = a - b;
  if (mode === "wrap") return wrapVal(exact);
  if (mode === "sat") return satVal(exact);
  return mode === "chk" ? chkVal(exact) : panicVal(exact);
};

export const buildSmallWidthExhaustiveCases = (i: {
  readonly width: 2 | 4;
  readonly op: ArithOp;
  readonly mode: ArithOverflowMode;
}): ReadonlyArray<ArithCase> => {
  const max = maxForArithWidth(i.width);
  const out: Array<ArithCase> = [];
  if (i.op === "mix") {
    const step = i.width === 2 ? 1n : 3n;
    const vals: Array<bigint> = [];
    for (let x = 0n; x <= max; x += step) vals.push(x);
    if (vals[vals.length - 1] !== max) vals.push(max);
    for (const a of vals)
      for (const b of vals)
        for (const c of vals)
          out.push({ op: i.op, width: i.width, mode: i.mode, args: [a, b, c] });
    return out;
  }
  for (let a = 0n; a <= max; a += 1n)
    for (let b = 0n; b <= max; b += 1n)
      out.push({ op: i.op, width: i.width, mode: i.mode, args: [a, b] });
  return out;
};

const xorshift64 = (x: bigint): bigint => {
  let s = x & U64_MAX;
  s ^= (s << 13n) & U64_MAX;
  s ^= s >> 7n;
  s ^= (s << 17n) & U64_MAX;
  return s & U64_MAX;
};

export const buildU64ArithCases = (i: {
  readonly op: ArithOp;
  readonly mode: ArithOverflowMode;
  readonly seed: bigint;
  readonly randomRuns?: number;
}): ReadonlyArray<ArithCase> => {
  const limits = u64RequiredLimits(i.op);
  const out: Array<ArithCase> = [];
  if (i.op === "mix") {
    const small: ReadonlyArray<bigint> = [0n, 1n, 2n, 1n << 53n, U64_MAX];
    for (const a of limits)
      out.push({ op: "mix", width: 64, mode: i.mode, args: [a, 1n, 2n] });
    for (const a of small)
      for (const b of small)
        for (const c of small)
          out.push({ op: "mix", width: 64, mode: i.mode, args: [a, b, c] });
  } else if (i.op === "shl" || i.op === "shr") {
    const shifts: ReadonlyArray<bigint> = [
      0n,
      1n,
      2n,
      3n,
      31n,
      32n,
      62n,
      63n,
      64n,
      65n,
      128n,
    ];
    for (const a of limits)
      for (const b of shifts)
        if (i.op === "shr" || b <= U64_SHIFT_CAP)
          out.push({ op: i.op, width: 64, mode: i.mode, args: [a, b] });
  } else {
    for (const a of limits)
      for (const b of limits)
        out.push({ op: i.op, width: 64, mode: i.mode, args: [a, b] });
  }
  const runs = i.randomRuns ?? 64;
  let state = i.seed === 0n ? 0x9e37_79b9_7f4a_7c15n : i.seed & U64_MAX;
  const next = () => {
    state = xorshift64(state);
    return state;
  };
  for (let k = 0; k < runs; k += 1) {
    const a = next();
    const bRaw = next();
    const b = i.op === "shl" ? bRaw % 129n : bRaw;
    if (i.op === "mix") {
      out.push({ op: "mix", width: 64, mode: i.mode, args: [a, b, next()] });
    } else {
      out.push({ op: i.op, width: 64, mode: i.mode, args: [a, b] });
    }
  }
  return out;
};

const compareBigintArgs = (
  left: ReadonlyArray<bigint>,
  right: ReadonlyArray<bigint>
): number => {
  const sum = (xs: ReadonlyArray<bigint>) =>
    Arr.reduce(xs, 0n, (acc, v) => acc + v);
  const [ls, rs] = [sum(left), sum(right)];
  if (ls !== rs) return ls < rs ? -1 : 1;
  const n = Math.min(left.length, right.length);
  for (let k = 0; k < n; k += 1) {
    const [a, b] = [left[k] ?? 0n, right[k] ?? 0n];
    if (a !== b) return a < b ? -1 : 1;
  }
  return left.length - right.length;
};

const outcomesEqual = (a: ArithOutcome, b: ArithOutcome): boolean => {
  if (a.kind !== b.kind) return false;
  return a.kind === "val" && b.kind === "val" ? a.value === b.value : true;
};

const leanArithExpr = (c: ArithCase): string => {
  const [a = 0n, b = 0n, d = 0n] = c.args;
  const w = `((2 ^ ${String(c.width)} - 1) : Nat)`;
  const mod = `(2 ^ ${String(c.width)} : Nat)`;
  const m = c.mode;
  const fmt = (e: string) => `s!"val {${e}}"`;
  if (c.op === "div") {
    const fb = m === "chk" ? '"none"' : '"panic"';
    return `if ${b.toString()} = 0 then ${fb} else ${fmt(`${a.toString()} / ${b.toString()}`)}`;
  }
  if (c.op === "shl") {
    if (m === "wrap")
      return fmt(
        `(${a.toString()} * 2 ^ (${b.toString()} % ${String(c.width)})) % ${mod}`
      );
    if (m === "sat")
      return `if ${a.toString()} = 0 then "val 0" else if ${b.toString()} ≥ ${String(c.width)} then s!"val {${w}}" else ${fmt(`min (${a.toString()} * 2 ^ ${b.toString()}) ${w}`)}`;
    const fb = m === "chk" ? '"none"' : '"panic"';
    return `if ${b.toString()} ≥ ${String(c.width)} then ${fb} else ${fmt(`(${a.toString()} * 2 ^ ${b.toString()}) % ${mod}`)}`;
  }
  if (c.op === "shr") {
    if (m === "wrap")
      return fmt(
        `${a.toString()} / 2 ^ (${b.toString()} % ${String(c.width)})`
      );
    if (m === "sat")
      return `if ${b.toString()} ≥ ${String(c.width)} then "val 0" else ${fmt(`${a.toString()} / 2 ^ ${b.toString()}`)}`;
    const fb = m === "chk" ? '"none"' : '"panic"';
    return `if ${b.toString()} ≥ ${String(c.width)} then ${fb} else ${fmt(`${a.toString()} / 2 ^ ${b.toString()}`)}`;
  }
  if (c.op === "mix") {
    const s = `(${a.toString()} + ${b.toString()})`;
    if (m === "wrap") return fmt(`(${s} * ${d.toString()}) % ${mod}`);
    if (m === "sat") return fmt(`min (min ${s} ${w} * ${d.toString()}) ${w}`);
    const fb = m === "chk" ? '"none"' : '"panic"';
    return `if ${s} ≤ ${w} ∧ ${s} * ${d.toString()} ≤ ${w} then ${fmt(`${s} * ${d.toString()}`)} else ${fb}`;
  }
  if (c.op === "sub") {
    if (m === "wrap")
      return fmt(`(${a.toString()} + ${mod} - ${b.toString()}) % ${mod}`);
    if (m === "sat") return fmt(`${a.toString()} - ${b.toString()}`);
    const fb = m === "chk" ? '"none"' : '"panic"';
    return `if ${b.toString()} ≤ ${a.toString()} then ${fmt(`${a.toString()} - ${b.toString()}`)} else ${fb}`;
  }
  const sym = c.op === "add" ? "+" : "*";
  const expr = `(${a.toString()} ${sym} ${b.toString()})`;
  if (m === "wrap") return fmt(`${expr} % ${mod}`);
  if (m === "sat") return fmt(`min ${expr} ${w}`);
  const fb = m === "chk" ? '"none"' : '"panic"';
  return `if ${expr} ≤ ${w} then ${fmt(expr)} else ${fb}`;
};

export const renderArithLeanScript = (i: {
  readonly cases: ReadonlyArray<ArithCase>;
  readonly unboundedNat?: boolean;
}): string => {
  const exprs = Arr.map(i.cases, (c) => {
    if (i.unboundedNat === true) {
      const [a = 0n, b = 0n, d = 0n] = c.args;
      switch (c.op) {
        case "add":
          return `s!"val {${a.toString()} + ${b.toString()}}"`;
        case "sub":
          return `s!"val {${a.toString()} - ${b.toString()}}"`;
        case "mul":
          return `s!"val {${a.toString()} * ${b.toString()}}"`;
        case "div":
          return `s!"val {${a.toString()} / ${b.toString()}}"`;
        case "shl":
          return `s!"val {${a.toString()} * 2 ^ ${b.toString()}}"`;
        case "shr":
          return `s!"val {${a.toString()} / 2 ^ ${b.toString()}}"`;
        case "mix":
          return `s!"val {(${a.toString()} + ${b.toString()}) * ${d.toString()}}"`;
      }
    }
    return leanArithExpr(c);
  });
  return `#eval (#[${Arr.join(exprs, ",\n")}] : Array String).forM IO.println\n`;
};

export const compareArithParity = (i: {
  readonly declaration: ArithParityDeclaration;
  readonly cases: ReadonlyArray<ArithCase>;
  readonly leanOutputs: ReadonlyArray<string>;
  readonly rustOutputs: ReadonlyArray<string>;
}): ArithParityVerdict => {
  const d = i.declaration;
  const refuse = (
    code: Extract<ArithParityVerdict, { readonly status: "refused" }>["code"],
    message: string
  ): ArithParityVerdict => ({ status: "refused", name: d.name, code, message });
  if (!Number.isSafeInteger(d.minCases) || d.minCases < 1)
    return refuse("invalid-declaration", "minCases must be a positive integer");
  if (i.cases.length < d.minCases)
    return refuse(
      "insufficient-cases",
      `Too few cases for ${d.name}: got ${String(i.cases.length)}, required ${String(d.minCases)}`
    );
  const max = maxForArithWidth(d.width);
  const arity = arityOfArithOp(d.op);
  const seen = new Set<string>();
  const pairs = new Set<string>();
  for (const c of i.cases) {
    if (c.op !== d.op || c.width !== d.width || c.mode !== d.expectedMode)
      return refuse(
        "invalid-declaration",
        `Case does not match declaration ${d.name} (${d.expectedMode} u${String(d.width)} ${d.op})`
      );
    if (c.args.length !== arity)
      return refuse(
        "invalid-declaration",
        `Case arity mismatch for ${d.op}: expected ${String(arity)}, got ${String(c.args.length)}`
      );
    for (const a of c.args) {
      if (a < 0n || a > max)
        return refuse(
          "invalid-declaration",
          `Operand ${a.toString()} out of range for u${String(d.width)}`
        );
      seen.add(a.toString());
    }
    if (arity === 2)
      pairs.add(
        `${(c.args[0] ?? 0n).toString()}:${(c.args[1] ?? 0n).toString()}`
      );
    else
      pairs.add(
        `${(c.args[0] ?? 0n).toString()}:${(c.args[1] ?? 0n).toString()}:${(c.args[2] ?? 0n).toString()}`
      );
  }
  const missingLimits: Array<string> = [];
  for (const lim of d.requiredLimits) {
    const key = lim.toString();
    if (!seen.has(key)) missingLimits.push(key);
  }
  if (missingLimits.length > 0)
    return refuse(
      "limits-not-reached",
      `Required limits not reached for ${d.name}: ${Arr.join(missingLimits, ", ")}`
    );
  if (d.exhaustive === true) {
    if (d.width > 4)
      return refuse(
        "invalid-declaration",
        `Exhaustive coverage is not supported for u${String(d.width)}`
      );
    if (arity === 2) {
      for (let a = 0n; a <= max; a += 1n)
        for (let b = 0n; b <= max; b += 1n)
          if (!pairs.has(`${a.toString()}:${b.toString()}`))
            return refuse(
              "incomplete-exhaustive-coverage",
              `Exhaustive coverage missing (${a.toString()}, ${b.toString()}) for u${String(d.width)} ${d.op}`
            );
    } else if (d.width === 2) {
      for (let a = 0n; a <= max; a += 1n)
        for (let b = 0n; b <= max; b += 1n)
          for (let c = 0n; c <= max; c += 1n)
            if (!pairs.has(`${a.toString()}:${b.toString()}:${c.toString()}`))
              return refuse(
                "incomplete-exhaustive-coverage",
                `Exhaustive coverage missing (${a.toString()}, ${b.toString()}, ${c.toString()}) for u${String(d.width)} ${d.op}`
              );
    } else
      return refuse(
        "invalid-declaration",
        `Exhaustive coverage is not supported for ${d.op} at u${String(d.width)}`
      );
  }
  if (
    i.leanOutputs.length !== i.cases.length ||
    i.rustOutputs.length !== i.cases.length
  )
    return refuse(
      "malformed-output",
      `Output length mismatch for ${d.name}: cases=${String(i.cases.length)} lean=${String(i.leanOutputs.length)} rust=${String(i.rustOutputs.length)}`
    );
  let smallest:
    | { readonly args: ReadonlyArray<bigint>; readonly div: ArithDivergence }
    | undefined;
  let divergenceCount = 0;
  for (let idx = 0; idx < i.cases.length; idx += 1) {
    const c = i.cases[idx];
    const lo = parseArithOutcome(i.leanOutputs[idx] ?? "");
    const ro = parseArithOutcome(i.rustOutputs[idx] ?? "");
    if (!c || lo === undefined || ro === undefined)
      return refuse(
        "malformed-output",
        `Unreadable output at case ${String(idx)} for ${d.name}`
      );
    if (!outcomesEqual(lo, ro)) {
      divergenceCount += 1;
      const div: ArithDivergence = {
        index: idx,
        args: Arr.map(c.args, (a) => a.toString()),
        lean: formatArithOutcome(lo),
        rust: formatArithOutcome(ro),
      };
      if (
        smallest === undefined ||
        compareBigintArgs(c.args, smallest.args) < 0
      )
        smallest = { args: c.args, div };
    }
  }
  if (smallest !== undefined)
    return {
      status: "diverged",
      name: d.name,
      expectedMode: d.expectedMode,
      casesChecked: i.cases.length,
      divergenceCount,
      smallestFailure: smallest.div,
    };
  return {
    status: "equivalent",
    name: d.name,
    expectedMode: d.expectedMode,
    casesChecked: i.cases.length,
    limitsCovered: Arr.map(d.requiredLimits, (l) => l.toString()),
  };
};
