import * as Arr from "effect/Array";
import * as S from "effect/Schema";

import type { Tape } from "../../tape-replay.fake.ts";

type Expr =
  | { readonly k: "var"; readonly n: number }
  | { readonly k: "num"; readonly n: number }
  | { readonly k: "call"; readonly n: number }
  | { readonly k: "field"; readonly o: number; readonly f: "p" | "q" }
  | { readonly k: "add"; readonly a: Expr; readonly b: Expr }
  | { readonly k: "mul"; readonly a: Expr; readonly b: Expr };
type Stmt =
  | { readonly k: "set"; readonly v: number; readonly e: Expr }
  | {
      readonly k: "put";
      readonly o: number;
      readonly f: "p" | "q";
      readonly e: Expr;
    }
  | { readonly k: "alias" | "leak" | "maybe"; readonly o: number }
  | {
      readonly k: "closure";
      readonly v: number;
      readonly f: "p" | "q" | null;
      readonly e: Expr;
      readonly direct: boolean;
    }
  | {
      readonly k: "if";
      readonly a: Expr;
      readonly b: Expr;
      readonly yes: ReadonlyArray<Stmt>;
      readonly no: ReadonlyArray<Stmt>;
    }
  | {
      readonly k: "loop" | "try" | "recurse" | "keys";
      readonly body: ReadonlyArray<Stmt>;
    }
  | {
      readonly k: "finally";
      readonly body: ReadonlyArray<Stmt>;
      readonly after: ReadonlyArray<Stmt>;
    }
  | {
      readonly k:
        | "swap"
        | "method"
        | "getter"
        | "rest"
        | "optional"
        | "coerce"
        | "tagged"
        | "reshape"
        | "install";
      readonly o: number;
      readonly f: "p" | "q";
      readonly e: Expr;
    };

const genExpr = (t: Tape, depth: number): Expr => {
  const k = t.int(0, depth > 0 ? 6 : 3);
  if (k <= 1) return { k: "var", n: t.int(0, 3) };
  if (k === 2)
    return { k: "field", o: t.int(0, 1), f: t.int(0, 1) === 0 ? "p" : "q" };
  if (k === 3) return { k: "num", n: t.int(0, 2) };
  if (k === 4) return { k: "call", n: t.int(0, 2) };
  return {
    k: k === 5 ? "add" : "mul",
    a: genExpr(t, depth - 1),
    b: genExpr(t, depth - 1),
  };
};
const genBody = (t: Tape, depth: number): ReadonlyArray<Stmt> =>
  Arr.makeBy(t.int(1, 4), (): Stmt => {
    const k = t.int(0, depth > 0 ? 10 : 7);
    const e = genExpr(t, 1);
    const o = t.int(0, 1);
    if (k <= 2) return { k: "set", v: t.int(0, 3), e };
    if (k === 3) return { k: "put", o, f: t.int(0, 1) === 0 ? "p" : "q", e };
    if (k === 4) return { k: "alias", o };
    if (k === 5) return { k: t.int(0, 1) === 0 ? "leak" : "maybe", o };
    if (k === 6)
      return {
        k: "closure",
        v: t.int(0, 3),
        f: t.pick(["p", "q", null]) ?? null,
        e,
        direct: t.int(0, 1) === 0,
      };
    if (k === 7)
      return {
        k:
          t.pick([
            "swap",
            "method",
            "getter",
            "rest",
            "optional",
            "coerce",
            "tagged",
            "reshape",
            "install",
          ] as const) ?? "method",
        o,
        f: t.int(0, 1) === 0 ? "p" : "q",
        e,
      };
    if (k === 8)
      return {
        k: "if",
        a: e,
        b: genExpr(t, 0),
        yes: genBody(t, depth - 1),
        no: genBody(t, depth - 1),
      };
    const body = genBody(t, depth - 1);
    if (t.int(0, 4) === 0) return { k: "finally", body, after: genBody(t, 0) };
    return {
      k: t.pick(["loop", "try", "recurse", "keys"] as const) ?? "loop",
      body,
    };
  });
export const showExpr = (e: Expr): string => {
  if (e.k === "var") return `v${e.n}`;
  if (e.k === "num") return `${e.n}n`;
  if (e.k === "call") return `ext(v${e.n})`;
  if (e.k === "field") return `m${e.o}.${e.f}`;
  return `(${showExpr(e.a)} ${e.k === "add" ? "+" : "*"} ${showExpr(e.b)})`;
};
export const showBody = (body: ReadonlyArray<Stmt>): string =>
  Arr.join(Arr.map(body, showStmt), "\n");
const showStmt = (s: Stmt): string => {
  switch (s.k) {
    case "set":
      return `v${s.v} = ${showExpr(s.e)};`;
    case "put":
      return `m${s.o}.${s.f} = ${showExpr(s.e)};`;
    case "alias":
      return `m${1 - s.o} = m${s.o};`;
    case "maybe":
      return `m${1 - s.o} = flip() ? m${s.o} : m${1 - s.o};`;
    case "leak":
      return `mutate(m${s.o});`;
    case "closure": {
      const into = s.f === null ? `v${s.v}` : `m${s.v % 2}.${s.f}`;
      const g = `() => { ${into} = ${showExpr(s.e)}; }`;
      return s.direct ? `{ const g = ${g}; g(); }` : `run(${g});`;
    }
    case "if":
      return `if (${showExpr(s.a)} < ${showExpr(s.b)}) {\n${showBody(s.yes)}\n} else {\n${showBody(s.no)}\n}`;
    case "loop":
      return `for (const item of items) {\n${showBody(s.body)}\n}`;
    case "try":
      return `try {\n${showBody(s.body)}\n} catch {}`;
    case "recurse":
      return `{ const h = (n) => { if (n > 0) {\n${showBody(s.body)}\nh(n - 1);\n} }; h(2); }`;
    case "keys":
      return `{ const ks = []; ks.flag = 1; for (const k in ks) {\n${showBody(s.body)}\n} }`;
    case "finally":
      return `{ const h = () => { try {\n${showBody(s.body)}\nreturn 1;\n} finally {\n${showBody(s.after)}\n} }; h(); }`;
    case "swap":
      return `m${s.o}.${s.f} = (m${s.o} = m${1 - s.o}, ${showExpr(s.e)});`;
    case "method":
      return `{ const h = { o: m${s.o}, go() { this.o.${s.f} = ${showExpr(s.e)}; } }; h.go(); }`;
    case "getter":
      return `{ const h = { get g() { m${s.o}.${s.f} = ${showExpr(s.e)}; return 0n; } }; const u = h.g; }`;
    case "rest":
      return `{ const h = (...r) => { r[0].${s.f} = ${showExpr(s.e)}; }; h(m${s.o}); }`;
    case "coerce":
      return `{ let c = { valueOf() { m${s.o}.${s.f} = ${showExpr(s.e)}; return 0; } }; c++; }`;
    case "tagged":
      return `{ const h = { o: m${s.o}, t(x, y) { this.o.${s.f} = y; } }; h.t\`a\${${showExpr(s.e)}}\`; }`;
    case "reshape":
      return `Object.defineProperty(m${s.o}, "extra", { value: ${showExpr(s.e)}, configurable: true });`;
    case "install":
      return `Object.defineProperty(m${s.o}, "${s.f}", { get: () => ext(v0), set() {}, configurable: true });`;
    case "optional":
      return `hook?.(m${s.o}.${s.f} = ${showExpr(s.e)});`;
  }
};
export const PRELUDE =
  "let v0 = target; let v1 = other; let v2 = 0n; let v3 = v0; let m0 = { p: v0, q: v1 }; let m1 = { p: v2, q: v0 };";

class Interrupted extends S.TaggedError<
  Interrupted,
  { readonly brand: unique symbol }
>()("Interrupted", {}) {}
interface Box {
  p: bigint;
  q: bigint;
}
const interpret = (
  body: ReadonlyArray<Stmt>,
  finals: readonly [Expr, Expr],
  seed: number
): readonly [bigint, bigint] => {
  let word = seed;
  const draw = (n: number) => {
    word = (Math.imul(word ^ (word >>> 15), 0x2c1b_3c6d) + 0x6d2b_79f5) >>> 0;
    return word % n;
  };
  const wide = () => BigInt(draw(1_000_003));
  const vars = [wide(), wide(), 0n, 0n];
  vars[3] = vars[0] ?? 0n;
  const boxes: Array<Box> = [
    { p: vars[0] ?? 0n, q: vars[1] ?? 0n },
    { p: 0n, q: vars[0] ?? 0n },
  ];
  const leaked = new Set<Box>();
  const closures: Array<() => void> = [];
  let guarded = 0;
  let nesting = 0;
  const box = (o: number): Box => boxes[o] ?? { p: 0n, q: 0n };
  const outside = () => {
    for (const b of leaked) if (draw(2) === 0) b.p = wide();
    for (const b of leaked) if (draw(2) === 0) b.q = wide();
    nesting += 1;
    try {
      if (nesting < 4) for (const g of closures) if (draw(3) === 0) g();
    } finally {
      nesting -= 1;
    }
    if (guarded > 0 && draw(3) === 0) throw Interrupted.make({});
  };
  const value = (e: Expr): bigint => {
    if (e.k === "var") return vars[e.n] ?? 0n;
    if (e.k === "num") return BigInt(e.n);
    if (e.k === "field") return box(e.o)[e.f];
    if (e.k === "call") {
      outside();
      return wide();
    }
    const [a, b] = [value(e.a), value(e.b)];
    return (e.k === "add" ? a + b : a * b) % (1n << 512n);
  };
  const run = (stmts: ReadonlyArray<Stmt>): void => {
    for (const s of stmts) step(s);
  };
  const assign = (into: Box, f: "p" | "q", e: Expr) => {
    into[f] = value(e);
  };
  const step = (s: Stmt): void => {
    switch (s.k) {
      case "recurse":
        run(s.body);
        run(s.body);
        return;
      case "keys":
        run(s.body);
        return;
      case "finally":
        try {
          run(s.body);
        } finally {
          run(s.after);
        }
        return;
      case "swap": {
        const into = box(s.o);
        boxes[s.o] = box(1 - s.o);
        assign(into, s.f, s.e);
        return;
      }
      case "method":
      case "getter":
      case "rest":
      case "coerce":
        assign(box(s.o), s.f, s.e);
        return;
      case "tagged": {
        const into = box(s.o);
        assign(into, s.f, s.e);
        return;
      }
      case "reshape":
        value(s.e);
        return;
      case "install":
        Object.defineProperty(box(s.o), s.f, {
          get: () => {
            outside();
            return wide();
          },
          set: () => {},
          configurable: true,
        });
        return;
      case "optional":
        if (draw(2) === 0) return;
        assign(box(s.o), s.f, s.e);
        outside();
        return;
      case "set":
        vars[s.v] = value(s.e);
        return;
      case "put": {
        const into = box(s.o);
        into[s.f] = value(s.e);
        return;
      }
      case "alias":
        boxes[1 - s.o] = box(s.o);
        return;
      case "maybe":
        outside();
        if (draw(2) === 0) boxes[1 - s.o] = box(s.o);
        return;
      case "leak":
        leaked.add(box(s.o));
        outside();
        return;
      case "closure": {
        const g = () => {
          const into = box(s.v % 2);
          const next = value(s.e);
          if (s.f === null) vars[s.v] = next;
          else into[s.f] = next;
        };
        if (s.direct) g();
        else {
          closures.push(g);
          for (let i = draw(3); i > 0; i -= 1) g();
          outside();
        }
        return;
      }
      case "if":
        run(value(s.a) < value(s.b) ? s.yes : s.no);
        return;
      case "loop":
        for (let i = draw(3); i > 0; i -= 1) run(s.body);
        return;
      case "try":
        guarded += 1;
        try {
          run(s.body);
        } catch (error) {
          if (!S.is(Interrupted)(error)) throw error;
        }
        guarded -= 1;
    }
  };
  run(body);
  return [value(finals[0]), value(finals[1])];
};

export const FIELDS = ["x", "y", "z"] as const;
export type Field = (typeof FIELDS)[number];
export type World = Record<Field, number>;
export interface Move {
  readonly to: Field;
  readonly from:
    | { readonly k: "state" | "out"; readonly f: Field }
    | { readonly k: "num"; readonly n: number }
    | { readonly k: "action" | "opaque" };
  readonly when: number | null;
}
export const showMove = (m: Move): string => {
  const { from } = m;
  let rhs = "action";
  if (from.k === "state" || from.k === "out") rhs = `${from.k}.${from.f}`;
  else if (from.k === "num") rhs = String(from.n);
  else if (from.k === "opaque") rhs = "ext(action)";
  const put = `out.${m.to} = ${rhs};`;
  return m.when === null ? put : `if (action === ${m.when}) { ${put} }`;
};
const applyMove = (
  m: Move,
  state: World,
  action: number,
  out: World
) => {
  if (m.when !== null && m.when !== action) return;
  const { from } = m;
  if (from.k === "state") out[m.to] = state[from.f];
  else if (from.k === "out") out[m.to] = out[from.f];
  else if (from.k === "num") out[m.to] = from.n;
  else out[m.to] = from.k === "action" ? action : 3 - action;
};

export const interpreterOps = { applyMove, genBody, genExpr, interpret };
