import * as A from "effect/Array";
import { dual } from "effect/Function";
import * as Str from "effect/String";

const WS_Y = /[ \t\r\n]+/y;
const LINE_CMT_Y = /--[^\n]*/y;
const BLK_OPEN_Y = /\/-[-!]?/y;
const BLK_STEP_G = /\/-|-\//g;
const RAW_OPEN_Y = /r(#*)"/y;
const INTERP_OPEN_Y = /(?:[\p{L}_][\p{L}\p{N}_']*|«[^»\n]*»)!"/uy;
const INTERP_TXT_Y = /[^"\\{]+/y;
const STR_Y = /"((?:\\[\s\S]|[^"\\])*)"/y;
const CHAR_Y = /'(?:\\(?:x[\da-fA-F]{2}|u[\da-fA-F]{4}|.)|[^\\'\n])'/uy;
const NUM_Y =
  /(?:0[xX][\da-fA-F_]+|0[bB][01_]+|0[oO][0-7_]+|\d[\d_]*(?:\.\d[\d_]*)?(?:[eE][+-]?\d[\d_]*)?)/y;
const ID_Y =
  /(?:«[^»\n]*»|[\p{L}_][\p{L}\p{N}_']*)(?:\.(?!r#*")(?:«[^»\n]*»|[\p{L}_][\p{L}\p{N}_']*))*/uy;

export interface LeanToken {
  readonly text: string;
  readonly kind: "id" | "str" | "other";
  readonly lineStart: boolean;
  readonly depth: number;
  readonly line: number;
  readonly col: number;
  readonly offset: number;
}

export interface LeanScanResult {
  readonly tokens: ReadonlyArray<LeanToken>;
  readonly closed: boolean;
  readonly unclosedLine?: number | undefined;
}

interface LeanCursor {
  i: number;
  line: number;
  col: number;
  depth: number;
  lineStart: boolean;
  closed: boolean;
  unclosedLine: number | undefined;
  readonly tokens: Array<LeanToken>;
}

const at = (re: RegExp, src: string, i: number) => {
  re.lastIndex = i;
  return re.exec(src);
};

const scanBlockComment = (src: string, start: number, openLen: number) => {
  let depth = 1;
  let pos = start + openLen;
  while (depth > 0) {
    const m = at(BLK_STEP_G, src, pos);
    if (!m) return -1;
    depth += Str.startsWith("/-")(m[0]) ? 1 : -1;
    pos = BLK_STEP_G.lastIndex;
  }
  return pos;
};

const scanRawString = (src: string, start: number) => {
  const m = at(RAW_OPEN_Y, src, start);
  if (!m) return undefined;
  const close = `"${m[1] ?? ""}`;
  const bodyStart = RAW_OPEN_Y.lastIndex;
  const closeRe = new RegExp(close, "g");
  closeRe.lastIndex = bodyStart;
  const hit = closeRe.exec(src);
  if (!hit) return { end: -1, text: "" } as const;
  return {
    end: hit.index + close.length,
    text: Str.slice(bodyStart, hit.index)(src),
  } as const;
};

const scanInterpString = (src: string, start: number): number => {
  let j = start;
  let dep = 0;
  const n = src.length;
  while (j < n) {
    if (dep === 0) {
      if (at(INTERP_TXT_Y, src, j)) {
        j = INTERP_TXT_Y.lastIndex;
        continue;
      }
      const c = src[j] ?? "";
      if (c === "\\") {
        if (j + 1 >= n) return -1;
        j += 2;
      } else if (c === '"') return j + 1;
      else if (c === "{") {
        dep = 1;
        j += 1;
      } else j += 1;
      continue;
    }
    const c = src[j] ?? "";
    if (at(WS_Y, src, j)) j = WS_Y.lastIndex;
    else if (at(LINE_CMT_Y, src, j)) j = LINE_CMT_Y.lastIndex;
    else {
      const bm = at(BLK_OPEN_Y, src, j);
      if (bm) {
        const end = scanBlockComment(src, j, bm[0].length);
        if (end < 0) return -1;
        j = end;
        continue;
      }
      if (at(INTERP_OPEN_Y, src, j)) {
        const end = scanInterpString(src, INTERP_OPEN_Y.lastIndex);
        if (end < 0) return -1;
        j = end;
        continue;
      }
      const raw = c === "r" ? scanRawString(src, j) : undefined;
      if (raw) {
        if (raw.end < 0) return -1;
        j = raw.end;
        continue;
      }
      if (c === '"') {
        if (!at(STR_Y, src, j)) return -1;
        j = STR_Y.lastIndex;
        continue;
      }
      if (c === "'" && at(CHAR_Y, src, j)) {
        j = CHAR_Y.lastIndex;
        continue;
      }
      if (at(NUM_Y, src, j)) j = NUM_Y.lastIndex;
      else if (at(ID_Y, src, j)) j = ID_Y.lastIndex;
      else {
        if (c === "{") dep += 1;
        else if (c === "}") dep -= 1;
        j += 1;
      }
    }
  }
  return -1;
};

const makeCursor = (): LeanCursor => ({
  i: 0,
  line: 1,
  col: 0,
  depth: 0,
  lineStart: true,
  closed: true,
  unclosedLine: undefined,
  tokens: [],
});

const advanceCursor = (
  cur: LeanCursor,
  src: string,
  from: number,
  to: number
) => {
  let sawNl = false;
  for (let k = from; k < to; k += 1) {
    if (src[k] === "\n") {
      cur.line += 1;
      cur.col = 0;
      sawNl = true;
    } else cur.col += 1;
  }
  return sawNl;
};

const pushToken = (
  cur: LeanCursor,
  text: string,
  kind: LeanToken["kind"],
  startLine: number,
  startCol: number,
  startOffset: number
) => {
  cur.tokens.push({
    text,
    kind,
    lineStart: cur.lineStart,
    depth: cur.depth,
    line: startLine,
    col: startCol,
    offset: startOffset,
  });
  cur.lineStart = false;
  if (kind === "str") return;
  if (text === "(" || text === "[" || text === "{") cur.depth += 1;
  else if (text === ")" || text === "]" || text === "}")
    cur.depth = Math.max(0, cur.depth - 1);
};

const skipTrivia = (
  cur: LeanCursor,
  src: string
): "skip" | "break" | "none" => {
  if (at(WS_Y, src, cur.i)) {
    const next = WS_Y.lastIndex;
    if (advanceCursor(cur, src, cur.i, next)) cur.lineStart = true;
    cur.i = next;
    return "skip";
  }
  if (at(LINE_CMT_Y, src, cur.i)) {
    const next = LINE_CMT_Y.lastIndex;
    advanceCursor(cur, src, cur.i, next);
    cur.i = next;
    return "skip";
  }
  const bm = at(BLK_OPEN_Y, src, cur.i);
  if (bm) {
    const end = scanBlockComment(src, cur.i, bm[0].length);
    if (end < 0) {
      cur.closed = false;
      cur.unclosedLine = cur.line;
      return "break";
    }
    if (advanceCursor(cur, src, cur.i, end)) cur.lineStart = true;
    cur.i = end;
    return "skip";
  }
  return "none";
};

const scanCommonToken = (
  cur: LeanCursor,
  src: string,
  startLine: number,
  startCol: number
): boolean => {
  const c = src[cur.i] ?? "";
  const raw = c === "r" ? scanRawString(src, cur.i) : undefined;
  if (raw) {
    if (raw.end < 0) {
      cur.closed = false;
      cur.unclosedLine = startLine;
      return false;
    }
    pushToken(cur, raw.text, "str", startLine, startCol, cur.i);
    advanceCursor(cur, src, cur.i, raw.end);
    cur.i = raw.end;
    return true;
  }
  if (c === '"') {
    const sm = at(STR_Y, src, cur.i);
    if (!sm) {
      cur.closed = false;
      cur.unclosedLine = startLine;
      return false;
    }
    const end = STR_Y.lastIndex;
    pushToken(cur, sm[1] ?? "", "str", startLine, startCol, cur.i);
    advanceCursor(cur, src, cur.i, end);
    cur.i = end;
    return true;
  }
  if (c === "'" && at(CHAR_Y, src, cur.i)) {
    const end = CHAR_Y.lastIndex;
    pushToken(
      cur,
      Str.slice(cur.i, end)(src),
      "other",
      startLine,
      startCol,
      cur.i
    );
    advanceCursor(cur, src, cur.i, end);
    cur.i = end;
    return true;
  }
  const nm = at(NUM_Y, src, cur.i);
  if (nm) {
    const end = NUM_Y.lastIndex;
    pushToken(cur, nm[0], "other", startLine, startCol, cur.i);
    advanceCursor(cur, src, cur.i, end);
    cur.i = end;
    return true;
  }
  const idm = at(ID_Y, src, cur.i);
  if (idm) {
    const end = ID_Y.lastIndex;
    pushToken(cur, idm[0], "id", startLine, startCol, cur.i);
    advanceCursor(cur, src, cur.i, end);
    cur.i = end;
    return true;
  }
  pushToken(cur, c, "other", startLine, startCol, cur.i);
  advanceCursor(cur, src, cur.i, cur.i + 1);
  cur.i += 1;
  return true;
};

export const scanLeanTokens = (src: string): LeanScanResult => {
  const cur = makeCursor();
  const n = src.length;
  while (cur.i < n) {
    const trivia = skipTrivia(cur, src);
    if (trivia === "skip") continue;
    if (trivia === "break") break;
    const [startLine, startCol] = [cur.line, cur.col];
    const im = at(INTERP_OPEN_Y, src, cur.i);
    if (im) {
      const bodyStart = INTERP_OPEN_Y.lastIndex;
      const end = scanInterpString(src, bodyStart);
      if (end < 0) {
        cur.closed = false;
        cur.unclosedLine = startLine;
        break;
      }
      pushToken(
        cur,
        Str.slice(bodyStart, end - 1)(src),
        "str",
        startLine,
        startCol,
        cur.i
      );
      advanceCursor(cur, src, cur.i, end);
      cur.i = end;
      continue;
    }
    if (!scanCommonToken(cur, src, startLine, startCol)) break;
  }
  return {
    tokens: cur.tokens,
    closed: cur.closed,
    unclosedLine: cur.unclosedLine,
  };
};

type R = ReadonlyArray<string>;
const COMP_SFX = new Set(
  Str.split(" ")(
    "eq_def eq_unfold congr_simp splitter sizeOf_spec noConfusion noConfusionType recOn casesOn below brecOn binductionOn ctorIdx toCtorIdx ctorElim ctorElimType inj injEq _sizeOf_1 _sizeOf_inst _flat_ctor _sunfold _unsafe_rec _f _impl"
  )
);
const COMP_SEG =
  /^(?:_proof_[0-9_]+|_simp_[0-9_]+|match_\d+|_cstage\d+|_lambda_\d+|_closed_\d+|_boxed|_rarg)$/;
const COMP_EQ = /^(?:eq_\d+|congr_eq_\d+)$/;
const SPEC_RE = /^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$/;
const PRIV_RE = /^_private\.(.+)\.\d+\.(.+)$/;
const spPriv = (n: string) => {
  const m = PRIV_RE.exec(n);
  return m?.[1] && m[2]
    ? ([true, m[1], m[2]] as const)
    : ([false, "", n] as const);
};

export const isCompilerAuxName = (name: string): boolean => {
  const gs: ReadonlyArray<string> = Str.split(".")(spPriv(name)[2]);
  const [la, pv] = [gs[gs.length - 1] ?? "", gs[gs.length - 2] ?? ""];
  const sfx =
    COMP_SFX.has(la) ||
    COMP_EQ.test(la) ||
    ((la === "go" || la === "eq") && pv === "brecOn");
  return A.some(gs, (g) => COMP_SEG.test(g)) || (gs.length >= 2 && sfx);
};

export const invalidSpecRoot = (roots?: R) => {
  const bad = A.findFirst(roots ?? [], (r) => !SPEC_RE.test(r));
  return bad._tag === "Some" ? bad.value : undefined;
};

export const matchesSpecRoot = (i: { name: string; roots?: R | undefined }) => {
  if (!i.roots || i.roots.length === 0) return true;
  const hit = (x: string, r: string) => x === r || Str.startsWith(`${r}.`)(x);
  return A.some(i.roots, (r) => hit(i.name, r) || hit(spPriv(i.name)[2], r));
};

const CMD_RE =
  /^(?:(theorem|lemma|def|abbrev|axiom|opaque|structure|inductive|class|instance|constant)|import|namespace|section|end|example|private|protected|noncomputable|partial|unsafe|open|variable|universe|attribute|macro|syntax|elab|mutual|where|deriving|set_option|local|scoped)$/;
type Segs = ReadonlyArray<string>;
const segsEq = (a: Segs, b: Segs) =>
  a.length === b.length && A.every(a, (x, i) => x === b[i]);

const splitLeanSegs = (raw: string): readonly [boolean, Segs] => {
  const segs: Array<string> = [];
  let plain = true;
  for (const sm of Str.matchAll(raw, /«([^»]*)»|([^.«]+)/g)) {
    plain = plain && sm[1] === undefined;
    segs.push(sm[1] ?? sm[2] ?? "");
  }
  return [plain, segs] as const;
};

export const moduleDeclaresSpecRoot: {
  (roots: R): (src: string) => boolean;
  (src: string, roots: R): boolean;
} = dual(2, (src: string, roots: R): boolean => {
  if (roots.length === 0) return true;
  const scan = scanLeanTokens(src);
  if (!scan.closed) return true;
  const rs = A.map(roots, (r) => Str.split(".")(r));
  type Tok = readonly [string, boolean, Segs, number, number];
  const ts: Array<Tok> = A.map(scan.tokens, (t) => {
    if (t.kind !== "id") return [t.text, false, [], t.line, t.col] as const;
    const [plain, segs] = splitLeanSegs(t.text);
    return [t.text, plain, segs, t.line, t.col] as const;
  });
  const stack: Array<readonly ["n" | "s", Segs]> = [];
  const ns = (): Segs => A.flatMap(stack, (x) => (x[0] === "n" ? x[1] : []));
  const named = (t: Tok | undefined) =>
    t && t[2].length > 0 && !(t[1] && CMD_RE.test(t[0])) ? t : undefined;
  const hit = (name: Segs) =>
    A.some(
      rs,
      (r) => name.length >= r.length && A.every(r, (x, k) => name[k] === x)
    );
  for (let i = 0; i < ts.length; i += 1) {
    const t = ts[i];
    if (!t || t[2].length === 0 || !t[1]) continue;
    const [kw, q] = [t[0], ts[i + 1]];
    if (kw === "namespace" && q && q[2].length > 0) {
      stack.push(["n", q[2]]);
      if (hit(ns())) return true;
    } else if (kw === "section" || kw === "mutual") {
      const v =
        kw === "section" && q && (q[3] === t[3] || q[4] > t[4])
          ? named(q)
          : undefined;
      stack.push(["s", v ? v[2] : []]);
      if (v) i += 1;
    } else if (kw === "end") {
      const v = q && (q[3] === t[3] || q[4] > t[4]) ? named(q) : undefined;
      if (v) i += 1;
      if (!v) {
        stack.pop();
        continue;
      }
      let rem: Segs = v[2];
      let bad = false;
      const bak = stack.slice();
      while (rem.length > 0) {
        const cur = stack.at(-1);
        if (!cur || cur[1].length === 0) {
          bad = true;
          break;
        }
        const m = cur[1].length;
        const tail = rem.length >= m;
        const a = tail
          ? rem.slice(rem.length - m)
          : cur[1].slice(m - rem.length);
        const b = tail ? cur[1] : rem;
        if (!segsEq(a, b)) {
          bad = true;
          break;
        }
        if (tail) {
          stack.pop();
          rem = rem.slice(0, rem.length - m);
        } else {
          stack[stack.length - 1] = [cur[0], cur[1].slice(0, m - rem.length)];
          rem = [];
        }
      }
      if (bad) {
        stack.length = 0;
        stack.push(...bak);
      }
    } else if (CMD_RE.exec(kw)?.[1] && q && q[2].length > 0) {
      const nm = q[2];
      if (hit(nm[0] === "_root_" ? nm.slice(1) : [...ns(), ...nm])) return true;
    }
  }
  return false;
});

export const isImportOnlyLean = (raw: string): boolean => {
  if (Str.includes("\t")(raw)) return false;
  const reserved = new Set([
    "public",
    "meta",
    "module",
    "prelude",
    "all",
    "import",
  ]);
  const imp =
    /^ *import +([A-Za-z_][A-Za-z0-9_']*)(?:\.[A-Za-z_][A-Za-z0-9_']*)* *$/;
  let saw = false;
  for (const line of Str.split(/\r?\n/)(raw)) {
    if (/^ *$/.test(line) || /^ *--[^\r\n]*$/.test(line)) continue;
    const m = imp.exec(line);
    if (!m || reserved.has(m[1] ?? "")) return false;
    saw = true;
  }
  return saw;
};

export const isVisibilityMovePair = (i: { base: string; head: string }) => {
  if (i.base === i.head) return false;
  const [a, b] = [spPriv(i.base), spPriv(i.head)];
  if (!a[0]) return false;
  if (b[0]) return a[2] === b[2];
  return a[2] === b[2] || (a[1] !== "" && `${a[1]}.${a[2]}` === b[2]);
};

export interface LeanInterpFrame {
  readonly depth: number;
  readonly line: number;
  readonly col: number;
  readonly offset: number;
  readonly lineStart: boolean;
  readonly start: number;
  readonly index: number;
  readonly expand: boolean;
}

const makeInterpFrame = (
  cur: LeanCursor,
  bang: LeanToken | undefined,
  expand: boolean
): LeanInterpFrame => ({
  depth: cur.depth,
  line: bang ? bang.line : cur.line,
  col: bang ? bang.col : cur.col,
  offset: bang ? bang.offset : cur.i,
  lineStart: bang ? bang.lineStart : cur.lineStart,
  start: cur.i + 1,
  index: cur.tokens.length - (bang ? 2 : 0),
  expand,
});

const restoreInterpFrame = (
  cur: LeanCursor,
  src: string,
  frame: LeanInterpFrame,
  i: number
) => {
  cur.tokens.length = frame.index;
  cur.lineStart = frame.lineStart;
  pushToken(
    cur,
    Str.slice(frame.start, i)(src),
    "str",
    frame.line,
    frame.col,
    frame.offset
  );
};

export const dxLeanOps = {
  INTERP_TXT_Y,
  at,
  makeCursor,
  advanceCursor,
  pushToken,
  skipTrivia,
  scanCommonToken,
  splitLeanSegs,
  makeInterpFrame,
  restoreInterpFrame,
};
