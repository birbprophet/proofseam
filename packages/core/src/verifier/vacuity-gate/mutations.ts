import * as Arr from "effect/Array";
import * as Num from "effect/Number";
import * as Option from "effect/Option";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import * as C from "../../contract/index.ts";
import type { VacuityVerdict } from "../assay-gate.ts";

export const MutationOutcome = S.Literals([
  "killed",
  "survived",
  "timeout",
  "error",
]);
export type MutationOutcome = typeof MutationOutcome.Type;
export const MutationClass = S.Literals([
  "negateConclusion",
  "dropHypothesis",
  "flipComparison",
  "swapConstant",
]);
export type MutationClass = typeof MutationClass.Type;
export const MutationSpec = S.Struct({
  target: C.WellFormedString,
  kind: MutationClass,
  sourceHash: C.Sha256Digest,
  mutantHash: C.Sha256Digest,
});
export type MutationSpec = typeof MutationSpec.Type;
export const MutationResult = S.Struct({
  spec: MutationSpec,
  outcome: MutationOutcome,
});
export type MutationResult = typeof MutationResult.Type;
export const MutationLedger = S.Struct({
  required: S.Array(MutationSpec),
  results: S.Array(MutationResult),
});
export type MutationLedger = typeof MutationLedger.Type;

const key = S.encodeSync(S.fromJsonString(MutationSpec));
export const computeMutationLedgerDigest = ({
  required,
  results,
}: MutationLedger) =>
  C.sha256Digest(
    C.canonicalJson([
      "vacuity-gate/1",
      Arr.sort(
        Arr.map(required, (m) => key(m)),
        Str.Order
      ),
      Arr.sort(
        Arr.map(results, ({ spec, outcome }) => key(spec) + outcome),
        Str.Order
      ),
    ])
  );

export const certifyMutationOutcome = ({
  claims,
  name,
  verdict,
}: {
  readonly claims: ReadonlyArray<C.SurfaceClaim>;
  readonly name: string;
  readonly verdict: MutationOutcome;
}): MutationOutcome => {
  if (verdict !== "killed" && verdict !== "survived") return "error";
  const claim = Arr.findFirst(claims, (c) => c.name === name);
  if (claim._tag === "None") return "error";
  const status = claim.value.status;
  return status === "proven" || status === "inconclusive" ? verdict : "error";
};

export const evaluateVacuityGate = (
  ledger: MutationLedger & {
    readonly digest: C.Sha256Digest | undefined;
    readonly expectedDigest?: C.Sha256Digest;
  }
): VacuityVerdict => {
  if (!S.is(MutationLedger)(ledger)) return "inconclusive";
  const digest = computeMutationLedgerDigest(ledger);
  if (ledger.digest !== digest || (ledger.expectedDigest ?? digest) !== digest)
    return "inconclusive";
  const { required, results } = ledger;
  if (Arr.some(results, (r) => r.outcome === "survived")) return "vacuous";
  if (
    !Arr.some(required, (m) => m.kind !== "negateConclusion") ||
    Arr.some(results, (r) => r.outcome !== "killed")
  )
    return "inconclusive";
  const killed = new Set(Arr.map(results, (r) => key(r.spec)));
  return Arr.every(required, (m) => killed.has(key(m)))
    ? "sound"
    : "inconclusive";
};

interface Token {
  text: string;
  start: number;
  end: number;
  depth: number;
}

const tokenize = (source: string) => {
  const tokens: Token[] = [];
  const lex =
    /\s+|--[^\n]*|\/-|r(#*)"|"(?:\\[\s\S]|[^"\\])*"|'(?:\\.|[^'\\])'|[\p{L}_][\p{L}\p{N}_'!?.]*|[0-9][\w.]*|:=|->|=>|<=|>=|!=|==|↔|./gu;
  let depth = 0;
  for (let m = lex.exec(source); m; m = lex.exec(source)) {
    let text = m[0];
    if (/^(?:\s|--)/u.test(text)) continue;
    if (text === "/-") {
      const comment = /\/-|-\//g;
      comment.lastIndex = lex.lastIndex;
      let level = 1;
      while (level > 0) {
        const marker = comment.exec(source);
        if (!marker) return [];
        level += marker[0] === "/-" ? 1 : -1;
      }
      lex.lastIndex = comment.lastIndex;
      continue;
    }
    if (m[1] !== undefined) {
      const closer = '"' + m[1];
      const stop = Option.getOrElse(
        Str.indexOf(closer)(Str.slice(lex.lastIndex)(source)),
        () => -1
      );
      if (stop < 0) return [];
      lex.lastIndex += stop + closer.length;
      text = '""';
    }
    if (/^[)\]}]$/.test(text)) depth--;
    tokens.push({ text, start: m.index, end: lex.lastIndex, depth });
    if (/^[([{]$/.test(text)) depth++;
  }
  return tokens;
};

const flips = new Map([
  ["<", "≥"],
  ["≤", ">"],
  ["<=", ">"],
  [">", "≤"],
  ["≥", "<"],
  [">=", "<"],
  ["=", "≠"],
  ["≠", "="],
]);

const index = (tokens: Token[], predicate: (t: Token, i: number) => boolean) =>
  Option.getOrElse(Arr.findFirstIndex(tokens, predicate), () => -1);
const find = (tokens: Token[], predicate: (t: Token) => boolean) =>
  Option.getOrUndefined(Arr.findFirst(tokens, predicate));

const locate = (source: string, target: string) => {
  const tokens = tokenize(source);
  const scopes: string[] = [];
  const hits: number[] = [];
  for (const [i, t] of tokens.entries()) {
    if (t.depth !== 0) continue;
    const name = tokens[i + 1]?.text ?? "";
    if (t.text === "namespace") scopes.push(name);
    if (t.text === "section") scopes.push("");
    if (t.text === "end") scopes.pop();
    if (
      (t.text === "theorem" || t.text === "lemma") &&
      Arr.join(Arr.filter([...scopes, name], Boolean), ".") === target
    )
      hits.push(i + 2);
  }
  const [start] = hits;
  if (start === undefined || hits.length !== 1) return;
  const header: Token[] = [];
  for (const token of tokens.slice(start)) {
    if (token.depth === 0 && token.text === ":=") {
      const proof = tokens[start + header.length + 1];
      if (!proof) return;
      const end = find(
        tokens.slice(start + header.length + 2),
        (t) =>
          t.depth === 0 &&
          /^(theorem|lemma|def|example|end|namespace|section|abbrev|instance|variable|structure|inductive)$/.test(
            t.text
          )
      );
      return { header, proof: proof.start, end: end?.start ?? source.length };
    }
    if (
      token.depth === 0 &&
      /^(let|where|theorem|lemma|def|example|end|match|by)$/.test(token.text)
    )
      return;
    header.push(token);
  }
  return;
};

interface Edit {
  readonly start: number;
  readonly end: number;
  readonly text: string;
}
export interface Mutant {
  readonly spec: MutationSpec;
  readonly statement: string;
  readonly replay: string;
}

const binders = (
  region: Token[],
  later: Token[],
  hyps: Edit[],
  anon: Edit[]
) => {
  const base = region[0]?.depth ?? 0;
  for (let i = 0; i < region.length; i++) {
    const open = region[i];
    if (!open || open.text === ":") return;
    if (flips.has(open.text)) {
      const end = region.at(-1)?.end ?? open.end;
      hyps.push({ start: open.start, end, text: "" });
      return;
    }
    if (!/^[([{]$/.test(open.text)) continue;
    const j = index(region, (t, k) => k > i && t.depth === base);
    const close = region[j];
    if (!close) return;
    const group = region.slice(i + 1, j);
    const names = group.slice(
      0,
      Math.max(
        index(group, (t) => t.text === ":"),
        0
      )
    );
    const rest = [...region.slice(j + 1), ...later];
    const used = Arr.some(names, (n) =>
      Arr.some(
        rest,
        (t) => t.text === n.text || Str.startsWith(n.text + ".")(t.text)
      )
    );
    if (!used) {
      hyps.push({ start: open.start, end: close.end, text: "" });
      for (const n of names) anon.push({ ...n, text: "_" });
    }
    i = j;
  }
};

export const plan = ({ source, target }: Target) => {
  if (!S.is(C.WellFormedString)(source) || source.length > 1_048_576) return;
  const site = locate(source, target);
  if (!site) return;
  const { header } = site;
  const colon = index(header, (t) => t.depth === 0 && t.text === ":");
  const sep = header[colon],
    tail = header.at(-1);
  if (!sep || !tail) return;
  const hyps: Edit[] = [];
  const anon: Edit[] = [];
  binders(header.slice(0, colon), header.slice(colon + 1), hyps, anon);
  let goal = header.slice(colon + 1);
  while (goal.length > 0) {
    const first = goal[0],
      last = goal.at(-1);
    if (!first || !last) return;
    if (
      first.text === "(" &&
      last.text === ")" &&
      Arr.every(goal.slice(1, -1), (t) => t.depth > first.depth)
    ) {
      goal = goal.slice(1, -1);
      continue;
    }
    const universal = first.text === "∀";
    const split = index(
      goal,
      (t) =>
        t.depth === first.depth &&
        (universal ? t.text === "," : /^(→|->)$/.test(t.text))
    );
    const arrow = goal[split];
    if (split < 0 || !arrow) break;
    if (universal)
      binders(goal.slice(1, split), goal.slice(split + 1), hyps, anon);
    else hyps.push({ start: first.start, end: arrow.end, text: "" });
    goal = goal.slice(split + 1);
  }
  const first = goal[0],
    last = goal.at(-1);
  if (!first || !last) return;
  const apply = (edits: Edit[], from: number, to: number) => {
    let out = "";
    let at = from;
    for (const e of Arr.sortWith(edits, (e) => e.start, Num.Order))
      if (e.start >= at && e.end <= to) {
        out += Str.slice(at, e.start)(source) + e.text;
        at = e.end;
      }
    return Str.trim(out + Str.slice(at, to)(source));
  };
  const statement = (edits: Edit[]) => {
    const all = [
      ...edits,
      ...Arr.filter(
        anon,
        (a) => !Arr.some(edits, (e) => e.start <= a.start && a.end <= e.end)
      ),
    ];
    const head =
      header[0] === sep ? "" : apply(all, header[0]?.start ?? 0, sep.start);
    const body = apply(all, sep.end, tail.end);
    return head ? `∀ ${head}, ${body}` : body;
  };
  const mutants: Mutant[] = [];
  const sourceHash = C.sha256Digest(source);
  const add = (kind: MutationClass, edit: Edit) => {
    const text = statement([edit]);
    const spec = { target, kind, sourceHash, mutantHash: C.sha256Digest(text) };
    mutants.push({
      spec,
      statement: text,
      replay: apply([edit], 0, source.length) + "\n",
    });
  };
  const conclusion = Str.slice(first.start, last.end)(source);
  const wrap = (text: string) => ({ ...first, end: last.end, text });
  for (const h of hyps) add("dropHypothesis", h);
  const n = find(goal, (t) => /^[1-9]\d*$/.test(t.text));
  if (n) {
    const v = BigInt(n.text);
    const to = (k: bigint) =>
      `(${Str.slice(first.start, n.start)(source)}${String(k)}${Str.slice(n.end, last.end)(source)})`;
    add("swapConstant", wrap(`${to(v + 1n)} ∧ ${to(v - 1n)}`));
  }
  const isCmp = (t: Token) => flips.has(t.text);
  const cmp = find(goal, isCmp) ?? find(header, isCmp);
  if (cmp) add("flipComparison", { ...cmp, text: flips.get(cmp.text) ?? "" });
  add("negateConclusion", wrap(`¬ (${conclusion})`));
  if (mutants.length > 64) return;
  const trivial =
    conclusion === "True" ||
    (goal.length === 3 && goal[1]?.text === "=" && first.text === last.text);
  return { mutants, trivial, site };
};

export interface Target {
  readonly source: string;
  readonly target: string;
}
export const generateMutations = ({
  source,
  target,
}: Target): ReadonlyArray<Mutant> => plan({ source, target })?.mutants ?? [];

const leaf = "first | decide | omega | (simp_all; done) | grind";
const TYPE_BOUNDS = new Map<string, readonly [string, string]>([
  ["UInt8", ["0", "255"]],
  ["UInt16", ["0", "65535"]],
  ["UInt32", ["0", "4294967295"]],
  ["UInt64", ["0", "18446744073709551615"]],
  ["USize", ["0", "65535"]],
  ["Int8", ["-128", "127"]],
  ["Int16", ["-32768", "32767"]],
  ["Int32", ["-2147483648", "2147483647"]],
  ["Int64", ["-9223372036854775808", "9223372036854775807"]],
]);
export const boundaryRefuteCandidates = (
  statement: string
): ReadonlyArray<string> => {
  const tokens = tokenize(statement);
  const texts = new Set(Arr.map(tokens, (t) => t.text));
  const hasNat = Arr.some(
    [...texts],
    (t) => t === "Nat" || /^(?:UInt\d*|USize|Fin)$/.test(t)
  );
  const hasInt = Arr.some([...texts], (t) => t === "Int" || /^Int\d+$/.test(t));
  const hasNum = Arr.some(tokens, (t) => /^\d+$/.test(t.text));
  const hasBool = texts.has("Bool");
  const hasProp = texts.has("Prop");
  const hasList = texts.has("List");
  const known = hasNat || hasInt || hasBool || hasProp || hasList;
  const out: Array<string> = [];
  const add = (term: string, cap = 12) => {
    if (!out.includes(term) && out.length < cap) out.push(term);
  };
  if (hasNat || hasInt || hasNum || !known) {
    add("0");
    add("1");
    add("-1");
    add("2");
    add("3");
  }
  for (const t of texts) {
    const bounds = TYPE_BOUNDS.get(t);
    if (bounds !== undefined) {
      add(bounds[0]);
      add(bounds[1]);
    }
  }
  if (hasList || !known) {
    add("[]");
    add("[0]");
    add("[1]");
    if (hasInt) add("[-1]");
    if (hasBool) {
      add("[false]");
      add("[true]");
    }
  }
  if (hasBool || !known) {
    add("false");
    add("true");
  }
  if (hasProp || !known) {
    add("True");
    add("False");
  }
  return out.length > 0 ? out : ["0", "1", "True", "False"];
};
const refuteWith = (candidates: ReadonlyArray<string>, depth: number): string =>
  depth === 0
    ? leaf
    : `first | ${Arr.join(
        Arr.map(
          candidates,
          (c) =>
            `(refine Classical.not_forall.2 ⟨${c}, ?_⟩; ${refuteWith(candidates, depth - 1)})`
        ),
        " | "
      )} | ${leaf}`;
export const refute = (statement: string) =>
  refuteWith(boundaryRefuteCandidates(statement), 2);
export const prove = `first | ${leaf} | (intros; ${leaf})`;
