import * as Str from "effect/String";

import type { LeanToken } from "./dx.ts";

const words = (s: string) => new Set(Str.split(" ")(s));
const declarations = words(
  "def theorem lemma example abbrev instance opaque axiom structure class inductive"
);
const commands = words(
  "section namespace end variable variables universe universes open export import attribute syntax macro elab #"
);
const sections = words("section namespace");
const locals = words("let have");
const lambda = words("fun λ ∀ forall ∃");
const brackets = words("( { [");
const closing = words(") } ]");
const bare = (s: string) => (s[0] === "«" ? Str.slice(1, -1)(s) : s);

const candidates = words("sorryAx trustCompiler native_decide bv_decide");
export const leanBindings = (tokens: ReadonlyArray<LeanToken>) => {
  const bound = new Set<LeanToken>();
  const word = (i: number) => {
    const t = tokens[i];
    return t && t.kind !== "str" ? t.text : "";
  };
  const depth = (i: number) => tokens[i]?.depth ?? -1;
  const command = (i: number) =>
    depth(i) === 0 && (declarations.has(word(i)) || commands.has(word(i)));
  const levels = (i: number) => {
    for (let j = i - 1; j >= 0; j -= 1) {
      const w = word(j);
      if (w === "Type" || w === "Sort" || (w === "{" && word(j - 1) === "."))
        return true;
      if (w === ":" || w === "=" || w === "," || command(j) || closing.has(w))
        break;
    }
    return false;
  };
  const pattern = (i: number) => {
    for (let j = i + 1; j < tokens.length && depth(j) >= depth(i); j += 1) {
      if (depth(j) !== depth(i)) continue;
      const w = word(j);
      if (w === "=" && word(j + 1) === ">") return true;
      if (w === "|" || closing.has(w) || command(j)) break;
    }
    return false;
  };
  const products = new Map<number, number>();
  for (const [start, token] of tokens.entries()) {
    if (!locals.has(token.text) && token.text !== "|") continue;
    const base = token.depth;
    let open = start + 1;
    while (tokens[open]?.kind === "id" && !command(open)) open += 1;
    if (word(open) !== "(") continue;
    const names: Array<number> = [];
    let annotation = tokens.length;
    let j = open + 1;
    for (; depth(j) > base; j += 1) {
      const w = word(j);
      if (w === ":") annotation = Math.min(annotation, depth(j));
      if (depth(j) < annotation || (w === "," && depth(j) === annotation)) {
        annotation = tokens.length;
        if (tokens[j]?.kind === "id") names.push(j);
      }
    }
    if (
      token.text === "|"
        ? word(j) === "=" && word(j + 1) === ">"
        : word(j) === ":" || word(j) === "←"
    )
      for (const index of names) products.set(index, start);
  }
  const binder = (i: number) => {
    const product = products.get(i);
    if (product !== undefined)
      return { start: product, level: false, section: false };
    let base = depth(i);
    let grouped = false;
    let typed = false;
    for (let j = i - 1; j >= 0; j -= 1) {
      const w = word(j);
      if (depth(j) > base) continue;
      if (depth(j) < base) {
        if (!brackets.has(w)) break;
        base = depth(j);
        if (w === "{" && word(j - 1) === ".")
          return { start: j, level: true, section: false };
        if (!grouped) {
          grouped = true;
          for (let k = i + 1; depth(k) === base + 1; k += 1) {
            if (word(k) === ":") {
              typed = true;
              break;
            }
            if (tokens[k]?.kind !== "id") break;
          }
        }
        continue;
      }
      if (w === "universe" || w === "universes")
        return { start: j, level: true, section: true };
      if (w === "variable" || w === "variables")
        return grouped && typed
          ? { start: j, level: false, section: true }
          : undefined;
      if (declarations.has(w))
        return grouped && typed
          ? { start: j, level: false, section: false }
          : undefined;
      if (lambda.has(w) || (w === "|" && pattern(j)) || locals.has(w))
        return { start: j, level: false, section: false };
      if (
        w === ":" ||
        w === "=" ||
        w === ";" ||
        w === ">" ||
        w === "↦" ||
        w === "←" ||
        w === "by" ||
        w === "|" ||
        w === "in" ||
        command(j)
      )
        break;
      if (w === "," && !grouped) {
        let k = j - 1;
        while (
          k >= 0 &&
          depth(k) >= base &&
          word(k) !== "|" &&
          word(k) !== ">" &&
          word(k) !== "="
        )
          k -= 1;
        if (word(k) !== "|") break;
      }
      if (brackets.has(w) && !grouped) break;
    }
    return undefined;
  };
  const active = new Map<
    string,
    Array<{ end: number; from: number; level: boolean }>
  >();
  for (const [i, t] of tokens.entries()) {
    if (t.kind !== "id") continue;
    const id = bare(t.text);
    if (!candidates.has(id)) continue;
    if (
      (id === "native_decide" || id === "bv_decide") &&
      (word(i - 1) === "by" || word(i - 1) === "<" || word(i - 1) === "|") &&
      !pattern(i - 1)
    )
      continue;
    const ranges = active.get(id) ?? [];
    const binding = binder(i);
    if (!binding) {
      for (const range of ranges)
        if (i >= range.from && i < range.end && (!range.level || levels(i)))
          bound.add(t);
      continue;
    }
    bound.add(t);
    const { start, level, section } = binding;
    const head = word(start);
    const base = depth(start);
    const local = locals.has(head);
    let from = local ? tokens.length : i + 1;
    let nested = 0;
    let rhs = false;
    let end = i + 1;
    for (; end < tokens.length; end += 1) {
      const w = word(end);
      const next = tokens[end];
      if (section) {
        if (depth(end) !== 0) continue;
        if (sections.has(w)) nested += 1;
        if (w === "end") {
          if (nested === 0) break;
          nested -= 1;
        }
        continue;
      }
      if (
        command(end) ||
        depth(end) < base ||
        (depth(end) === base && closing.has(w))
      )
        break;
      if (depth(end) !== base) continue;
      if ((head === "|" || (local && end > from)) && w === "|" && pattern(end))
        break;
      if (
        (head === "fun" ||
          head === "λ" ||
          (head === "|" && products.has(i)) ||
          (local && end > from)) &&
        w === ","
      )
        break;
      if (local && from === tokens.length) {
        if (w === "=" || w === "←") rhs = true;
        else if (
          rhs &&
          (w === ";" ||
            (next?.lineStart && next.col <= (tokens[start]?.col ?? 0)))
        )
          from = end;
      }
      if (
        local &&
        next?.lineStart &&
        next.col < (tokens[start]?.col ?? 0) &&
        end > from
      )
        break;
    }
    ranges.push({ from, end, level });
    active.set(id, ranges);
  }
  return bound;
};
