import * as Str from "effect/String";

import type { LeanToken } from "./dx.ts";

const TACTIC_COMBINATORS = new Set(
  Str.split(" ")(
    "try repeat repeat' all_goals any_goals focus first iterate with_reducible"
  )
);
const TERM_INTRO = new Set(
  Str.split(" ")(
    "fun λ let have show exact refine apply rw simp simpa calc from match with ( [ , ⟨ + - * / ≤ ≥ ≠ ∧ ∨ → ↔ ∀ ∃ |"
  )
);
const TERM_NEXT = new Set(
  Str.split(" ")("= : . , ) ] + - * / < > ≤ ≥ ≠ ∧ ∨ → ↔ ⟩")
);
const CMD_START = new Set(
  Str.split(" ")(
    "theorem lemma def example abbrev opaque axiom inductive structure class instance namespace section end " +
      "variable universe attribute deriving mutual import module prelude private protected noncomputable partial unsafe"
  )
);
const isArrow = (a: LeanToken | undefined, b: LeanToken | undefined): boolean =>
  a?.text === "=" &&
  b?.text === ">" &&
  a.line === b.line &&
  b.col === a.col + 1;
export const leanAdmitTacticLines = (
  tokens: ReadonlyArray<LeanToken>
): ReadonlySet<number> => {
  const lines = new Set<number>();
  const blocks: Array<{ readonly depth: number; baseCol?: number }> = [];
  const termLets: Array<number> = [];
  const letSemi = new Set<number>();
  let lambdaPending = 0;
  let lambdaArrowIndex = -1;
  for (let i = 0; i < tokens.length; i += 1) {
    const tok = tokens[i];
    if (tok === undefined) continue;
    const prev = tokens[i - 1];
    const prev2 = tokens[i - 2];
    const prev3 = tokens[i - 3];
    const next = tokens[i + 1];
    const next2 = tokens[i + 2];
    if (tok.text === ")" || tok.text === "]" || tok.text === "}")
      while (
        blocks.length > 0 &&
        tok.depth <= (blocks[blocks.length - 1]?.depth ?? -1)
      )
        blocks.pop();
    const top = blocks[blocks.length - 1];
    if (top !== undefined) {
      const base = top.baseCol;
      if (
        tok.lineStart &&
        (base === undefined ||
          tok.col < base ||
          (tok.col === base && CMD_START.has(tok.text)))
      ) {
        if (base === undefined && !CMD_START.has(tok.text))
          top.baseCol = tok.col;
        else blocks.pop();
      }
      const cur = blocks[blocks.length - 1];
      if (cur !== undefined && cur.baseCol === undefined) cur.baseCol = tok.col;
    }
    if (tok.kind === "id" && (tok.text === "fun" || tok.text === "λ"))
      lambdaPending += 1;
    else if (isArrow(prev, tok) && lambdaPending > 0) {
      lambdaPending -= 1;
      lambdaArrowIndex = i;
    }
    if (tok.kind === "id" && tok.text === "let") {
      const termPrev =
        (prev !== undefined &&
          prev.text !== "|" &&
          (TERM_INTRO.has(prev.text) || prev.text === "=")) ||
        (prev?.text === ";" && letSemi.has(i - 1));
      if (termPrev) termLets.push(tok.depth);
    }
    if (tok.text === ";" && termLets[termLets.length - 1] === tok.depth) {
      termLets.pop();
      letSemi.add(i);
    }
    if (tok.kind === "id" && tok.text === "by") {
      blocks.push({ depth: tok.depth });
      continue;
    }
    if (tok.kind !== "id" || tok.text !== "admit" || blocks.length === 0)
      continue;
    if (prev?.kind === "id" && prev.text === "by") {
      lines.add(tok.line);
      continue;
    }
    if (prev?.text === ";") {
      if (
        !letSemi.has(i - 1) &&
        (next === undefined || !TERM_NEXT.has(next.text))
      )
        lines.add(tok.line);
      continue;
    }
    if (prev?.text === "{") {
      if (next?.text !== ":" && next?.text !== "," && next?.text !== "=")
        lines.add(tok.line);
      continue;
    }
    if (prev?.text === "·") {
      if (prev2?.text !== "(" && prev2?.text !== "[" && prev2?.text !== ",")
        lines.add(tok.line);
      continue;
    }
    if (prev?.text === "|") {
      if (!isArrow(next, next2)) lines.add(tok.line);
      continue;
    }
    if (prev?.text === "(") {
      const start =
        prev2?.kind === "id" &&
        (prev2.text === "by" || TACTIC_COMBINATORS.has(prev2.text));
      if (
        next?.text !== ":" &&
        (start ||
          prev2?.text === ";" ||
          prev2?.text === "{" ||
          prev2?.text === "·")
      )
        lines.add(tok.line);
      continue;
    }
    if (isArrow(prev2, prev)) {
      if (lambdaArrowIndex !== i - 1) lines.add(tok.line);
      continue;
    }
    if (prev?.kind === "id" && TACTIC_COMBINATORS.has(prev.text)) {
      lines.add(tok.line);
      continue;
    }
    if (prev?.text === ">" && prev2?.text === ";" && prev3?.text === "<") {
      lines.add(tok.line);
      continue;
    }
    if (
      tok.lineStart &&
      !(prev !== undefined && TERM_INTRO.has(prev.text)) &&
      prev?.text !== "=" &&
      prev?.text !== ":" &&
      (next === undefined || !TERM_NEXT.has(next.text))
    )
      lines.add(tok.line);
  }
  return lines;
};
