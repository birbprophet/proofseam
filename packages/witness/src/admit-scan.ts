import * as Str from "effect/String";

import type { LeanToken } from "./dx.ts";

const ALLOW_AFTER = new Set(
  Str.split(" ")(
    "exact refine refine' apply rw cases rcases induction generalize specialize subst clear rename rename_i use exists " +
      "existsi unfold change show calc from at using revert set have let suffices match with if fun λ intro rintro " +
      "obtain fix choose apply_fun linear_combination convert interval_cases fin_cases exact_mod_cast do return pure bind " +
      "theorem lemma def example abbrev opaque axiom inductive structure class instance namespace section end open " +
      "variable universe attribute deriving mutual import module prelude private protected noncomputable partial unsafe " +
      "macro syntax elab notation infix infixl infixr prefix postfix initialize builtin_initialize macro_rules " +
      "elab_rules run_cmd run_elab run_meta set_option check reduce export include omit where"
  )
);
const CMD_START = new Set(
  Str.split(" ")(
    "theorem lemma def example abbrev opaque axiom inductive structure class instance namespace section end import module prelude"
  )
);
const TERM_CHARS = new Set(Str.split(" ")("+ - * / = < ≤ ≥ ≠ ∧ ∨ → ↔ :"));
const BINDER_CHARS = new Set(Str.split(" ")("∃ ∀ ⟨ [ ,"));
const isArrow = (a?: LeanToken, b?: LeanToken): boolean =>
  a?.text === "=" &&
  b?.text === ">" &&
  a.line === b.line &&
  b.col === a.col + 1;
const arrowAt = (a?: LeanToken, b?: LeanToken): boolean =>
  isArrow(a, b) || a?.text === "↦";
const adjacent = (a: LeanToken | undefined, b: LeanToken): boolean =>
  a !== undefined && a.line === b.line && b.col === a.col + a.text.length;
const sameLine = (a: LeanToken | undefined, b: LeanToken): boolean =>
  a !== undefined && a.line === b.line;
const binderAhead = (tokens: ReadonlyArray<LeanToken>, i: number): boolean => {
  const line = tokens[i]?.line;
  const [n, n2, n3] = [tokens[i + 1], tokens[i + 2], tokens[i + 3]];
  const same = (t: LeanToken | undefined) => t !== undefined && t.line === line;
  return (
    same(n) &&
    (n?.text === ":" ||
      n?.text === "," ||
      arrowAt(n, n2) ||
      (n?.kind === "id" &&
        same(n2) &&
        (n2?.text === ":" || n2?.text === "," || arrowAt(n2, n3))))
  );
};
export const leanAdmitTacticLines = (
  tokens: ReadonlyArray<LeanToken>
): ReadonlySet<number> => {
  const lines = new Set<number>();
  const blocks: Array<{ baseCol?: number }> = [];
  let lambdaPending = 0;
  let lambdaArrowIndex = -1;
  let termLetPending = 0;
  const letSemi = new Set<number>();
  for (let i = 0; i < tokens.length; i += 1) {
    const tok = tokens[i];
    if (tok === undefined) continue;
    const prev = tokens[i - 1];
    const prev2 = tokens[i - 2];
    const prev3 = tokens[i - 3];
    const top = blocks[blocks.length - 1];
    if (top !== undefined) {
      if (tok.lineStart) {
        if (top.baseCol === undefined) {
          if (CMD_START.has(tok.text)) blocks.pop();
          else top.baseCol = tok.col;
        } else if (
          tok.col < top.baseCol ||
          (tok.col === top.baseCol && CMD_START.has(tok.text))
        )
          blocks.pop();
      }
      const cur = blocks[blocks.length - 1];
      if (cur !== undefined && cur.baseCol === undefined) cur.baseCol = tok.col;
    }
    if (
      tok.kind === "id" &&
      (tok.text === "by" || tok.text === "decreasing_by")
    ) {
      termLetPending = 0;
      blocks.push({});
      continue;
    }
    if (tok.kind === "id" && (tok.text === "fun" || tok.text === "λ"))
      lambdaPending += 1;
    else if ((tok.text === "↦" || isArrow(prev, tok)) && lambdaPending > 0) {
      lambdaPending -= 1;
      lambdaArrowIndex = i;
    }
    if (tok.kind === "id" && tok.text === "let") {
      const termPrev =
        (sameLine(prev, tok) &&
          prev !== undefined &&
          prev.text !== "|" &&
          (ALLOW_AFTER.has(prev.text) ||
            TERM_CHARS.has(prev.text) ||
            BINDER_CHARS.has(prev.text) ||
            prev.text === "(")) ||
        (sameLine(prev, tok) && prev?.text === ";" && letSemi.has(i - 1));
      if (termPrev) termLetPending += 1;
    }
    if (tok.text === ";" && termLetPending > 0) {
      termLetPending -= 1;
      letSemi.add(i);
    }
    if (tok.kind !== "id" || tok.text !== "admit") continue;
    if (blocks.length === 0) {
      if (prev?.text === "|" && prev2?.kind === "id" && prev2.text === "tactic")
        lines.add(tok.line);
      continue;
    }
    const binderOk = binderAhead(tokens, i);
    if (tok.lineStart && !binderOk) {
      lines.add(tok.line);
      continue;
    }
    const samePrev = sameLine(prev, tok);
    const prevArrow = prev?.text === "↦" || isArrow(prev2, prev);
    const openOk =
      samePrev &&
      ((prev2 !== undefined &&
        sameLine(prev2, tok) &&
        (ALLOW_AFTER.has(prev2.text) ||
          TERM_CHARS.has(prev2.text) ||
          prev2.text === "," ||
          prev2.text === "[" ||
          prev2.text === "⟨")) ||
        (prev2?.kind === "id" &&
          sameLine(prev2, tok) &&
          !ALLOW_AFTER.has(prev2.text) &&
          prev3?.kind === "id" &&
          sameLine(prev3, tok) &&
          ALLOW_AFTER.has(prev3.text)));
    const allow =
      binderOk ||
      (samePrev && prev !== undefined && ALLOW_AFTER.has(prev.text)) ||
      (samePrev && prevArrow && lambdaArrowIndex === i - 1) ||
      (samePrev &&
        prev?.text === ">" &&
        !prevArrow &&
        !(prev2?.text === ";" && prev3?.text === "<")) ||
      (samePrev &&
        prev !== undefined &&
        (TERM_CHARS.has(prev.text) || BINDER_CHARS.has(prev.text))) ||
      (prev?.text === "." && adjacent(prev, tok)) ||
      (samePrev && prev?.text === ";" && letSemi.has(i - 1)) ||
      ((prev?.text === "(" || prev?.text === "{") && openOk);
    if (!allow) lines.add(tok.line);
  }
  return lines;
};
