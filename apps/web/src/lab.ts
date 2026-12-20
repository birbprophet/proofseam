import { Schema } from "effect";
import * as Arr from "effect/Array";
import * as Str from "effect/String";
import { Html } from "effect/ui/html";

export const groups = [
  ["base", "onlyif", "if"],
  ["limit0", "limit1", "limit2"],
  ["step0", "step1", "step2"],
] as const;
export const labels = {
  base: "P ↔ Q",
  onlyif: "P → Q",
  if: "Q → P",
  limit0: "y < 8",
  limit1: "y ≤ 8",
  limit2: "y ≤ 7",
  step0: "n < y",
  step1: "n ≤ y",
  step2: "y = n + 1",
};
const names = ["Implication", "Bounds", "Progress"];
const Model = Schema.Struct({
  chapter: Schema.Int,
  rules: Schema.Array(Schema.Int),
  values: Schema.Array(Schema.Int),
});
const Message = Schema.Struct({
  kind: Schema.Literals(["chapter", "rules", "values", "find", "next"]),
  index: Schema.Int,
});
type Msg = typeof Message.Type;
function compare(m: typeof Model.Type, i: number) {
  const chapter = m.chapter,
    choice = m.rules[chapter];
  if (chapter === 0) {
    const p = (i & 2) !== 0,
      q = (i & 1) !== 0;
    return [p === q, [p === q, !p || q, !q || p][choice]];
  }
  if (chapter === 1) return [i < 8, choice === 1 ? i <= 8 : i <= 7];
  return [i > 4, [i > 4, i >= 4, i === 5][choice]];
}
const truth = (b: boolean) => (b ? "True" : "False");
const Lab = Html.component({
  name: "Lab",
  model: Model,
  message: Message,
  events: Message,
}).make({
  init: () => ({ chapter: 0, rules: [1, 1, 2], values: [0, 7, 5] }),
  update: ($, msg) => {
    const m = $.model,
      i = m.chapter;
    const { kind, index } = msg;
    const replace = (arr: readonly number[], n: number) =>
      Arr.map(arr, (v, k) => (i === k ? n : v));
    if (kind === "find") {
      const [a, b] = compare(m, m.values[i]);
      if (a !== b) return $.emit(msg);
      const rules =
        m.rules[i] === 0 || (i === 1 && m.rules[i] === 2)
          ? replace(m.rules, 1)
          : m.rules;
      return {
        ...m,
        rules,
        values: replace(
          m.values,
          [rules[i] === 2 ? 2 : 1, 8, rules[i] === 2 ? 6 : 4][i]
        ),
      };
    }
    if (kind === "next") {
      $.emit(msg);
      return { ...m, chapter: (i + 1) % 3 };
    }
    if (kind === "chapter") return { ...m, chapter: index };
    return { ...m, [kind]: replace(m[kind], index) };
  },
  view: (h, m) => {
    const chapter = m.chapter,
      choice = m.rules[chapter],
      key = groups[chapter][choice],
      y = m.values[chapter],
      left = key === "onlyif",
      same = choice === 0,
      fixed = same || key === "limit2";
    const [a, b] = compare(m, y),
      base = labels[groups[chapter][0]],
      head = labels[key];
    const difference = a !== b ? "See gate result ↓" : "Show a difference";
    const info = (() => {
      if (chapter === 0) {
        if (a !== b)
          return left
            ? "P is false, so P → Q holds. The missing direction, Q → P, fails."
            : "Q is false, so Q → P holds. The missing direction, P → Q, fails.";
        if (same) return "Both columns agree on every row.";
        const hint = left ? "P = false and Q = true" : "P = true and Q = false";
        return (
          "Both statements are " +
          (a ? "true" : "false") +
          " here. Try " +
          hint +
          "."
        );
      }
      if (a !== b) {
        if (a)
          return (
            "The original allows " + y + ". The revision requires exactly 5."
          );
        return chapter === 1
          ? "Only the revision allows 8. The old upper limit was 7."
          : "Returning 4 leaves the input unchanged. Only the revision allows that.";
      }
      let hint = "The statements are identical.";
      if (key === "limit1") hint = "Try the endpoint, 8.";
      if (key === "limit2")
        hint = "On Nat, these bounds agree for every value.";
      if (key === "step1") hint = "Try returning the input, 4.";
      if (key === "step2") hint = "Try a jump of two, from 4 to 6.";
      return "Both " + (a ? "accept " : "reject ") + y + ". " + hint;
    })();
    const select = (kind: Msg["kind"], index: number): Msg => ({ kind, index });
    return h.div.attr("data-key", key).children(
      h.div
        .attr("id", "chapters")
        .attr("role", "group")
        .attr("aria-label", "Choose a Lean example")
        .children(
          h.button
            .attr("aria-pressed", chapter === 0 ? "true" : "false")
            .on("click", select("chapter", 0))
            .children(
              h.svg
                .attr("viewBox", "0 0 26 20")
                .children(h.path.attr("d", "M2 6h21l-4-4M24 14H3l4 4")),
              "Implication"
            ),
          h.button
            .attr("aria-pressed", chapter === 1 ? "true" : "false")
            .on("click", select("chapter", 1))
            .children(
              h.svg
                .attr("viewBox", "0 0 26 20")
                .children(
                  h.path.attr("d", "M1 10H25M4 7v6M10 7v6M16 7v6M22 3v14")
                ),
              "Bounds"
            ),
          h.button
            .attr("aria-pressed", chapter === 2 ? "true" : "false")
            .on("click", select("chapter", 2))
            .children(
              h.svg
                .attr("viewBox", "0 0 26 20")
                .children(h.path.attr("d", "M1 17h8v-6h8V5h8")),
              "Progress"
            )
        ),
      h.section.class("lab").children(
        h.div.children(
          h.h2
            .id("headline")
            .children(
              [
                "Which direction matters?",
                "Does 8 count?",
                "How big is the step?",
              ][chapter]
            ),
          h.p
            .class("lead")
            .id("description")
            .children(
              [
                "Pick an implication, then select a row. Look for a case where the new statement holds and the original fails.",
                "The function caps a natural number at 7. Move the slider to test which outputs each statement allows.",
                "Start at n = 4. Which outputs y guarantee progress? Compare a larger result with a step of exactly one.",
              ][chapter]
            ),
          h.fieldset.children(
            h.legend.children("Head statement"),
            h.div.id("choices").children(
              ...Arr.map(groups[chapter], (k, i) =>
                h.button
                  .attr("aria-pressed", i === choice ? "true" : "false")
                  .on("click", select("rules", i))
                  .children(labels[k])
              )
            )
          )
        ),
        h.div.class("instrument").children(
          chapter === 0
            ? h.div.id("proof").children(
                h.div
                  .class("grid head")
                  .children(
                    h.span.children("P"),
                    h.span.children("Q"),
                    h.span.children(base),
                    h.span.id("col").children(head)
                  ),
                h.div.id("rows").children(
                  ...Arr.map([0, 1, 2, 3], (i) => {
                    const [x, z] = compare(m, i);
                    return h.button
                      .class(
                        "grid test" +
                          (i === y ? " active" : "") +
                          (x === z ? " stable" : "")
                      )
                      .attr("aria-pressed", i === y ? "true" : "false")
                      .on("click", select("values", i))
                      .children(
                        ...Arr.map([(i & 2) !== 0, (i & 1) !== 0, x, z], (v) =>
                          h.span.children(truth(v))
                        )
                      );
                  })
                )
              )
            : h.div.id("numeric").children(
                h.label
                  .attr("for", "value")
                  .children(
                    "Candidate output y ",
                    h.output.id("out").children(String(y))
                  ),
                h.input
                  .attr("type", "range")
                  .attr("min", "0")
                  .attr("max", "12")
                  .id("value")
                  .value(String(y))
                  .on("input", ({ value }) => select("values", Number(value))),
                h.div.id("ticks").children(
                  ...Array.from({ length: 13 }, (_, i) => {
                    const [x, z] = compare(m, i);
                    return h.button
                      .attr("data-base", String(x))
                      .attr("data-head", String(z))
                      .attr("aria-pressed", i === y ? "true" : "false")
                      .attr("aria-label", "Test output " + i)
                      .on("click", select("values", i))
                      .children(String(i));
                  })
                ),
                ...Arr.map([a, b], (v, i) =>
                  h.div
                    .class("ver")
                    .children(
                      h.span.children(i === 1 ? "Head" : "Base"),
                      h.code.children(
                        Str.replace(
                          Str.replace(i === 1 ? head : base, "y", String(y)),
                          "n",
                          "4"
                        )
                      ),
                      h.b.class(v ? "" : "no").children(truth(v))
                    )
                )
              ),
          h.p.id("explain").attr("aria-live", "polite").children(info)
        )
      ),
      h.div.id("walk").children(
        h.button
          .id("find")
          .on("click", select("find", 0))
          .children(fixed ? "Try a weaker rule" : difference),
        h.button
          .id("next")
          .on("click", select("next", 0))
          .children("Next · " + names[(chapter + 1) % 3] + " →")
      )
    );
  },
});

export const LabView = { component: Lab };
