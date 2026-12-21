import { Schema } from "effect";
import * as Arr from "effect/Array";
import * as Str from "effect/String";
import { Html } from "effect/ui/html";

import { copyText, field, heading, mono, press } from "./ui.ts";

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
const tab = `${press} group relative flex items-center gap-2.5 text-body min-h-15.5 text-ink-muted aria-pressed:text-ink after:absolute after:inset-x-0 after:-bottom-px after:h-0.5 after:bg-revised after:opacity-0 after:scale-x-35 after:origin-center after:transition-compositor after:duration-state aria-pressed:after:opacity-100 aria-pressed:after:scale-x-100 max-phone:flex-col max-phone:gap-1.5 max-phone:py-2.5 max-phone:px-1.25 max-phone:text-label`;
const tabIcon =
  "w-6 stroke-current stroke-[1.6] fill-none transition-compositor duration-state group-aria-pressed:text-revised group-aria-pressed:-translate-y-px max-phone:w-5";
const choiceButton = `${press} min-h-11.5 border border-line-control rounded-control font-plex leading-[normal] text-ui hover:text-original hover:bg-surface-raised aria-pressed:border-revised aria-pressed:bg-revised-wash aria-pressed:text-revised max-phone:text-note max-mini:px-0.5`;
const tableRow =
  "grid grid-cols-[1fr_1fr_1.25fr_1.25fr] items-center text-center border-b border-line font-plex leading-[normal]";
const rowButton = `${press} ${tableRow} hover:text-original w-full relative min-h-11.25 text-ink text-ui hover:bg-surface-raised aria-pressed:bg-surface-active active:scale-[0.992] before:absolute before:left-0 before:inset-y-1.5 before:w-0.75 before:bg-original before:opacity-0 before:scale-y-35 before:origin-center before:transition-compositor before:duration-state aria-pressed:before:opacity-100 aria-pressed:before:scale-y-100 max-phone:text-note`;
const tick = `${press} flex-1 min-w-0 h-10.5 relative text-ink-muted pb-2.5 hover:bg-surface-active hover:text-ink aria-pressed:bg-surface-active aria-pressed:text-ink before:absolute before:inset-x-0 before:h-0.75 before:bg-line before:bottom-2 before:transition-compositor before:duration-state after:absolute after:inset-x-0 after:h-0.75 after:bg-line after:bottom-0.5 after:transition-compositor after:duration-state data-[base=true]:before:bg-original data-[head=true]:after:bg-revised`;
const walkButton = `${press} font-semibold min-h-11 whitespace-nowrap hover:underline hover:underline-offset-5`;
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
        .class(
          "flex justify-center gap-tabs border-b border-line mt-3 max-phone:gap-0 max-phone:justify-between"
        )
        .attr("role", "group")
        .attr("aria-label", "Choose a Lean example")
        .children(
          h.button
            .class(tab)
            .attr("aria-pressed", chapter === 0 ? "true" : "false")
            .on("click", select("chapter", 0))
            .children(
              h.svg
                .class(tabIcon)
                .attr("viewBox", "0 0 26 20")
                .children(h.path.attr("d", "M2 6h21l-4-4M24 14H3l4 4")),
              "Implication"
            ),
          h.button
            .class(tab)
            .attr("aria-pressed", chapter === 1 ? "true" : "false")
            .on("click", select("chapter", 1))
            .children(
              h.svg
                .class(tabIcon)
                .attr("viewBox", "0 0 26 20")
                .children(
                  h.path.attr("d", "M1 10H25M4 7v6M10 7v6M16 7v6M22 3v14")
                ),
              "Bounds"
            ),
          h.button
            .class(tab)
            .attr("aria-pressed", chapter === 2 ? "true" : "false")
            .on("click", select("chapter", 2))
            .children(
              h.svg
                .class(tabIcon)
                .attr("viewBox", "0 0 26 20")
                .children(h.path.attr("d", "M1 17h8v-6h8V5h8")),
              "Progress"
            )
        ),
      h.section
        .class(
          "grid grid-cols-[1fr_1.1fr] gap-[6%] items-start pt-12 pb-2.5 *:min-w-0 max-wide:grid-cols-1 max-wide:gap-5 max-wide:pt-9 max-phone:gap-3.75"
        )
        .children(
          h.div.children(
            h.h2
              .class(`${heading} text-heading`)
              .id("headline")
              .children(
                [
                  "Which direction matters?",
                  "Does 8 count?",
                  "How big is the step?",
                ][chapter]
              ),
            h.p
              .class(
                `${copyText} mt-4.5 mb-6 min-h-l45 max-w-[39ch] max-wide:mt-3 max-wide:mb-4.5 max-wide:min-h-l3 max-wide:max-w-[54ch] max-phone:min-h-l45`
              )
              .id("description")
              .children(
                [
                  "Pick an implication, then select a row. Look for a case where the new statement holds and the original fails.",
                  "The function caps a natural number at 7. Move the slider to test which outputs each statement allows.",
                  "Start at n = 4. Which outputs y guarantee progress? Compare a larger result with a step of exactly one.",
                ][chapter]
              ),
            h.fieldset.class("border-0 m-0 p-0 min-w-0").children(
              h.legend
                .class("p-0 mb-3 text-ui text-ink-muted")
                .children("Head statement"),
              h.div
                .id("choices")
                .class("grid grid-cols-3 gap-2")
                .children(
                  ...Arr.map(groups[chapter], (k, i) =>
                    h.button
                      .class(choiceButton)
                      .attr("aria-pressed", i === choice ? "true" : "false")
                      .on("click", select("rules", i))
                      .children(labels[k])
                  )
                )
            )
          ),
          h.div.class("min-h-71 max-wide:min-h-66.5").children(
            chapter === 0
              ? h.div.id("proof").children(
                  h.div
                    .class(
                      `${tableRow} min-h-8.5 text-ink-muted text-label max-phone:text-note`
                    )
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
                        .class(rowButton)
                        .attr("aria-pressed", i === y ? "true" : "false")
                        .on("click", select("values", i))
                        .children(
                          ...Arr.map(
                            [(i & 2) !== 0, (i & 1) !== 0, x, z],
                            (v, k) =>
                              h.span
                                .class(
                                  [
                                    "",
                                    "",
                                    "text-original",
                                    x === z ? "text-original" : "text-revised",
                                  ][k]
                                )
                                .children(truth(v))
                          )
                        );
                    })
                  )
                )
              : h.div.id("numeric").children(
                  h.label
                    .class(
                      "flex items-center justify-between h-11.25 text-body"
                    )
                    .attr("for", "value")
                    .children(
                      "Candidate output y ",
                      h.output
                        .class(`${mono} text-subhead text-revised`)
                        .id("out")
                        .children(String(y))
                    ),
                  h.input
                    .class(`${field} mt-2 w-full accent-revised h-7`)
                    .attr("type", "range")
                    .attr("min", "0")
                    .attr("max", "12")
                    .id("value")
                    .value(String(y))
                    .on("input", ({ value }) =>
                      select("values", Number(value))
                    ),
                  h.div
                    .id("ticks")
                    .class(
                      `flex justify-between gap-0.5 mb-2 ${mono} text-note text-ink-muted`
                    )
                    .children(
                      ...Array.from({ length: 13 }, (_, i) => {
                        const [x, z] = compare(m, i);
                        return h.button
                          .class(tick)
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
                      .class(
                        `flex items-center justify-between border-b border-line h-13.5 ${mono} text-label`
                      )
                      .children(
                        h.span
                          .class(i === 1 ? "text-revised" : "text-original")
                          .children(i === 1 ? "Head" : "Base"),
                        h.code
                          .class("[font:inherit]")
                          .children(
                            Str.replace(
                              Str.replace(
                                i === 1 ? head : base,
                                "y",
                                String(y)
                              ),
                              "n",
                              "4"
                            )
                          ),
                        h.b
                          .class(
                            v
                              ? "font-normal text-original"
                              : "font-normal text-revised"
                          )
                          .children(truth(v))
                      )
                  )
                ),
            h.p
              .class(`${copyText} mt-4 min-h-l3 text-ui max-phone:min-h-l45`)
              .id("explain")
              .attr("aria-live", "polite")
              .children(info)
          )
        ),
      h.div
        .id("walk")
        .class(
          "flex items-center justify-between gap-3.5 mb-8 max-phone:text-label max-phone:mb-5 max-mini:text-note max-mini:gap-1"
        )
        .children(
          h.button
            .class(`${walkButton} text-original`)
            .id("find")
            .on("click", select("find", 0))
            .children(fixed ? "Try a weaker rule" : difference),
          h.button
            .class(`${walkButton} text-revised`)
            .id("next")
            .on("click", select("next", 0))
            .children("Next · " + names[(chapter + 1) % 3] + " →")
        )
    );
  },
});

export const LabView = { component: Lab };
