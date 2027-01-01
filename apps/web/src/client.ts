import { Effect, Schema } from "effect";
import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Str from "effect/String";
import { HtmlHydrate } from "effect/ui/html";

import promptText from "./agent.txt?raw";
import { createScene } from "./client-scene.ts";
import { bindArrowKeys, bindCopy } from "./controls.ts";
import { LabView, groups, labels } from "./lab.ts";
import { bindDisclosureMotion, bindRowFeedback, nudge } from "./motion.ts";
import records from "./records.json" with { type: "json" };
import { transcript } from "./ui.ts";
import { registerWebMcpTools } from "./webmcp.ts";

function required<T>(value: T | null | undefined): T {
  if (value === null || value === undefined)
    throw new Error("Missing page element");
  return value;
}
function $<T extends HTMLElement = HTMLElement>(s: string) {
  return required(document.querySelector<T>(s));
}
type Key = keyof typeof records;
const decode = Schema.decodeSync(
  Schema.fromJsonString(
    Schema.Struct({
      verdict: Schema.String,
      blocking: Schema.Boolean,
      findings: Schema.Array(Schema.Struct({ detail: Schema.String })),
    })
  )
);
const pretty = (text: string) =>
  Schema.encodeSync(Schema.fromJsonString(Schema.Unknown, { space: 2 }))(
    Schema.decodeSync(Schema.fromJsonString(Schema.Unknown))(text)
  );
const all = (s: string) =>
    Array.from(document.querySelectorAll<HTMLElement>(s)),
  reduce = matchMedia("(prefers-reduced-motion: reduce)");
let chapter = 0,
  ratio = 0.55,
  fixed = false,
  paused = reduce.matches;
const source = [
  "theorem rule (a b : Bool) :",
  "both a b = true ↔ (a = true ∧ b = true)",
  "cases a <;> cases b <;> decide",
  "def both (a b : Bool) := a && b",
  "P → Q   Q → P   P ↔ Q",
];
const hero = $("header");
const { max, min } = Math;
const scene = createScene({
  cv: $<HTMLCanvasElement>("canvas"),
  hero,
  river: $<HTMLCanvasElement>("#river"),
  lake: $<HTMLCanvasElement>("#echo"),
  source,
  getChapter: () => chapter,
  getRatio: () => ratio,
  isFixed: () => fixed,
  required,
});
const log = $("#history"),
  screenBox = $("#screen"),
  line = $<HTMLInputElement>("#line"),
  hist: string[] = [];
let pos = 0;
let booted = false;
const motionDisabled = () => paused || reduce.matches;
const animate = (el: Element, y = 4, duration = 220, fromOpacity = 0.55) =>
  nudge({ el, isDisabled: motionDisabled, y, duration, fromOpacity });
function print(s: string, cls = "") {
  let d = document.createElement("div");
  d.className = cls;
  if (cls === transcript.command)
    d.append(
      ...Arr.flatMap(Str.split(s, " "), (word) => {
        const part = document.createElement("span");
        part.textContent = word;
        if (word.length < 24) part.className = "whitespace-nowrap";
        return [part, " "];
      })
    );
  else d.textContent = s;
  log.append(d);
  if (booted) animate(d, 4, 180, 0);
  while (log.children.length > 100) log.firstChild?.remove();
  screenBox.scrollTop = screenBox.scrollHeight;
}
const slider = $<HTMLInputElement>("#reveal"),
  dock = $("#swipe");
let anim = 0;
function inspect() {
  let old = ratio > 0.664;
  let note = $("#inspection");
  note.textContent = old ? "Base  ·  " + original() : "Head  ·  " + labels[key];
  note.classList.add("seen");
  hero.classList.toggle("past", old);
  hero.classList.toggle("future", !old);
}
function position(v: number) {
  ratio = v / 100;
  slider.value = String(v);
  dock.style.setProperty("--cut", v + "%");
  slider.setAttribute(
    "aria-valuetext",
    Math.round(v) + "% before, " + Math.round(100 - v) + "% after"
  );
  scene.draw();
  if ($("#inspection").classList.contains("seen")) inspect();
}
slider.oninput = () => {
  cancelAnimationFrame(anim);
  position(+slider.value);
  inspect();
};
function sweep(end: number, start: number) {
  inspect();
  cancelAnimationFrame(anim);
  const from = 100 * ratio;
  function move(now: number) {
    let j = paused ? 1 : min(1, (now - start) / 520);
    position(from + (end - from) * (1 - (1 - j) ** 3));
    if (j < 1) anim = requestAnimationFrame(move);
  }
  anim = requestAnimationFrame(move);
}
$("#base").onclick = (event) => sweep(98, event.timeStamp);
$("#head").onclick = (event) => sweep(2, event.timeStamp);
let key: Key = "onlyif";
const keys: readonly (readonly Key[])[] = groups;
const cmd = "run",
  full = "proofseam witness base.lean head.lean --gate --json";
const names = ["Implication", "Bounds", "Progress"];
const original = () => labels[keys[chapter][0]];
let lab: { send: (msg: { kind: "rules"; index: number }) => void };
const scrollToView = (selector: string) =>
  requestAnimationFrame(() =>
    $(selector).scrollIntoView({ behavior: paused ? "instant" : "smooth" })
  );
function sync() {
  const k = required(
    Option.getOrUndefined(
      Arr.findFirst(
        keys.flat(),
        (name) => name === $("#lab-root [data-key]").dataset.key
      )
    )
  );
  const chapterIndex = Arr.findFirstIndex(keys, (group) => group.includes(k));
  if (Option.isNone(chapterIndex)) return;
  const i = chapterIndex.value;
  const changed = i !== chapter;
  const ruleChanged = k !== key;
  chapter = i;
  key = k;
  if (changed) {
    cancelAnimationFrame(anim);
    position(55);
    $("#inspection").classList.remove("seen");
    hero.classList.remove("past", "future");
    log.replaceChildren();
  }
  refresh();
  if (changed) {
    void scene.build();
    scene.echo();
    scene.waves();
    animate($("#case section"), 6, 240, 0.45);
    animate($("#decision"), 5, 220, 0.5);
    animate($("#reason"), 4, 220, 0.5);
  } else if (ruleChanged) {
    animate($("#explain"), 4, 190, 0.5);
    animate($("#code"), 4, 210, 0.55);
    animate($("#decision"), 4, 200, 0.55);
    animate($("#reason"), 3, 200, 0.55);
  }
  run(cmd);
}
function refresh() {
  let r = records[key],
    v = decode(r.stdout),
    base = original(),
    same = base === labels[key];
  fixed = same || key === "limit2";
  $("#base b").textContent = base;
  $("#after").textContent = labels[key];
  $("#after").style.color = fixed
    ? "var(--color-original)"
    : "var(--color-revised)";
  $("#lean p").textContent = [
    "In this file, both a b computes a && b, so the two sides always agree. Lean accepts either implication.",
    "The slider tests possible outputs. The actual function never returns 8, so Lean accepts all three bounds.",
    "The implementation adds one. Each statement holds for this function, but only equality specifies the exact step.",
  ][chapter];
  let parts = Str.split(r.base, "\n"),
    diff = $("#code");
  diff.textContent = Arr.join(Arr.take(parts, 3), "\n") + "\n";
  for (let [pre, s] of same
    ? [["  ", r.head]]
    : [
        ["− ", r.base],
        ["+ ", r.head],
      ]) {
    let el = document.createElement("span");
    el.textContent = pre + Str.trim(Str.split(s, "\n")[3]);
    diff.append(el);
  }
  diff.append(Str.trimEnd(Arr.join(Arr.drop(parts, 4), "\n")));
  let decision = "The statements match.";
  if (key === "step2") decision = "The stronger rule passes.";
  if (key === "limit2") decision = "Same bound, new notation.";
  $("#decision").textContent = v.blocking
    ? "The gate blocks this change."
    : decision;
  $("#reason").textContent = {
    base: "The statements match.",
    limit0: "The statements match.",
    step0: "The statements match.",
    onlyif: "The revision drops Q → P.",
    if: "The revision drops P → Q.",
    limit1: "The revised bound allows 8. The original excludes it.",
    limit2: "On Nat, y < 8 and y ≤ 7 describe exactly the same set.",
    step1: "The new rule lets the function return its input.",
    step2:
      "Adding exactly one is progress. Progress alone allows larger jumps.",
  }[key];
  $("#status").textContent = names[chapter] + " · replay";
  $("#raw").textContent = pretty(r.stdout);
  source.splice(
    0,
    source.length,
    ...Arr.filter(Str.split(Str.trim(r.head), "\n"), (line) => line.length > 0),
    "proofseam witness base.lean head.lean"
  );
  scene.draw();
  scene.echo();
  if ($("#inspection").classList.contains("seen")) inspect();
}
function choose(k: Key) {
  lab.send({ kind: "rules", index: keys[chapter].indexOf(k) });
}
function run(s: string) {
  s = Str.trim(s);
  if (!s) return;
  hist.push(s);
  pos = hist.length;
  line.value = "";
  if (s === "clear") {
    log.replaceChildren();
    return;
  }
  print("❯ " + (s === cmd ? full : s), transcript.command);
  let r = records[key],
    v = decode(r.stdout);
  if (s === cmd || s === full) {
    print(
      v.verdict + " · exit " + r.code,
      v.blocking ? transcript.blocked : transcript.allowed
    );
    print(
      "rule   " +
        original() +
        "  ⟶  " +
        labels[key] +
        "\n" +
        (v.findings[0]?.detail || "No findings."),
      transcript.note
    );
  } else if (s === "json") print(pretty(r.stdout));
  else if (s === "cat head.lean" || s === "cat base.lean")
    print(s === "cat head.lean" ? r.head : r.base);
  else if (s === "help")
    print(
      "run   replay the gate\njson  show recorded output\ncat base.lean | cat head.lean\nuse base | use second | use third\nclear"
    );
  else if (/^use (base|second|third)$/.test(s))
    choose(keys[chapter][["base", "second", "third"].indexOf(Str.slice(s, 4))]);
  else print("Unknown replay command. Type help.", transcript.blocked);
  screenBox.scrollTop = screenBox.scrollHeight;
}
$("#prompt").onsubmit = (e) => {
  e.preventDefault();
  run(line.value);
  line.focus({ preventScroll: true });
};
$("#suggest").onclick = (e) => {
  if (e.target instanceof HTMLButtonElement) run(e.target.textContent);
};
$("#clear").onclick = () => run("clear");
line.onkeydown = (e) => {
  if (["ArrowUp", "ArrowDown"].includes(e.key)) {
    e.preventDefault();
    pos = min(hist.length, max(0, pos + (e.key === "ArrowUp" ? -1 : 1)));
    line.value = hist[pos] || "";
  }
  if (e.key === "Tab" && !e.shiftKey && line.value) {
    let s = Option.getOrUndefined(
      Arr.findFirst(
        [
          "run",
          "json",
          "cat head.lean",
          "cat base.lean",
          "use base",
          "use second",
          "use third",
          "help",
          "clear",
        ],
        (s) => Str.startsWith(line.value)(s) && s !== line.value
      )
    );
    if (s) {
      e.preventDefault();
      line.value = s;
    }
  }
};
$("#download").onclick = () => {
  let a = document.createElement("a");
  a.href = URL.createObjectURL(
    new Blob(
      [Schema.encodeSync(Schema.fromJsonString(Schema.Unknown))(records[key])],
      {
        type: "application/json",
      }
    )
  );
  a.download = key + "-recording.json";
  a.click();
  Effect.runFork(
    Effect.delay(
      Effect.sync(() => URL.revokeObjectURL(a.href)),
      1000
    )
  );
};
const copyFallback = $<HTMLDialogElement>("#copy-dialog");
for (const id of ["copy-first", "copy"]) {
  bindCopy({
    button: $(`#${id}`),
    status: $(`#${id}-status`),
    text: () => promptText,
    dialog: copyFallback,
  });
}
let last = 0,
  resizeFrame = 0,
  heroSize = "";
const measureHero = () => `${hero.clientWidth} ${hero.clientHeight}`;
function motion() {
  $("#pause").textContent = paused ? "▷" : "Ⅱ";
  $("#pause").setAttribute(
    "aria-label",
    paused ? "Play motion" : "Pause motion"
  );
}
$("#pause").onclick = () => {
  paused = !paused;
  motion();
  refresh();
};
reduce.onchange = () => {
  paused = reduce.matches;
  motion();
  refresh();
};
hero.onpointermove = (e) => {
  if (e.pointerType !== "touch") {
    scene.setAim(
      (2 * e.clientX) / hero.clientWidth - 1,
      (2 * (e.clientY - hero.getBoundingClientRect().top)) / hero.clientHeight -
        1
    );
  }
};
hero.onpointerleave = () => scene.setAim(0, 0);
function frame(now: number) {
  if (!paused && !document.hidden && now - last > 45) {
    const dt = (now - last) / 1000;
    last = now;
    scene.step(dt);
  }
  requestAnimationFrame(frame);
}
window.addEventListener("resize", () => {
  cancelAnimationFrame(resizeFrame);
  resizeFrame = requestAnimationFrame(() => {
    const size = measureHero();
    if (size === heroSize) return;
    heroSize = size;
    void scene.build();
    scene.deep();
  });
});
heroSize = measureHero();
refresh();
position(55);
motion();
run(cmd);
booted = true;
bindDisclosureMotion({ elements: all("details"), isDisabled: motionDisabled });
bindRowFeedback({
  root: $("#lab-root"),
  getExplain: () => $("#explain"),
  isDisabled: motionDisabled,
});
registerWebMcpTools(keys);
Effect.runFork(
  Effect.yieldNow.pipe(
    Effect.andThen(Effect.promise(() => scene.build())),
    Effect.tap(() => Effect.sync(() => requestAnimationFrame(frame)))
  )
);
Effect.runFork(
  Effect.promise(() => document.fonts.ready).pipe(
    Effect.tap(() => Effect.sync(scene.deep))
  )
);
Effect.runFork(
  Effect.scoped(
    Effect.gen(function* () {
      const state = yield* Schema.decodeEffect(
        Schema.fromJsonString(Schema.Record(Schema.String, Schema.Unknown))
      )(required($("#state").textContent));
      const root = yield* HtmlHydrate.hydrateEffect(
        LabView.component,
        {},
        $("#lab-root"),
        state,
        {
          onEmit: (msg) =>
            scrollToView(msg.kind === "find" ? "#check" : "#case"),
        }
      );
      lab = root;
      yield* root.adopted;
      const changes = new MutationObserver(sync);
      changes.observe($("#lab-root [data-key]"), {
        attributes: true,
        attributeFilter: ["data-key"],
      });
      bindArrowKeys($("#chapters"));
      return yield* Effect.never;
    })
  )
);
if (import.meta.env.DEV && location.search === "?sheet=review") {
  const { review } = await import("./review-canvas.ts");
  review();
}
