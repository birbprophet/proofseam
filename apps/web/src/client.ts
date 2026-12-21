import { Effect, Schema } from "effect";
import * as Arr from "effect/Array";
import * as Option from "effect/Option";
import * as Str from "effect/String";
import { HtmlHydrate } from "effect/ui/html";

import promptText from "./agent.txt?raw";
import { LabView, groups, labels } from "./lab.ts";
import { bindDisclosureMotion, bindRowFeedback, nudge } from "./motion.ts";
import records from "./records.json" with { type: "json" };
import { registerWebMcpTools } from "./webmcp.ts";

function required<T>(value: T | null | undefined): T {
  if (value === null || value === undefined)
    throw new Error("Missing page element");
  return value;
}
function $<T extends HTMLElement = HTMLElement>(s: string) {
  return required(document.querySelector<T>(s));
}
type Plane = CanvasRenderingContext2D & {
  buf?: ImageData;
  pixels?: Uint32Array;
};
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
const cv = $<HTMLCanvasElement>("canvas"),
  g = required(cv.getContext("2d")),
  hero = $("header"),
  { sin, cos, max, min, abs, floor, exp, pow } = Math;
let warm: Plane[] = [],
  W: number,
  H: number,
  P: number,
  shore: number,
  sky: Plane | undefined,
  ridges: Plane[] = [],
  front: Plane | undefined,
  buildSeq = 0,
  moonX: number,
  moonY: number,
  moonR: number,
  seed = 5,
  t = 0,
  X = 0,
  Y = 0,
  aimX = 0,
  aimY = 0,
  stars: number[][] = [],
  spark: [number, number, number, string, number][] = [],
  shift = 0;
function rand() {
  return (seed = (Math.imul(1664525, seed) + 1013904223) >>> 0) / 4294967296;
}
let field = Float32Array.from({ length: 65536 }, () => rand() - 0.5);
function n(x: number, y = 0) {
  let a = floor(x),
    b = floor(y),
    p = (a + b * 251) & 65535,
    u = x - a,
    v = y - b;
  u *= u * (3 - 2 * u);
  v *= v * (3 - 2 * v);
  return (
    (1 - v) * ((1 - u) * field[p] + u * field[(p + 1) & 65535]) +
    v * ((1 - u) * field[(p + 251) & 65535] + u * field[(p + 252) & 65535])
  );
}
function fb(x: number, y = 0) {
  return (
    n(x, y) +
    0.48 * n(x * 2.17, y * 2) +
    0.26 * n(x * 4.56, y * 4) +
    0.12 * n(x * 9.3, y * 9) +
    0.07 * n(x * 20, y * 20) +
    0.04 * n(x * 41, y * 41)
  );
}
const ink = [
    "#04091a",
    "#070e24",
    "#0b1735",
    "#10214b",
    "#152e66",
    "#1c418b",
    "#2859b0",
    "#3976d4",
    "#5895f2",
    "#83b9ff",
    "#b3dcff",
    "#ddf4ff",
    "#f6fcff",
  ],
  bayer = [0, 8, 2, 10, 12, 4, 14, 6, 3, 11, 1, 9, 15, 7, 13, 5];
function layer() {
  let c = document.createElement("canvas");
  c.width = W + 48;
  c.height = H + 48;
  let a = required(c.getContext("2d"));
  a.translate(24, 24);
  return a;
}
const pixel = Arr.map(ink, (h) => {
  let c = parseInt(Str.slice(h, 1), 16);
  return (0xff000000 | ((c & 255) << 16) | (c & 65280) | (c >> 16)) >>> 0;
});
function start(a: Plane) {
  a.buf = a.createImageData(W + 48, H + 48);
  a.pixels = new Uint32Array(a.buf.data.buffer);
}
function finish(a: Plane) {
  a.putImageData(required(a.buf), 0, 0);
  delete a.buf;
  delete a.pixels;
}
function dot(a: Plane, x: number, y: number, z: number) {
  required(a.pixels)[(y + 24) * (W + 48) + x + 24] =
    pixel[
      max(
        0,
        min(
          12,
          floor(
            z +
              (bayer[(x & 3) + (y & 3) * 4] / 16 - 0.45) * 1.35 +
              rand() * 0.22
          )
        )
      )
    ];
}
const yieldTask = () => Effect.runPromise(Effect.yieldNow);
async function build() {
  const token = ++buildSeq;
  seed = 73 + chapter * 13;
  stars = [];
  spark = [];
  const narrow = hero.clientWidth < 660;
  P = max(narrow ? 1.8 : 1.38, hero.clientWidth / 875);
  W = cv.width = Math.round(hero.clientWidth / P);
  H = cv.height = Math.round(hero.clientHeight / P);
  shore = floor(H * 0.692);
  moonX = floor(W * 0.5);
  moonY = shore - floor(H * 0.145);
  moonR = floor(min(W, H) * 0.071);
  const nextSky = layer();
  start(nextSky);
  const nextRidges: Plane[] = [];
  const nextFront = layer();
  const nextWarm: Plane[] = [];
  const rowChunk = narrow ? 36 : 48;
  for (let y = -24; y <= shore + 24; y++) {
    for (let x = -24; x < W + 24; x++) {
      let u = x / W,
        v = y / H,
        d = Math.hypot(x - moonX, y - moonY) / moonR;
      let f = fb(4 * u + v * 1.4, v * 6),
        mist = max(0, f + 0.27) * exp(-pow((v - 0.45 + 0.53 * u) / 0.128, 2));
      let z =
        0.8 +
        6.4 * pow(max(0, (v / shore) * H), 3.8) +
        mist * 2.1 +
        2.6 * exp(-d * d * 0.19) +
        f * 0.32;
      dot(nextSky, x, y, z);
      if (rand() < 0.00135 && d > 1.13) stars.push([x, y, rand() * 6, rand()]);
    }
    if ((y + 24) % rowChunk === rowChunk - 1) {
      await yieldTask();
      if (token !== buildSeq) return;
    }
  }
  finish(nextSky);
  nextSky.font = "9px monospace";
  for (let row = 0; row < 11; row++) {
    let line = source[row % source.length],
      y = H * (0.018 + row * 0.034);
    nextSky.fillStyle = ink[8];
    nextSky.globalAlpha = 0.055 + rand() * 0.065;
    nextSky.fillText(line, -rand() * 96 - 72, y);
    nextSky.fillText(
      source[(row + 2) % source.length],
      W - 120 * rand(),
      y + 16
    );
  }
  nextSky.globalAlpha = 1;
  nextSky.fillStyle = ink[12];
  nextSky.beginPath();
  nextSky.arc(moonX, moonY, moonR, 0, Math.PI * 2);
  nextSky.fill();
  await yieldTask();
  if (token !== buildSeq) return;
  for (let l = 0; l < 4; l++) {
    let a = layer();
    start(a);
    nextRidges.push(a);
    let trees: [number, number, number][] = [];
    for (let x = -24; x < W + 24; x++) {
      let u = x / W,
        e = abs(u - moonX / W),
        s = l * 13 + 6;
      let k = fb(u * 5 + s + chapter * 5, s) * 0.15 + fb(u * 25, s) * 0.038;
      let peak =
        0.18 * exp(-pow((u - [0.155, 0.861, 0.018, 0.99][l]) / 0.096, 2));
      let v =
        shore / H -
        0.018 +
        0.045 * l -
        (narrow ? 0.24 : 0.43) * e +
        (k - peak) * min(1, e * 4.8);

      if (narrow) v = max(v, 0.416 + 0.42 * k);
      v = max(v, shore / H - 0.018 - e * 0.89 + k * 0.34);
      let top = floor(H * v);
      for (let y = top; y <= shore + 12; y++) {
        let h = (y - top) / H,
          j = (x + (x < moonX ? -0.63 : 0.63) * y) / W;
        let creases = fb(j * 19 + l, (y / H) * 5),
          fine = fb(j * 70, (y / H) * 12);
        let shade =
          6.85 - l * 1.68 + creases * 2.7 + fine * 0.68 + min(1.15, h * 5);
        if (l < 2 && creases + 0.5 * fine > h * 3 + 0.02) shade += 2.35;
        dot(a, x, y, shade);
        if (x % 5 === 0 && y % 7 === 0 && rand() < 0.7)
          spark.push([l, x, y, creases > 0 ? "/" : "\\", rand() * 6]);
      }
      if (l === 3 && top < shore) {
        let h = floor(rand() ** 3 * H * 0.034);
        trees.push([x, top + 2, h]);
      }
      if ((x + 24) % 90 === 89) {
        await yieldTask();
        if (token !== buildSeq) return;
      }
    }
    finish(a);
    for (let tree of trees) pine(a, ...tree, 1);
    await yieldTask();
    if (token !== buildSeq) return;
  }
  for (let x = -24; x < W + 24; x++) {
    let u = x / W,
      e = abs(u - 0.5),
      v = 1.045 - 0.275 * pow(e * 2, 3.3) + 0.05 * fb(u * 8, 10);
    let y = floor(v * H);
    nextFront.fillStyle = ink[0];
    nextFront.fillRect(x, y, 1, H + 24 - y);
    if (rand() < 0.46)
      pine(
        nextFront,
        x,
        y + 1,
        floor((0.014 + rand() ** 4 * 0.29 * pow(e * 2, 3)) * H),
        0
      );
  }
  if (chapter === 0)
    tower(
      nextRidges[3],
      floor(0.664 * W),
      shore + 1,
      Math.floor(min(W, H) * 0.155)
    );
  if (chapter === 1) {
    let a = nextRidges[3],
      x = floor(0.67 * W);
    for (let i = -35; i <= 35; i++) {
      let y = shore - floor(8 + 6 * cos(i / 13));
      a.fillStyle = ink[0];
      a.fillRect(x + i, y, 1, 20);
      if (rand() < 0.36) pine(a, x + i, y + 1, 6 + floor(rand() * 22), 0);
    }
  }
  if (chapter === 2) {
    let a = nextRidges[3],
      x = floor(0.66 * W);
    for (let i = 0; i < 6; i++) {
      a.fillStyle = ink[0];
      a.fillRect(x + i * 8, shore - 5 - i * 6, 9, 10 + i * 6);
      a.fillStyle = ink[10];
      a.fillRect(x + i * 8 + 2, shore - 3 - i * 6, 3, 2);
    }
  }
  for (const plane of [nextSky, ...nextRidges, nextFront]) {
    nextWarm.push(recolor(plane));
    await yieldTask();
    if (token !== buildSeq) return;
  }
  sky = nextSky;
  ridges = nextRidges;
  front = nextFront;
  warm = nextWarm;
  deep();
  draw();
}
function pine(a: Plane, x: number, y: number, h: number, c: number) {
  a.fillStyle = ink[c];
  a.fillRect(x, y - h, 1, h);
  for (let i = 2; i < h; i++) {
    let w = floor((0.04 + rand() * 0.15) * i);
    a.fillRect(x - w, y - h + i, w * 2 + 1, 1);
  }
}

const sunset = [
  "#070b19",
  "#0c1229",
  "#141d3c",
  "#333159",
  "#68456a",
  "#b56068",
  "#ec806c",
  "#ffa877",
  "#ffba80",
  "#ffcf98",
  "#ffe1ae",
  "#ffefc5",
  "#fff8dd",
];
const green = [
  "#061421",
  "#081d2d",
  "#103144",
  "#0d4659",
  "#0a626a",
  "#18817f",
  "#3cb593",
  "#6ad7a0",
  "#b0e4a1",
  "#e6efaf",
  "#fff1be",
  "#fff5d0",
  "#fff8df",
];
const pink = [
  "#100f23",
  "#241835",
  "#3d244f",
  "#542764",
  "#773c84",
  "#b15394",
  "#dc7195",
  "#ef91ac",
  "#ffadba",
  "#ffd3bb",
  "#ffe0c0",
  "#fff1dc",
  "#fffce4",
];
function recolor(a: Plane) {
  let c = layer(),
    w = a.canvas.width,
    h = a.canvas.height,
    im = a.getImageData(0, 0, w, h),
    d = im.data;
  let colors = Arr.map([sunset, green, pink][chapter], (x) =>
      parseInt(Str.slice(x, 1), 16)
    ),
    idx = new Uint8Array(256);
  Arr.forEach(ink, (v, i) => (idx[parseInt(Str.slice(v, 1, 3), 16)] = i));
  for (let i = 0; i < d.length; i += 4) {
    if (d[i + 3] === 0) continue;
    let v = colors[idx[d[i]]];
    d[i] = v >> 16;
    d[i + 1] = (v >> 8) & 255;
    d[i + 2] = v & 255;
  }
  c.putImageData(im, 0, 0);
  return c;
}
function tower(a: Plane, x: number, y: number, h: number) {
  let u = max(1, h / 48);
  function block(l: number, b: number, w: number, r: number, i = 0) {
    a.fillStyle = ink[i];
    a.fillRect(
      floor(x + l * u),
      floor(y - b * u),
      Math.ceil(w * u),
      Math.ceil(r * u)
    );
  }
  for (let i = -22; i < 23; i++)
    block(i, 5 - abs(i) * 0.19 + rand() * 1.4, 1, 8);
  for (let j = 0; j < 31; j++) {
    let q = 7 - j * 0.13;
    block(-q, j, 1.4, 1.2);
    block(q, j, 1.4, 1.2);
    block((((j % 14) / 14) * 2 - 1) * q, j, 1, 1);
    block(-(((j % 14) / 14) * 2 - 1) * q, j, 1, 1);
  }
  block(-10, 32, 21, 2);
  block(-7, 40, 15, 9);
  block(-6, 38, 12, 5, 9);
  block(-2, 38, 1, 5);
  block(3, 38, 1, 5);
  for (let j = 0; j < 5; j++) block(-10 + 2 * j, 40 + j, 21 - 4 * j, 1.3);
  block(1, 52, 1, 9);
  block(2, 52, 5, 2, 8);
}
function draw() {
  if (
    sky === undefined ||
    ridges.length < 4 ||
    front === undefined ||
    warm.length < 6
  )
    return;
  const currentSky = sky;
  const currentFront = front;
  let dx = Math.round(X * 5),
    dy = Math.round(Y * 3),
    split = Math.round(W * ratio);
  function plane(a: Plane, i: number, x: number, y: number) {
    g.drawImage(a.canvas, x, y);
    if (!fixed && split < W) {
      let sx = split - x;
      g.drawImage(
        warm[i].canvas,
        sx,
        0,
        W - split,
        H + 48,
        split,
        y,
        W - split,
        H + 48
      );
    }
  }
  plane(currentSky, 0, -24 - dx, -24 - dy + shift);
  g.fillStyle = ink[11];
  g.font = "8px monospace";
  for (let [x, y, a, r] of stars) {
    g.globalAlpha = 0.53 + 0.39 * sin(t + a);
    if (r > 0.86) g.fillText("+", x - dx, y - dy + shift);
    else g.fillRect(x - dx, y - dy + shift, 1, 1);
  }
  g.globalAlpha = 1;
  g.save();
  g.font = "bold 8px monospace";
  for (let row = 0; row < 10; row++) {
    let at = (row % 2 !== 0 ? 0.68 : 0.01) * W,
      y = row * H * 0.037 + H * 0.025;
    let str = source[row % source.length];
    for (let j = 0; j < str.length; j++) {
      let x = at + j * 5 + 7 * sin(t * 0.3 + row);
      let q = Math.hypot(x - ((X + 1) * W) / 2, y - ((Y + 1) * H) / 2);
      g.globalAlpha = 0.38 * max(0, 1 - q / 98) * min(1, abs(x / W - 0.5) * 2);
      g.fillText(str[j], x, y);
    }
  }
  g.restore();
  for (let i = 0; i < 4; i++) {
    let xx = Math.round(X * (i * 3 - 2)),
      yy = Math.round(Y * i + shift * (0.7 - i * 0.21));
    plane(ridges[i], i + 1, xx - 24, yy - 24);
    g.fillStyle = ink[10];
    for (let [l, x, y, c, a] of spark)
      if (l === i) {
        g.globalAlpha =
          0.56 * max(0, sin(a * 0.3 + x * 0.022 - t * 1.3 + y * 0.038));
        if (g.globalAlpha > 0.05)
          g.fillText(
            source[l][floor(x / 5) % source[l].length] || c,
            x + xx,
            y + yy
          );
      }
    g.globalAlpha = 1;
  }
  g.fillStyle = ink[2];
  g.fillRect(0, shore, W, H - shore);
  for (let y = shore; y < H; y++) {
    let j = y - shore,
      src = max(0, shore - 1 - floor(j * 0.89)),
      r = floor(
        (1 + j * 0.065) * (n(y * 0.82, t * 0.63) + sin(j * 0.6 + t) * 0.3)
      );
    g.globalAlpha = 0.74 - (0.34 * j) / (H - shore);
    g.drawImage(cv, 0, src, W, 1, r, y, W, 1);
  }
  g.font = "bold 8px monospace";
  for (let i = 0; i < W * 1.32; i++) {
    let x = (i * 173.7) % W,
      j = (i * 39.11) % (H - shore),
      v = sin(x * 0.048 + j * 0.19 + t * 1.75 + i * 0.1),
      bright = abs(x - moonX) < moonR * (1 + j / H) + 8;
    g.globalAlpha = 0.12 + 0.49 * max(0, v);
    g.fillStyle = bright ? ink[12] : ink[8];
    const mark = i % 3 === 0 ? "·" : "−";
    g.fillText(v > 0.72 ? "=" : mark, x, shore + j);
  }
  g.globalAlpha = 1;
  g.font = "bold 9px monospace";
  for (let row = 0; row < 8; row++) {
    let v = shore + row * 11 + 9,
      str = source[(row + 1) % source.length];
    for (let x = 0; x < W; x += 6) {
      let a = sin(t * 0.96 + x * 0.028 + row * 0.7),
        r = sin(row * 14 + t * 1.3 + x * 0.036);
      g.fillStyle = x < split || fixed ? ink[10] : sunset[10];
      g.globalAlpha = 0.12 + 0.34 * max(0, a);
      g.fillText(str[floor(x / 6) % str.length], x + 3 * r, v + 1.6 * a);
    }
  }
  g.globalAlpha = 1;
  plane(currentFront, 5, Math.round(X * 13) - 24, Math.round(Y * 6) - 24);
}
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
  d.textContent = s;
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
  draw();
  if ($("#inspection").classList.contains("seen")) inspect();
}
slider.oninput = () => {
  cancelAnimationFrame(anim);
  position(+slider.value);
  inspect();
};
function sweep(end: number) {
  inspect();
  cancelAnimationFrame(anim);
  const start = performance.now(),
    from = 100 * ratio;
  function move(now: number) {
    let j = paused ? 1 : min(1, (now - start) / 520);
    position(from + (end - from) * (1 - (1 - j) ** 3));
    if (j < 1) anim = requestAnimationFrame(move);
  }
  anim = requestAnimationFrame(move);
}
$("#base").onclick = () => sweep(98);
$("#head").onclick = () => sweep(2);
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
    void build();
    echo();
    waves();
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
    "The table lets P and Q vary independently. Here, both a b computes a && b, so the two sides always agree. Lean accepts either implication.",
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
  if (key === "limit2") decision = "Different notation, same bound.";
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
    limit2:
      "For natural numbers, y < 8 and y ≤ 7 describe exactly the same set.",
    step1: "The new rule lets the function return its input.",
    step2:
      "Adding exactly one guarantees progress. Progress alone allows larger jumps.",
  }[key];
  $("#status").textContent = names[chapter] + " · replay";
  $("#raw").textContent = pretty(r.stdout);
  source.splice(
    0,
    source.length,
    ...Arr.filter(Str.split(Str.trim(r.head), "\n"), (line) => line.length > 0),
    "proofseam witness base.lean head.lean"
  );
  draw();
  echo();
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
  print("❯ " + (s === cmd ? full : s), "text-ink mt-3.5 first:mt-0");
  let r = records[key],
    v = decode(r.stdout);
  if (s === cmd || s === full) {
    print(
      v.verdict + " · exit " + r.code,
      r.code !== 0 ? "text-revised" : "text-pass"
    );
    print(
      "rule   " +
        original() +
        "  ⟶  " +
        labels[key] +
        "\n" +
        (v.findings[0]?.detail || "No findings."),
      "text-ink-muted"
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
  else print("Unknown replay command. Type help.", "text-revised");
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
let copyVersion = 0;
$("#copy").onclick = () => {
  Effect.runFork(
    Effect.tryPromise(() => navigator.clipboard.writeText(promptText)).pipe(
      Effect.match({
        onSuccess: () => {
          const copyBtn = $("#copy");
          copyBtn.classList.add("copied");
          $("#copy span").textContent = "Prompt copied";
          const version = ++copyVersion;
          Effect.runFork(
            Effect.delay(
              Effect.sync(() => {
                if (version === copyVersion) {
                  copyBtn.classList.remove("copied");
                  $("#copy span").textContent = "Copy agent prompt";
                }
              }),
              1900
            )
          );
        },
        onFailure: () => {
          $<HTMLTextAreaElement>("textarea").value = promptText;
          $<HTMLDialogElement>("dialog").showModal();
          $<HTMLTextAreaElement>("textarea").select();
        },
      })
    )
  );
};
const river = $<HTMLCanvasElement>("#river"),
  rg = required(river.getContext("2d")),
  lake = $<HTMLCanvasElement>("#echo"),
  eg = required(lake.getContext("2d"));
function deep() {
  if (W === 0 || H === 0) return;
  river.width = river.clientWidth;
  river.height = river.clientHeight;
  lake.width = W;
  lake.height = Math.round(H * 0.31);
  waves();
  echo();
}
function echo() {
  if (
    cv.width === 0 ||
    cv.height === 0 ||
    lake.width === 0 ||
    lake.height === 0
  )
    return;
  eg.globalAlpha = 0.4;
  eg.clearRect(0, 0, lake.width, lake.height);
  eg.drawImage(cv, 0, shore, W, H - shore, 0, 0, lake.width, lake.height);
}
function waves() {
  let w = river.width,
    h = river.height;
  rg.clearRect(0, 0, w, h);
  rg.font = "11px monospace";
  for (let j = -10; j <= 10; j++) {
    let s = source[(j + 10) % 4];
    for (let i = 0; i < w; i += 7) {
      let k = i / w,
        phase = k * 6.28 + t * 0.36 + j * 0.036;
      let z =
        h *
        (0.5 +
          0.17 * sin(phase) +
          0.1 * cos(phase * 1.5) +
          j * (0.019 + 0.012 * sin(k * 11 + t * 0.48)));
      let bright = (1 + cos(phase * 1.5 + j * 0.47)) * 0.5;
      rg.globalAlpha = (0.14 + 0.75 * bright) * (1 - abs(j) / 12);
      rg.fillStyle = ink[7 + floor(4 * bright)];
      let glyph = "−";
      if (sin(phase) > 0.4) glyph = "╱";
      if (sin(phase) < -0.4) glyph = "╲";
      rg.fillText(j % 4 === 0 ? s[floor(i / 7) % s.length] : glyph, i, z);
    }
  }
}
let last = 0,
  resizeFrame = 0;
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
    aimX = (2 * e.clientX) / hero.clientWidth - 1;
    aimY =
      (2 * (e.clientY - hero.getBoundingClientRect().top)) / hero.clientHeight -
      1;
  }
};
hero.onpointerleave = () => (aimX = aimY = 0);
function frame(now: number) {
  if (!paused && !document.hidden && now - last > 45) {
    let r = hero.getBoundingClientRect(),
      v = river.getBoundingClientRect();
    t += min(0.09, (now - last) / 1000);
    last = now;
    X += (aimX - X) * 0.17;
    Y += (aimY - Y) * 0.17;
    shift = Math.round(min(18, 18 * max(0, -r.top / r.height)));
    let bottom = lake.getBoundingClientRect();
    if (bottom.top < innerHeight && bottom.bottom > 0) {
      draw();
      echo();
    }
    if (r.bottom > 0) draw();
    if (v.top < innerHeight && v.bottom > 0) waves();
  }
  requestAnimationFrame(frame);
}
window.addEventListener("resize", () => {
  cancelAnimationFrame(resizeFrame);
  resizeFrame = requestAnimationFrame(() => {
    void build();
    deep();
  });
});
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
    Effect.andThen(Effect.promise(() => build())),
    Effect.tap(() => Effect.sync(() => requestAnimationFrame(frame)))
  )
);
Effect.runFork(
  Effect.promise(() => document.fonts.ready).pipe(
    Effect.tap(() => Effect.sync(deep))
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
      $("#chapters").onkeydown = (e) => {
        if (["ArrowLeft", "ArrowRight"].includes(e.key)) {
          e.preventDefault();
          let i = (chapter + (e.key === "ArrowRight" ? 1 : 2)) % 3;
          all("#chapters button")[i].click();
          all("#chapters button")[i].focus();
        }
      };
      return yield* Effect.never;
    })
  )
);
if (import.meta.env.DEV && location.search === "?sheet=review") {
  const { review } = await import("./review-canvas.ts");
  review();
}
