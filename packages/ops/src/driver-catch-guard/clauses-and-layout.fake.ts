import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { it } from "../../../core/src/split-suite.fake.ts";
import { isClosed, NAMES, PRELUDE } from "./fixtures.fake.ts";

const HOSTS = {
  where: (clauses: ReadonlyArray<string>) =>
    `def y := f where\n  ${Arr.join(clauses, "\n  ")}`,
  recursive: (clauses: ReadonlyArray<string>) =>
    `def y := do\n  let rec ${Arr.join(clauses, ", ")}\n  a`,
  recursiveInGroup: (clauses: ReadonlyArray<string>) =>
    `def y := (let rec ${Arr.join(clauses, ", ")}; a)`,
  record: (clauses: ReadonlyArray<string>) =>
    `def y := { ${Arr.join(clauses, ", ")} }`,
  recordLines: (clauses: ReadonlyArray<string>) =>
    `def y := {\n  ${Arr.join(clauses, "\n  ")}\n}`,
  update: (clauses: ReadonlyArray<string>) =>
    `def y := { s with ${Arr.join(clauses, ", ")} }`,
  updateLines: (clauses: ReadonlyArray<string>) =>
    `def y := { s with\n  ${Arr.join(clauses, "\n  ")}\n}`,
  defaults: (clauses: ReadonlyArray<string>) =>
    `structure S where\n  ${Arr.join(clauses, "\n  ")}`,
};

const DEFAULTS = ["one : F := a", "two : F := b"];
const PLAIN_HOSTS: ReadonlyArray<keyof typeof HOSTS> = [
  "record",
  "recordLines",
  "update",
  "updateLines",
  "defaults",
];

const HEADERS = {
  bare: (name: string) => `g ${name}`,
  bareFirst: (name: string) => `g ${name} (s)`,
  bareLast: (name: string) => `g (s) ${name}`,
  round: (name: string) => `g (${name})`,
  curly: (name: string) => `g {${name}}`,
  square: (name: string) => `g [${name}]`,
  strict: (name: string) => `g ⦃${name}⦄`,
  tuple: (name: string) => `g (a, ${name})`,
  angle: (name: string) => `g ⟨a, ${name}⟩`,
  typed: (name: string) => `g (${name} : F) : F`,
  result: (name: string) => `g (${name}) (act : IO Unit) : IO Unit`,
  lines: (name: string) => `g\n      (${name})\n      (act : F)\n      : F`,
  wrapped: (name: string) => `g ${name}\n      x`,
  level: (name: string) => `g\n  ${name}\n  x : F`,
  levelGroup: (name: string) => `g\n  (${name})\n  x : F`,
  deeper: (name: string) => `g\n        ${name}\n      x`,
  branching: (name: string) => `g (${name}) : if c then A else B`,
  letting: (name: string) => `g (${name}) : let c := d; A`,
  matching: (name: string) => `g (${name}) : match a, b with | _, _ => A`,
  mapping: (name: string) => `g ${name} : h fun a => A`,
  nestedDo: (name: string) =>
    `g (${name}) : if true then Id.run do pure (Out ${name}) else B`,
  nestedThen: (name: string) => `g (${name}) : if Id.run do pure true then B`,
  nestedMatch: (name: string) =>
    `g (${name}) : match Id.run do pure a with | _ => B`,
  nestedTry: (name: string) =>
    `g (${name}) : if c then Id.run do try p catch e => throw e else B`,
  nestedIf: (name: string) =>
    `g (${name}) : if c then Id.run do if d then p else B`,
  nestedLet: (name: string) =>
    `g (${name}) : if c then Id.run do let z := p; z else B`,
  branchLevel: (name: string) =>
    `g (${name}) : if c then Id.run do\n      p\n      else\n      B`,
  branchApplied: (name: string) =>
    `g (${name}) : if c then Id.run do\n      p\n      else\n      A\n      B`,
  branchDeeper: (name: string) =>
    `g (${name}) : if c then Id.run do\n        p\n      else\n        A\n        B`,
  branchLines: (name: string) =>
    `g (${name}) :\n      if c then A else\n        B`,
  nested: (name: string) => `g ${name} (k : (fun _ => do\n b) c)\n      x`,
};

const INLINE_HOSTS = {
  afterComma: (clause: string, target: string) =>
    `def y := {\n  one := a, ${clause}\n  ${target}\n}`,
  afterTyped: (clause: string, target: string) =>
    `def y := {\n  one : F := a, ${clause}\n  ${target}\n}`,
  thenComma: (clause: string, target: string) =>
    `def y := {\n  one := a\n  ${clause}, ${target}\n}`,
  between: (clause: string, target: string) =>
    `def y := {\n  one := a, ${clause}, two := b\n  ${target}\n}`,
  first: (clause: string, target: string) =>
    `def y := { ${clause}\n  ${target} }`,
  updated: (clause: string, target: string) =>
    `def y := { s with\n  one := a, ${clause}\n  ${target} }`,
  defaults: (clause: string, target: string) =>
    `structure S where\n  one : F := a\n  ${clause}\n  ${target}`,
};

const OPENERS = {
  doing: "do",
  whenTrue: "if c then",
  whenFalse: "if c then b else",
  mapping: "fun z =>",
  trying: "do try",
  repeating: "do repeat",
  sequence: "do b;",
};
const TRY_END = "\n    catch e => throw e";

const BLOCK_LAYOUTS = {
  sameLine: (clause: string, target: string) => `a, ${clause}\n      ${target}`,
  lineBetween: (clause: string, target: string) =>
    `a, ${clause}\n      b\n      ${target}`,
  lineBefore: (clause: string, target: string) =>
    `b\n      a, ${clause}\n      ${target}`,
  listed: (clause: string, target: string) =>
    `a, two := b, ${clause}\n      ${target}`,
  leadingComma: (clause: string, target: string) =>
    `a\n      , ${clause}\n      ${target}`,
  outdentedComma: (clause: string, target: string) =>
    `a\n    , ${clause}\n      ${target}`,
};

const UNFINISHED = {
  typed: (name: string) => `g (${name}) : F`,
  bareTyped: (name: string) => `g ${name} : F`,
  untyped: (name: string) => `g (${name})`,
  bare: (name: string) => `g ${name}`,
  applied: (name: string) => `g (${name}) : F (a) b`,
  arrow: (name: string) => `g {${name}} : A → F`,
  nested: (name: string) => `g (${name}) : if c then Id.run do z := p else F`,
};

const PADDINGS = {
  emoji: "/-\u{1F600}-/",
  emojis: "/-\u{1F600}\u{1F600}-/",
  ascii: "/-x-/",
  nested: "/-/-x-/-/",
  documented: "/--x-/",
  tab: "\t",
  spaceTab: " \t",
  noBreak: "\u{A0}",
  wide: "\u{3000}",
  mark: "\u{FEFF}",
  lineSeparator: "\u{2028}",
  carriageReturn: "\r",
  formFeed: "\f",
  line: "--x\n",
};

const PADDED = {
  first: (pad: string) => [`${pad} one := a`, "  g := b", "  B := c"],
  second: (pad: string) => ["  one := a", `${pad} g := b`, "  B := c"],
  target: (pad: string) => ["  one := a", "  g := b", `${pad} B := c`],
  value: (pad: string) => ["  one := a", `  g := ${pad} b`, "  B := c"],
  hole: (pad: string) => ["  one := a", `  g := s!"{${pad} b}"`, "  B := c"],
};

const SHIFTS = {
  astra: (name: string) =>
    `/-\u{1F600}-/ one := a\n/-\u{1F600}\u{1F600}-/g (${name})\n       B := `,
  tabs: (name: string) => `\tone := a\n        g (${name})\n\tB := `,
  text: (name: string) =>
    `      one := "\n   \u{1F600}" g (${name})\n      B := `,
  twice: (name: string) =>
    `       one := "\n  \u{1F600}\u{1F600}" g (${name})\n       B := `,
  plain: (name: string) => `      one := "\n   x" g (${name})\n      B := `,
  inserted: (name: string) => `  one := a\n\u{E000} g (${name})\n  B := `,
  insertedDeeper: (name: string) =>
    `  one := a\n    \u{E000} g (${name})\n  B := `,
  insertedTerm: (name: string) =>
    `  one := a\n    \u{E000} + g (${name})\n  B := `,
  insertedPart: (name: string) =>
    `  one := a\n    x\u{E000} g (${name})\n    \u{E000}\n  B := `,
  insertedBlock: (name: string) =>
    `  one := do\n      a\n\u{E000} g (${name})\n      B := `,
};

const BODIES_OF = {
  value: " := do\n      try m catch e => throw e",
  equation: "\n    | x => do\n      try m catch e => throw e",
};

export const registerClauseAndLayoutTests = (): void => {
  it.effect(
    "refuses a clause whose indentation a reader and Lean could count differently",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            shift: Rec.keys(SHIFTS),
            name: [...Rec.keys(NAMES), "\u{E000}"],
          },
          prop: ({ shift, name }) =>
            Effect.sync(() => {
              const lean = `${PRELUDE}def y := {\n${SHIFTS[shift](name)}do\n           try m catch e => throw e\n}\n`;
              assert.isFalse(isClosed(lean), JSON.stringify(lean));
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 60_000 }
  );

  it.effect(
    "refuses comments and every blank other than a space or a line break",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: { place: Rec.keys(PADDED), pad: Rec.keys(PADDINGS) },
          prop: ({ place, pad }) =>
            Effect.sync(() => {
              const render = (text: string): string =>
                `def y := {\n${Arr.join(PADDED[place](text), "\n")}\n}\n`;
              const lean = render(PADDINGS[pad]);
              assert.isFalse(isClosed(lean), JSON.stringify(lean));
              assert.isTrue(isClosed(render(" ")), render(" "));
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 60_000 }
  );

  it.effect(
    "refuses a target that could still belong to an unfinished clause before it",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            host: Rec.keys(INLINE_HOSTS),
            clause: Rec.keys(UNFINISHED),
            target: ["B", "B : G"],
            name: [...Rec.keys(NAMES), "\u{E000}", "thr\u{E000}"],
          },
          prop: ({ host, clause, target, name }) =>
            Effect.sync(() => {
              const last = `${target} := do\n      try m catch e => throw e`;
              const lean = `${PRELUDE}${INLINE_HOSTS[host](UNFINISHED[clause](name), last)}\ndef x := m\n`;
              const isEnded =
                host === "thenComma" &&
                (clause === "untyped" || clause === "bare");
              if (!isEnded) assert.isFalse(isClosed(lean), lean);
              const control = `${PRELUDE}${INLINE_HOSTS[host]("g : F := c", last)}\ndef x := m\n`;
              assert.strictEqual(isClosed(control), host !== "first", control);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 60_000 }
  );

  it.effect(
    "refuses parameters in every sibling clause, whatever they are called and wherever the clause stands",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            host: Rec.keys(HOSTS),
            header: Rec.keys(HEADERS),
            body: Rec.keys(BODIES_OF),
            position: [2, 3],
            name: [...Rec.keys(NAMES), "\u{E000}", "thr\u{E000}"],
          },
          prop: ({ host, header, body, position, name }) =>
            Effect.sync(() => {
              const isDefault = host === "defaults";
              const plain = Arr.take(
                isDefault ? DEFAULTS : ["one := a", "two : F := b"],
                position - 1
              );
              const last = isDefault ? "g : F := c" : "g := c";
              const clause = `${HEADERS[header](name)}${BODIES_OF[body]}`;
              const lean = `${PRELUDE}${HOSTS[host]([...plain, clause])}\ndef x := m\n`;
              if (!isDefault || body === "value")
                assert.isFalse(isClosed(lean), lean);
              const control = `${PRELUDE}${HOSTS[host]([...plain, last])}\ndef x := m\n`;
              assert.strictEqual(
                isClosed(control),
                Arr.contains(PLAIN_HOSTS, host),
                control
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 60_000 }
  );

  it.effect(
    "refuses a target below a comma-separated clause with parameters, whatever opens the block",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            opener: Rec.keys(OPENERS),
            layout: Rec.keys(BLOCK_LAYOUTS),
            clause: Rec.keys(UNFINISHED),
            name: [...Rec.keys(NAMES), "\u{E000}", "thr\u{E000}"],
          },
          prop: ({ opener, layout, clause, name }) =>
            Effect.sync(() => {
              const closer = opener === "trying" ? TRY_END : "";
              const last = "B := do\n        try m catch e => throw e";
              const render = (text: string): string =>
                `${PRELUDE}def y := {\n  one := ${OPENERS[opener]}\n      ${BLOCK_LAYOUTS[layout](text, last)}${closer}\n}\ndef x := m\n`;
              const lean = render(UNFINISHED[clause](name));
              assert.isFalse(isClosed(lean), lean);
              const control = `${PRELUDE}def y := {\n  one := ${OPENERS[opener]}\n      a\n      ${last}${closer}\n}\ndef x := m\n`;
              assert.isTrue(isClosed(control), control);
              if (layout === "sameLine")
                assert.isTrue(isClosed(render("g : F := c")), render("g"));
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 60_000 }
  );
};
