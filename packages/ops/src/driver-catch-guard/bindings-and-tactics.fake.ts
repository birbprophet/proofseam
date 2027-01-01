import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { it } from "../../../core/src/split-suite.fake.ts";
import {
  helper,
  HOLES,
  isClosed,
  NAMES,
  PRELUDE,
  reasons,
} from "./fixtures.fake.ts";

const REBOUND = {
  sibling: (name: string) =>
    `def helper := f where\n  a := b\n  c (${name} d : F) := do`,
  group: (name: string) => `def helper (other ${name} : F) := do`,
  first: (name: string) => `def helper (${name} other : F) := do`,
  wrapped: (name: string) => `def helper (a b\n    ${name}\n    : F) := do`,
  implicit: (name: string) => `def helper {a ${name} : F} := do`,
  untyped: (name: string) => `def helper {a ${name}} := do`,
  strict: (name: string) => `def helper ⦃a ${name} : F⦄ := do`,
  instance: (name: string) => `def helper [${name} : F] := do`,
  variable: (name: string) => `variable (a ${name} : F)\ndef helper := do`,
  open: (name: string) => `open Other (a ${name})\ndef helper := do`,
  renaming: (name: string) =>
    `open Other renaming a → ${name}\ndef helper := do`,
  equation: (name: string) => `def helper : F → F\n  | a, ${name} => do`,
  field: (name: string) =>
    `structure S where\n  a : F\n  ${name} : F\ndef x := do`,
  definition: (name: string) => `def ${name} (s : String) := s\ndef x := do`,
  scoped: (name: string) => `def Other.${name} (s : F) := s\ndef x := do`,
  quoted: (name: string) => `def helper (a «${name}» : F) := do`,
  lambda: (name: string) => `def helper := fun a ${name} b => do`,
  typed: (name: string) => `def helper := fun (a ${name} : F) => do`,
  destructured: (name: string) => `def helper := fun ⟨a, ${name}⟩ => do`,
  greek: (name: string) => `def helper := λ a ${name} => do`,
  joined: (name: string) => `def helper := λ${name} => do`,
  cases: (name: string) => `def helper := fun | a, ${name} => do`,
  alternative: (name: string) =>
    `def helper := match a with | .x ${name} | .y ${name} => do`,
  evidence: (name: string) => `def helper := match ${name} : a with | _ => do`,
  condition: (name: string) => `def helper := if ${name} : a then do`,
  binding: (name: string) => `def helper := do\n  let ${name} := f`,
  monadic: (name: string) => `def helper := do\n  let ${name} ← f`,
  mutable: (name: string) => `def helper := do\n  let mut ${name} := f`,
  recursive: (name: string) => `def helper := do\n  let rec ${name} (s) := f`,
  pair: (name: string) => `def helper := do\n  let (a, ${name}) := f`,
  constructor: (name: string) =>
    `def helper := do\n  let some ${name} := f | g`,
  aliased: (name: string) => `def helper := do\n  let ${name}@(a, b) := f`,
  assigned: (name: string) => `def helper := do\n  ${name} := f`,
  fetched: (name: string) => `def helper := do\n  ${name} ← f`,
  have: (name: string) => `def helper := do\n  have ${name} : F := f`,
  conditional: (name: string) =>
    `def helper := do\n  if let some ${name} := f then`,
  instanceLet: (name: string) => `def helper := do\n  letI ⟨a, ${name}⟩ := f`,
  instanceHave: (name: string) => `def helper := do\n  haveI ⟨a, ${name}⟩ := f`,
  caught: (name: string) =>
    `def helper := do\n  try m catch ${name} => throw ${name}`,
  loop: (name: string) => `def helper := do\n  for ${name} in xs do`,
  loops: (name: string) => `def helper := do\n  for (a, ${name}) in xs do`,
  local: (name: string) =>
    `def helper := f where\n  a := b\n  ${name} (s) := s\ndef x := do`,
};

const UNSUPPORTED_FORMS: ReadonlyArray<keyof typeof REBOUND> = [
  "greek",
  "joined",
  "variable",
  "open",
  "renaming",
  "have",
  "instanceLet",
  "instanceHave",
  "local",
  "sibling",
];

const GENERATORS = {
  plain: (name: string) => `${name} in ys`,
  quoted: (name: string) => `«${name}» in ys`,
  pair: (name: string) => `(a, ${name}) in ys`,
  leading: (name: string) => `(${name}, a) in ys`,
  nested: (name: string) => `(a, ⟨b, «${name}»⟩) in ys`,
  constructor: (name: string) => `.some ${name} in ys`,
  typed: (name: string) => `(${name} : F) in ys`,
  evidence: (name: string) => `${name} : a in ys`,
  proven: (name: string) => `h : ${name} in ys`,
  provenPair: (name: string) => `h : (a, ${name}) in ys`,
  split: (name: string) => `\n      ${name}\n      in ys`,
};

const PRECEDING = {
  plain: ["a in as", "b in bs", "c in cs", "d in ds", "e in es"],
  mixed: [
    "_ in xs.map fun x => do g x",
    "h : x in xs",
    "(a, b) in f (c, d)",
    "_ in [()]",
    "⟨d, e⟩ in es",
  ],
} as const;

const POSITIONS = [1, 2, 3, 4, 5, 6] as const;

const PLACEHOLDERS = [
  "\u{E000}",
  "thr\u{E000}",
  "\u{E000}ow",
  "x.\u{E000}",
] as const;

const BINDINGS = [
  ...Arr.map(Rec.keys(REBOUND), (form) => ({
    render: (name: string) =>
      `${REBOUND[form](name)}\n    try m catch e => throw e\n`,
    isKnown: !Arr.contains(UNSUPPORTED_FORMS, form),
  })),
  ...Arr.flatMap(Rec.keys(GENERATORS), (generator) =>
    Arr.map(POSITIONS, (position) => ({
      render: (name: string) =>
        `def helper := do\n  for ${Arr.join(
          [
            ...Arr.take(PRECEDING.mixed, position - 1),
            GENERATORS[generator](name),
          ],
          ", "
        )} do\n    try m catch e => throw e\n`,
      isKnown: true,
    }))
  ),
];

const DELIMITERS = ["(", ")", "[", "]", "{", "}", "⟨", "⟩", "⦃", "⦄", "‹", "›"];
const isBalanced = (text: string): boolean => {
  const reduced = Str.replaceAll(/\(\)|\[\]|\{\}|⟨⟩|⦃⦄|‹›/gu, "")(text);
  return reduced === text ? text === "" : isBalanced(reduced);
};

const TACTICS = {
  intro: (name: string) => `intro ${name}`,
  intros: (name: string) => `intros a ${name}`,
  rintro: (name: string) => `rintro ⟨a, ${name}⟩`,
  cases: (name: string) => `cases f with | intro ${name} => skip`,
  rcases: (name: string) => `rcases f with ⟨a, ${name}⟩`,
  obtain: (name: string) => `obtain ⟨a, ${name}⟩ := f`,
  rename: (name: string) => `rename_i ${name}`,
  generalize: (name: string) => `generalize f = ${name}`,
  local: (name: string) => `let ${name} := f`,
};

const BLOCKS = {
  term: (steps: string) => `(by ${steps} : F) 1`,
  shown: (steps: string) => `(show Nat → Nat from by ${steps}) 1`,
  lines: (steps: string) =>
    `(show (IO.Error → IO Nat) → IO Nat from by\n      ${steps})\n      (fun _ => a)`,
  suggested: (steps: string) => `(by? ${steps}) 1`,
  joined: (steps: string) => `f 1by ${steps}`,
};

const PLACES = {
  outside: (term: string) => term,
  string: HOLES.string,
  message: HOLES.message,
  nested: HOLES.nested,
  deep: HOLES.deep,
};

export const registerBindingAndTacticTests = (): void => {
  it.effect(
    "refuses a handler whenever a name it relies on is bound again anywhere in the source",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            form: Rec.keys(REBOUND),
            name: Rec.keys(NAMES),
          },
          prop: ({ form, name }) =>
            Effect.sync(() => {
              const lean = `${PRELUDE}${REBOUND[form](name)}\n    try m catch e => ${NAMES[name]}\n`;
              const isSound =
                name === "other" && !Arr.contains(UNSUPPORTED_FORMS, form);
              assert.strictEqual(isClosed(lean), isSound, lean);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 60_000 }
  );

  it.effect(
    "refuses a placeholder in every position where a protected name would be bound",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: { binding: BINDINGS, name: [...PLACEHOLDERS, "other"] },
          prop: ({ binding, name }) =>
            Effect.sync(() => {
              const lean = `${PRELUDE}${binding.render(name)}`;
              const found = reasons(lean);
              if (name === "other")
                assert.strictEqual(found.length === 0, binding.isKnown, lean);
              else if (binding.isKnown)
                assert.include(
                  found,
                  "placeholder where a name is bound",
                  lean
                );
              else assert.isNotEmpty(found, lean);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 60_000 }
  );

  it.effect(
    "refuses a handler whenever any generator of a loop binds a name it relies on",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            position: POSITIONS,
            style: Rec.keys(PRECEDING),
            following: [[], ["y in zs"]],
            generator: Rec.keys(GENERATORS),
            name: Rec.keys(NAMES),
          },
          prop: ({ position, style, following, generator, name }) =>
            Effect.sync(() => {
              const generators = [
                ...Arr.take(PRECEDING[style], position - 1),
                GENERATORS[generator](name),
                ...following,
              ];
              const binders = Arr.join(generators, ", ");
              const lean = `${PRELUDE}def helper := do\n  for ${binders} do\n    try m catch e => ${NAMES[name]}\n`;
              assert.strictEqual(isClosed(lean), name === "other", lean);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 60_000 }
  );

  it.effect(
    "accepts a delimiter sequence exactly when every delimiter closes its own kind",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            first: ["", ...DELIMITERS],
            second: ["", ...DELIMITERS],
            third: ["", ...DELIMITERS],
            fourth: ["", ...DELIMITERS],
          },
          prop: ({ first, second, third, fourth }) =>
            Effect.sync(() => {
              const text = `${first}${second}${third}${fourth}`;
              assert.strictEqual(
                isClosed(`def main := ${Arr.join(text, " x ")}\n`),
                isBalanced(text),
                text
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 60_000 }
  );

  it.effect(
    "refuses every tactic block, whatever it binds and wherever it stands",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            place: Rec.keys(PLACES),
            block: Rec.keys(BLOCKS),
            tactic: Rec.keys(TACTICS),
            name: Rec.keys(NAMES),
            exact: ["f", "handler"] as const,
          },
          prop: ({ place, block, tactic, name, exact }) =>
            Effect.sync(() => {
              const body =
                exact === "f" ? name : `(try m catch e => ${NAMES[name]})`;
              const steps = `${TACTICS[tactic](name)}; exact ${body}`;
              const lean = helper(`  ${PLACES[place](BLOCKS[block](steps))}`);
              assert.isFalse(isClosed(lean), lean);
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    { timeout: 60_000 }
  );
};
