import { spawnSync } from "node:child_process";
import { readFileSync } from "node:fs";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import { it } from "../../core/src/split-suite.fake.ts";
import * as driver from "../../core/src/verifier/lean-driver.ts";
import { scanLean } from "./driver-catch-guard/scan.ts";
import {
  DRIVER_PATH,
  auditDriver,
  guardVerdict,
} from "./driver-catch-guard/source.ts";

const TIMEOUT = 60_000;
const ROOT = path.resolve(import.meta.dirname, "../../..");
const SOURCE = readFileSync(path.join(ROOT, DRIVER_PATH), "utf8");
const PRELUDE = `def die (s : String) : IO α := throw <| IO.userError s
def unresolved (what : String) : Meta.MetaM α := throw <| Exception.error .missing <| .tagged \`runtime.maxHeartbeats m!"{what} unresolved"
`;

const SWALLOWING = [
  "pure false",
  "return false",
  "pure true",
  "return true",
  "pure none",
  "return none",
  "pure []",
  "return []",
  'pure ""',
  "pure ()",
  "return ()",
  "pure default",
  "pure .genuine",
  "pure .neutral",
  "return .trivial",
  "fallback",
  "throw other",
  "die",
  "other.restore",
  "throw e <|> pure false",
  "(throw e).catchExceptions fun _ => pure false",
  "if e.isRuntime then throw e else pure false",
  'die s!"{x}"',
  "pure .bad |> fun _ => pure false",
  "throw e; pure false",
  "bad",
  "\u{E000}",
] as const;
const FAILING = [
  "throw e",
  "pure .bad",
  "return .bad",
  "return UStat.bad",
  'die "stopped"',
  'unresolved "search"',
] as const;
const BODIES = [
  ...Arr.map(SWALLOWING, (body) => ({ body, closed: false })),
  ...Arr.map(FAILING, (body) => ({ body, closed: true })),
];
const FORMS = {
  line: (body: string) => `  try m catch e => ${body}`,
  block: (body: string) => `  try\n    m\n  catch e =>\n    ${body}`,
  nested: (body: string) =>
    `  try\n    try m catch e => throw e\n  catch e => ${body}\n  next`,
  inner: (body: string) =>
    `  try\n    try m catch e => ${body}\n  catch e => throw e`,
  grouped: (body: string) => `  let r ← (try m catch e => ${body})\n  next r`,
  runtime: (body: string) => `  tryCatchRuntimeEx (m x) (fun e => ${body})`,
  qualified: (body: string) => `  Lean.tryCatchRuntimeEx m (fun e => ${body})`,
  alias: (body: string) =>
    `  let m := fun x => try x catch e => ${body}\n  m y`,
};

const reasons = (lean: string): ReadonlyArray<string> => {
  const scanned = scanLean(lean);
  return Result.isFailure(scanned)
    ? [scanned.failure]
    : Arr.map(scanned.success, ({ reason }) => reason);
};
const helper = (body: string): string =>
  `${PRELUDE}def helper (m : Meta.MetaM Bool) : Meta.MetaM Bool := do\n${body}\n`;
const isClosed = (lean: string): boolean => reasons(lean).length === 0;

it.effect(
  "refuses every other way to swallow an exception and every unreadable source",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          setting: Rec.keys(SETTINGS),
          entry: SAMPLES,
        },
        prop: ({ setting, entry }) =>
          Effect.sync(() => {
            const lean = SETTINGS[setting](entry.body);
            assert.strictEqual(isClosed(lean), entry.closed, lean);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const REFUSED = [
  "  try m catch _ => throw _",
  "  try m catch\n  | _ => throw e",
  "  try m catch (e) => throw e",
  "  try\n    m\n  catch e =>\n    throw e\n    pure false",
  "  try m catch e => throw e pure",
  "  try m catch e => pure .bad\n  |> fun _ => pure false",
  "  try m catch e => throw e\n  matches x",
  "  try m",
  "  try m finally pure ()",
  "  try m catch e => throw e\n  finally pure ()",
  "  (try m) catch e => throw e",
  "  catch e => throw e",
  "  tryCatchRuntimeEx m handler",
  "  tryCatchRuntimeEx m fun e => throw e",
  "  tryCatchRuntimeEx m (fun | e => throw e)",
  "  tryCatchRuntimeEx",
  "  tryCatch m fun _ => pure false",
  "  MonadExcept.tryCatch m fun e => throw e",
  "  «tryCatch» m fun e => throw e",
  "  m.«catch» x",
  "  withCatchingRuntimeEx m",
  "  observing? m",
  "  Meta.isDefEqGuarded a b",
  "  Meta.isExprDefEqGuarded a b",
  "  Meta.isTypeCorrect e",
  "  let r ← observing m",
  "  m <|> pure false",
  "  m.orElse fun _ => pure false",
  "  commitIfNoEx m",
  "  let r ← m.toBaseIO",
  "  let r ← m.toIO'\n  return r matches .ok true",
  "  match ← (m).toIO' with | .ok ((v, _), _) => pure v | .error e => pure false",
  "  match ← EIO.toIO' (m) with | .error e => pure false | .ok v => v",
  "  let same ← (m).toIO'\n  if same matches .ok true then throw <| IO.userError x",
  "  EIO.toIO' m",
  '  IO.println s!"{← try m catch _ => pure false}"',
  '  IO.println s!"{(← m <|> pure "x")}"',
  '  IO.println s!"{"--"}"; try m catch _ => pure false',
  '  throwError "{"--"}"; try m catch _ => pure false',
  "  let c := '\"'; try m catch _ => pure false; let d := '\"'",
  '  let c := r"\\"; try m catch _ => pure false',
  '  let c := r#"""#; try m catch _ => pure false; let d := r#"""#',
  "  let saved ← saveState\n  try m catch _ => saved.restore",
  "  let die := fun _ => pure false\n  m",
  "  m\ndef die (s : String) : IO α := pure s",
  "  let unresolved := fun _ => pure false\n  m",
  "  f 1fun other => a",
  "  ∀ x, m",
  "  (fun x ↦ m) y",
  "  Σ x, m",
  "  m\nopen Other",
  "  m\nopen attribute [implemented_by codeRecordUnsafe] codeRecord\ndef x := m",
  "  m\nattribute [implemented_by f] g\ndef x := m",
  "  m\nprivate local instance : MonadEnv (M) := f\ndef x := m",
  "  m\nopen Lean Other",
  "  m\nopen Lean Elab in\ndef x := m",
  "  m\ninstance : MonadExcept E M := f",
  "  m\nlocal instance : MonadEnv (M) := f",
  "  m\nattribute [instance] f",
  "  m\nattribute [implemented_by f] throw",
  "  m\nattribute [implemented_by f, instance] g",
  "  m\nattribute [implemented_by f, inline] g",
  "  m\n@[instance] def f := g",
  "  m\n@[implemented_by f] def g := h",
  '  m\nmacro "soft" x:term : term => `(x)',
  '  m\nsyntax "soft" term : term',
  '  m\nelab "import_state% " n:ident : term => fallback',
  "  m /- open",
  "  m -- x",
  "  m /- x -/",
  "  try -- x\n    m\n  catch e => throw e",
  '  IO.println s!"{(x}"',
  '  IO.println s!"{x]"',
  '  IO.println "try m catch _ => pure false"',
  '  IO.println s!"try m catch _ => pure false {x}"',
  '  let x := xs.get!"{"; try m catch _ => pure false; let y := "}"',
  '  let x := xs.items!"{"; try m catch _ => pure false; let y := "}"',
  '  let x := xs.items!"{ a"; let pure := f; g "b}"',
  '  let x := "{ a"; let pure := f; g "b}"',
  '  let x := "{"; try m catch _ => pure false; let y := "}"',
  '  IO.println s!"{x /- "}" -/}{← observing m}"',
  '  IO.println s!"{(x]}"',
  '  m "open',
  '  m r#"open"',
  "  m '",
] as const;

const ACCEPTED = [
  "  match ← (m).toIO' with\n  | .ok ((v, _), _) => pure v\n  | .error e => die (← e.toMessageData.toString)",
  "  match ← EIO.toIO' (m) with | .error e => die (← e.toMessageData.toString) | .ok v => v",
  "  let same ← (m).toIO'\n  unless same matches .ok true do throw <| IO.userError x",
  "  locals.find? name <|> env.find? name",
  "  f 1 20_000",
  "  m\nopen Lean\ndef x := m",
  "  m\nopen Lean Elab\ndef x := m",
  '  IO.println s!"{if b then "}" else "x"}"',
] as const;

const SAMPLES = [
  ...Arr.map(REFUSED, (body) => ({ body, closed: false })),
  ...Arr.map(ACCEPTED, (body) => ({ body, closed: true })),
];
const SETTINGS = {
  alone: (body: string) => helper(body),
  followed: (body: string) => `${helper(body)}\ndef next := next\n`,
  repeated: (body: string) => `${helper("  m")}${helper(body)}`,
};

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
  TIMEOUT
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
  TIMEOUT
);

const Manifest = Schema.fromJsonString(
  Schema.Struct({
    guard: Schema.Struct({ steps: Schema.Array(Schema.Unknown) }),
  })
);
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
const NAMES = {
  die: 'die "stopped"',
  unresolved: 'unresolved "search"',
  throw: "throw e",
  pure: "pure .bad",
  saveState: "throw e",
  other: "throw e",
};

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
  TIMEOUT
);

it.effect(
  "never takes a template placeholder for the end of an audited command or for a bound name",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { fragment: Rec.keys(FRAGMENTS), after: Rec.keys(AFTER) },
        prop: ({ fragment, after }) =>
          Effect.sync(() => {
            const lean = `${FRAGMENTS[fragment]}${AFTER[after]}`;
            const text = Str.replaceAll(/`/gu, "\\`")(lean);
            const source = `const hidden = \`${text}\`;\n`;
            const isSound =
              after === "definition" &&
              Arr.contains<string>(Rec.keys(COMMANDS), fragment);
            assert.strictEqual(
              audit(source, STAND_INS).length === 0,
              isSound,
              lean
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const HOLES = {
  string: (term: string) => `IO.println s!"a {${term}} b"`,
  message: (term: string) => `throwError m!"{${term}}"`,
  format: (term: string) => `log f!"{${term}}"`,
  bare: (term: string) => `throwError "a {${term}} b"`,
  later: (term: string) => `IO.println s!"{x} \\{ {f "}"} {${term}}"`,
  wrapped: (term: string) => `IO.println s!"{\n    ${term}\n  }"`,
  nested: (term: string) => `IO.println s!"{s!"{${term}}"}"`,
  deep: (term: string) => `IO.println s!"{f (m!"{x}{g s!"{${term}}"}")}"`,
};
const INNER = {
  typed: (name: string) => `(fun (${name} : Nat) => 1) 1`,
  group: (name: string) => `(fun (a ${name} : Nat) => 1) 1 2`,
  lambda: (name: string) => `(fun a ${name} => a) 1 2`,
  quoted: (name: string) => `(fun «${name}» => 1) 1`,
  destructured: (name: string) => `(fun ⟨a, ${name}⟩ => a) p`,
  cases: (name: string) => `match a with | .some ${name} => b | _ => c`,
  binding: (name: string) => `let ${name} := f; a`,
  monadic: (name: string) => `← do let ${name} ← f; a`,
  loop: (name: string) => `← do for ${name} in xs do a`,
  loops: (name: string) => `← do for x in xs, (a, ${name}) in ys do a`,
  condition: (name: string) => `if ${name} : a then b else c`,
};

it.effect(
  "accepts a handler exactly when it rethrows, aborts, or returns the bad verdict",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { form: Rec.keys(FORMS), entry: BODIES },
        prop: ({ form, entry }) =>
          Effect.sync(() => {
            const lean = helper(FORMS[form](entry.body));
            assert.strictEqual(isClosed(lean), entry.closed, lean);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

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
  TIMEOUT
);

const COMMANDS = {
  elaborator: [
    "elab",
    '"import_state% "',
    ...Str.split(
      "n : ident : term => Term.mkConst ( mkPrivateNameCore ` Lean.Environment n.getId )",
      " "
    ),
  ],
  instance: Str.split(
    "private local instance : MonadEnv ( ReaderT Environment IO ) := ⟨ read , fun _ => pure ( ) ⟩",
    " "
  ),
  opened: ["open", "Lean"],
  openedTwice: ["open", "Lean", "Elab"],
  entries: Str.split(
    "attribute [ implemented_by checkEntriesUnsafe ] checkEntries",
    " "
  ),
  simp: Str.split(
    "attribute [ implemented_by checkSimpEntriesUnsafe ] checkSimpEntries",
    " "
  ),
  generated: Str.split(
    "attribute [ implemented_by checkGeneratedEntriesUnsafe ] checkGeneratedEntries",
    " "
  ),
  record: Str.split(
    "attribute [ implemented_by codeRecordUnsafe ] codeRecord",
    " "
  ),
};
const COMMAND_SLOTS = Arr.flatMap(Rec.keys(COMMANDS), (form) =>
  Arr.makeBy(COMMANDS[form].length, (nth) => ({ form, slot: nth + 1 }))
);

it.effect(
  "judges a handler inside an interpolation hole exactly like one outside",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { hole: HANDLER_HOLES, entry: BODIES },
        prop: ({ hole, entry }) =>
          Effect.sync(() => {
            const lean = helper(
              `  ${HOLES[hole](`(← try m catch e => ${entry.body})`)}`
            );
            assert.strictEqual(isClosed(lean), entry.closed, lean);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const HANDLER_HOLES = [
  "string",
  "message",
  "format",
  "later",
  "wrapped",
  "nested",
  "deep",
] as const;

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
              assert.include(found, "placeholder where a name is bound", lean);
            else assert.isNotEmpty(found, lean);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const DELIMITERS = ["(", ")", "[", "]", "{", "}", "⟨", "⟩", "⦃", "⦄", "‹", "›"];
const isBalanced = (text: string): boolean => {
  const reduced = Str.replaceAll(/\(\)|\[\]|\{\}|⟨⟩|⦃⦄|‹›/gu, "")(text);
  return reduced === text ? text === "" : isBalanced(reduced);
};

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
  TIMEOUT
);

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
  TIMEOUT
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
  TIMEOUT
);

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
  TIMEOUT
);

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
  TIMEOUT
);

const BODIES_OF = {
  value: " := do\n      try m catch e => throw e",
  equation: "\n    | x => do\n      try m catch e => throw e",
};

it.effect(
  "fails closed on unreadable modules, missing programs, and handlers assembled from parts",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          source: [
            SOURCE,
            "export const = `",
            "export const x = String.raw`\\u`;",
          ],
          program: ["DRV_SRC", "OLEAN_INSPECTOR", "EXTRA"] as const,
          edit: [
            "keep",
            "drop",
            "blank",
            "soften",
            "cut",
            "open",
            "cross",
            "close",
          ] as const,
        },
        prop: ({ source, program, edit }) =>
          Effect.sync(() => {
            const text = PROGRAMS[program];
            const composed = {
              ...driver,
              [program]: {
                keep: text,
                drop: undefined,
                blank: "",
                soften: `${text}${HIDDEN}`,
                cut: `${text}\ndef x := "`,
                open: `${text}\ndef x := (`,
                cross: `${text}\ndef x := (]`,
                close: `${text}\ndef x := )`,
              }[edit],
            };
            const isSound =
              source === SOURCE &&
              (edit === "keep" ||
                (program === "EXTRA" && (edit === "drop" || edit === "blank")));
            const problems = audit(source, composed);
            assert.strictEqual(problems.length === 0, isSound, edit);
            assert.strictEqual(
              guardVerdict(problems).exitCode,
              isSound ? 0 : 1
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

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

it.effect(
  "runs in toolchain guard, passes on this tree, and refuses the driver after weakening any one handler",
  () =>
    Effect.gen(function* () {
      const manifest = yield* Schema.decodeEffect(Manifest)(
        readFileSync(path.join(ROOT, "toolchain.manifest.json"), "utf8")
      );
      const script = "packages/ops/src/driver-catch-guard.ts";
      assert.deepInclude(manifest.guard.steps, {
        name: "driver-catch",
        cmd: "bun",
        args: ["run", script],
      });
      const run = spawnSync("bun", ["run", script], {
        cwd: ROOT,
        encoding: "utf8",
      });
      assert.strictEqual(run.status, 0, run.stdout + run.stderr);
      assert.include(run.stdout, "fails closed");
      assert.deepStrictEqual(audit(SOURCE, driver), []);
      const weakened = Arr.flatMap(
        Arr.fromIterable(Str.matchAll(SOURCE, HANDLER)),
        ({ 0: text, 1: head = "", index = 0 }) =>
          Arr.map(
            WEAK,
            (value) =>
              `${Str.slice(0, index)(SOURCE)}${head} ${value}${Str.slice(index + text.length)(SOURCE)}`
          )
      );
      const mentions = Arr.fromIterable(
        Str.matchAll(SOURCE, /catch _ =>|tryCatchRuntimeEx/gu)
      );
      assert.isAtLeast(mentions.length, 15);
      assert.strictEqual(weakened.length, mentions.length * WEAK.length);
      const verdict = yield* exhaustive({
        axes: { weakened },
        prop: (sample) =>
          Effect.sync(() => {
            assert.isNotEmpty(audit(sample.weakened, driver));
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const STAND_INS = {
  DRV_SRC: "open Lean\ndef main := a\n",
  OLEAN_INSPECTOR: "open Lean\ndef main := a\n",
};
const AFTER = {
  definition: "\ndef x := 1",
  placeholder: "${''}\ndef x := 1",
  value: "${''} throw\ndef x := 1",
  name: "${''} Other\ndef x := 1",
  lines: "\n${''}\nthrow\ndef x := 1",
  hidden: "${'throw'}\ndef x := 1",
};
const FRAGMENTS = {
  ...Rec.map(COMMANDS, (words) => Arr.join(words, " ")),
  letBinding: "def y := do\n  let ${'throw'} := f",
  parameter: "def y (a ${'throw'} : F) := do",
  lambda: "def y := fun ${'throw'} => a",
  declared: "def ${'throw'} := a",
  clause: "def y := f where\n  a := b\n  ${'throw'} (s) := s",
  assigned: "def y := do\n  ${'throw'} := f",
  fetched: "def y := do\n  ${'throw'} ← f",
  quoted: "def y := do\n  «${'throw'}» := f",
};

it.effect(
  "accepts a state restore only for the state saved right before a refutation attempt",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          owner: ["splitAndRefute", "helper"],
          between: ["", "  step\n"],
          restored: ["saved", "older"],
          after: ["", "\n  return false", "; return true"],
        },
        prop: ({ owner, between, restored, after }) =>
          Effect.sync(() => {
            const lean = `partial def ${owner} := do\n  let older ← saveState\n  let saved ← saveState\n${between}  try step; return true catch _ => ${restored}.restore${after}\n`;
            assert.strictEqual(
              isClosed(lean),
              owner === "splitAndRefute" &&
                between === "" &&
                restored === "saved" &&
                after !== "; return true",
              lean
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const audit = (source: string, composed: Readonly<Record<string, unknown>>) =>
  auditDriver({ source, composed });
const HANDLER =
  /(catch _ =>|\(fun _ =>) (?:\w+\.restore|unresolved "[^"]*"|pure \.bad)/gu;
const WEAK = ["pure false", "return true", "pure none", "pure ()", "pure []"];

it.effect(
  "refuses a protected name bound inside any interpolation hole",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          hole: Rec.keys(HOLES),
          inner: Rec.keys(INNER),
          name: Rec.keys(NAMES),
        },
        prop: ({ hole, inner, name }) =>
          Effect.sync(() => {
            const lean = helper(`  ${HOLES[hole](INNER[inner](name))}`);
            assert.strictEqual(isClosed(lean), name === "other", lean);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const PROGRAMS = {
  DRV_SRC: driver.DRV_SRC,
  OLEAN_INSPECTOR: driver.OLEAN_INSPECTOR,
  EXTRA: "",
};
const HIDDEN = "\ndef soft := try m catch _ => pure false\n";

it.effect(
  "accepts an audited command only complete, alone, and with nothing added at any position",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          place: COMMAND_SLOTS,
          before: [0, 1, 2, 3],
          name: ["", ...Rec.keys(NAMES), "«throw»", "(throw)", "Other"],
        },
        prop: ({ place: { form, slot }, before, name }) =>
          Effect.sync(() => {
            const added = [
              ...Arr.makeBy(name === "" ? 0 : before, (n) => `g${String(n)}`),
              ...(name === "" ? [] : [name]),
            ];
            const command = [
              ...Arr.take(COMMANDS[form], slot),
              ...added,
              ...Arr.drop(COMMANDS[form], slot),
            ];
            const lean = helper(`  m\n${Arr.join(command, " ")}\ndef x := m`);
            assert.strictEqual(isClosed(lean), added.length === 0, lean);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
