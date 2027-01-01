import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { it } from "../../../core/src/split-suite.fake.ts";
import { helper, HOLES, isClosed, NAMES } from "./fixtures.fake.ts";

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

const HANDLER_HOLES = [
  "string",
  "message",
  "format",
  "later",
  "wrapped",
  "nested",
  "deep",
] as const;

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

export const registerHandlerAndSampleTests = (): void => {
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
    { timeout: 60_000 }
  );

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
    { timeout: 60_000 }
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
    { timeout: 60_000 }
  );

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
    { timeout: 60_000 }
  );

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
    { timeout: 60_000 }
  );
};
