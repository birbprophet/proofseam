import { execFile } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { promisify } from "node:util";

import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { OLEAN_INSPECTOR } from "../../src/verifier/lean-driver.ts";
import { KERNEL_PIN } from "../../src/verifier/types.ts";
import { drawTapeRuns, replayTapeRuns, type Tape } from "../tape-replay.ts";

const TIMEOUT = 120_000;
const exec = promisify(execFile);
const elan = process.env.ELAN_HOME;
const LEAN = path.join(
  elan !== undefined && elan !== "" ? elan : path.join(os.homedir(), ".elan"),
  KERNEL_PIN.elanBinDir,
  "lean"
);

const BUILDER = `prelude
import Lean
open Lean Elab
run_cmd
  let base ← getEnv
  let opts := Options.empty.setBool \`Elab.async false
  for name in (← IO.FS.lines "cases.txt") do
    let ic := Parser.mkInputContext (← IO.FS.readFile (name ++ ".lean")) name
    let (_, ps, msgs) ← Parser.parseHeader ic
    let done ← IO.processCommands ic ps (Command.mkState (base.setMainModule name.toName) msgs opts)
    for m in done.commandState.messages.toList do
      if m.severity == .error then throwError (← m.toString)
    writeModule done.commandState.env (name ++ ".olean")
`;
const RUNNER = `import Inspector
open Lean
def main (names : List String) : IO Unit := do
  initSearchPath (← findSysroot) ["."]
  unsafe enableInitializersExecution
  let env := (← importModules (names.toArray.map fun n => { module := n.toName, importAll := true }) {} (loadExts := true)).setExporting false
  for name in names do
    let mode ← IO.FS.readFile (name ++ ".mode")
    try
      let data ← if mode == "raw" then (·.1) <$> readModuleData (name ++ ".olean")
        else checkOleanFile name (name ++ ".olean")
      checkGeneratedEntries name data env
      let count (ext : Name) := data.entries.foldl (init := 0) fun n (e, vs) =>
        if e == ext then n + vs.size else n
      IO.println s!"accepted {count \`Lean.Meta.matcherLikeExt}"
    catch e => IO.println ((toString e).replace "\\n" " ")
`;

const FIELDS = [
  "",
  "(n : Nat)",
  "(a b : Bool)",
  "(r : Wide)",
  "(n : Nat) (h : n = n)",
] as const;
const CLASSES = ["DecidableEq", "BEq", "Ord"] as const;
const LINEAR_FROM = 10;
interface Shape {
  readonly fields: ReadonlyArray<string>;
  readonly classes: ReadonlyArray<(typeof CLASSES)[number]>;
}
const genShape = (t: Tape): Shape => ({
  fields: [
    "(n : Nat)",
    ...Arr.makeBy(t.int(8, 12), () => t.pick(FIELDS) ?? ""),
  ],
  classes: [
    "DecidableEq",
    ...Arr.filter(CLASSES.slice(1), () => t.int(0, 1) === 1),
  ],
});
const wide = ({ fields, classes }: Shape) =>
  `inductive Wide where
${Arr.join(
  Arr.map(fields, (f, i) => `  | c${String(i)} ${f}`),
  "\n"
)}
deriving ${Arr.join(classes, ", ")}`;
const constructors = (binder: string, result: string) =>
  Arr.join(
    Arr.makeBy(LINEAR_FROM, (i) => `  | c${String(i)} ${binder}${result}`),
    "\n"
  );

const forgeBlock = ({
  target,
  change = "{ v with value := .mdata {} v.value }",
  matcher = false,
  dropped = "none",
}: {
  readonly target?: string;
  readonly change?: string;
  readonly matcher?: boolean;
  readonly dropped?: string;
}) =>
  `run_meta
  let ns ← getCurrNamespace
  let pair := ns ++ \`Pair
  let left := pair ++ \`left
  let right := pair ++ \`right
  let nat := mkConst \`\`Nat
  let self := mkConst pair
  addDecl (.inductDecl [] 0 [{ name := pair, type := .sort 1, ctors := [
    { name := left, type := .forallE \`n nat self .default },
    { name := right, type := .forallE \`n nat self .default }] }] false)
  compileDecls #[pair]
  let names := [\`casesOn, \`ctorIdx, \`ctorElimType, \`ctorElim, \`left.elim, \`right.elim].map (pair ++ ·)
  let vals ← withoutModifyingEnv do
    mkCasesOn pair
    mkCtorIdx pair
    mkCtorElim pair
    names.mapM fun n => do
      let .defnInfo v ← getConstInfo n | throwError "missing {n}"
      return v
  for v in vals do
    if v.name == pair ++ \`${dropped} then continue
    let alter (v : DefinitionVal) : DefinitionVal := ${change}
    addDecl (.defnDecl (if v.name == pair ++ \`${target ?? "none"} then alter v else v))
${matcher ? "    unless [`ctorIdx, `ctorElimType].any (pair ++ · == v.name) do modifyEnv (markAuxRecursor · v.name)\n    unless v.name == pair ++ `casesOn do compileDecl (.defnDecl v)" : ""}
${
  matcher
    ? `  let base ← withFreshMacroScope (MonadQuotation.addMacroScope (pair.str "match_on_same_ctor"))
  let het := base.modifyBase (.str · "het")
  let (hetVal, baseVal) ← withoutModifyingEnv do
    mkCasesOnSameCtor base pair
    let .defnInfo h ← getConstInfo het | throwError "missing"
    let .defnInfo b ← getConstInfo base | throwError "missing"
    return (h, b)
  addDecl (.defnDecl hetVal)
  addDecl (.defnDecl baseVal)
  modifyEnv (Meta.markMatcherLike · het)`
    : `  for n in [left, right].map (·.str "elim") do
    unless (← getEnv).contains n do continue
    modifyEnv (Elab.Term.elabAsElim.ext.addEntry (asyncDecl := n) · n)`
}`;

const SAFE = {
  forgedGenuine: [0, forgeBlock({})],
  forgedMatcher: [1, forgeBlock({ matcher: true })],
  recursive: [
    0,
    `mutual
inductive Even where
  | zero
  | next (o : Odd)
inductive Odd where
  | one
  | next (e : Even)
end
inductive Rose (α : Type u) where
  | leaf (a : α)
  | node (kids : List (Rose α))
inductive Chain (α : Type u) : Nat → Type u where
  | nil : Chain α 0
  | cons (x : α) (n : Nat) (rest : Chain α n) : Chain α (n + 1)`,
  ],
  parametric: [
    1,
    `inductive Param (α : Type) where\n${constructors("(x : α)", "")}\nderiving DecidableEq`,
  ],
  indexed: [
    1,
    `inductive Indexed : Nat → Type where\n${constructors("(n : Nat) (b : Bool)", " : Indexed n")}\nderiving DecidableEq`,
  ],
  enumeration: [
    0,
    `inductive Enum where\n${constructors("", "")}\nderiving DecidableEq`,
  ],
  tactic: [
    0,
    `def Low (n : Nat) : Prop := n < 3
instance (n : Nat) : Decidable (Low n) := by unfold Low; infer_instance`,
  ],
  predicate: [
    0,
    `def Low (n : Nat) : Prop := n < 3
instance lowPred : DecidablePred Low := fun n => inferInstanceAs (Decidable (n < 3))`,
  ],
  relation: [
    0,
    `def Near (a b : Nat) : Prop := a < b + 2
instance : DecidableRel Near := fun a b => inferInstanceAs (Decidable (a < b + 2))`,
  ],
  equality: [
    0,
    `structure Box where
  size : Nat
instance boxEq : DecidableEq Box := fun ⟨a⟩ ⟨b⟩ =>
  if h : a = b then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)`,
  ],
  conditional: [
    0,
    `instance both {α : Type u} [DecidableEq α] {p : Prop} [Decidable p] (a b : α) : Decidable (a = b ∧ p) := inferInstance`,
  ],
} as const;
const SAFE_KEYS = [
  "forgedGenuine",
  "forgedMatcher",
  "recursive",
  "parametric",
  "indexed",
  "enumeration",
  "tactic",
  "predicate",
  "relation",
  "equality",
  "conditional",
] as const satisfies ReadonlyArray<keyof typeof SAFE>;

const INST = "Lean.Meta.instanceExtension";
const ELIM = "Lean.Elab.Term.elabAsElim";
const LIKE = "Lean.Meta.matcherLikeExt";
const PAIR = `inductive Pair where
  | left (n : Nat)
  | right (b : Bool)`;
const FACT = `def Fact (n : Nat) : Prop := n = n
@[instance_reducible] def fact {α : Type u} [DecidableEq α] (a : α) (n : Nat) [Inhabited α] : Decidable (Fact n ∧ a = a) := isTrue ⟨rfl, rfl⟩
instance other (n : Nat) : Decidable (Fact n) := isTrue rfl`;
const forgeInstance = (change: string, kind = ".global") =>
  `${FACT}
run_meta
  let ns ← getCurrNamespace
  let env ← getEnv
  Meta.addInstance (ns ++ \`fact) .global 1000
  let some e := (Meta.instanceExtension.getState (← getEnv)).instanceNames.find? (ns ++ \`fact) | throwError "missing"
  setEnv env
  Meta.instanceExtension.add ${change} ${kind}`;
const tagInstance = (decl: string) =>
  `run_meta Meta.addInstance ((← getCurrNamespace) ++ \`${decl}) .global 1000`;
const TAGS = {
  like: "modifyEnv (Meta.markMatcherLike · het)",
  likeBase: "modifyEnv (Meta.markMatcherLike · base)",
  elim: "modifyEnv (Elab.Term.elabAsElim.ext.addEntry (asyncDecl := base) · base)",
} as const;
const forgeMatcher = ({
  ind = "Pair",
  het = "v",
  base = "v",
  tags = ["like"],
  scoped = true,
}: {
  readonly ind?: string;
  readonly het?: string;
  readonly base?: string;
  readonly tags?: ReadonlyArray<keyof typeof TAGS>;
  readonly scoped?: boolean;
}) =>
  `${PAIR}
run_meta
  let ind ← resolveGlobalConstNoOverload (mkIdent \`${ind})
  let plain := ind.str "match_on_same_ctor"
  let base ← ${scoped ? "withFreshMacroScope (MonadQuotation.addMacroScope plain)" : "pure plain"}
  let het := base.modifyBase (.str · "het")
  let (hetVal, baseVal) ← withoutModifyingEnv do
    mkCasesOnSameCtor base ind
    let .defnInfo h ← getConstInfo het | throwError "missing"
    let .defnInfo b ← getConstInfo base | throwError "missing"
    return (h, b)
  let alterHet (v : DefinitionVal) : DefinitionVal := ${het}
  let alterBase (v : DefinitionVal) : DefinitionVal := ${base}
  addDecl (.defnDecl (alterHet hetVal))
  addDecl (.defnDecl (alterBase baseVal))
  ${Arr.join(
    Arr.map(tags, (tag) => TAGS[tag]),
    "\n  "
  )}`;

const scopedCopy = (decl: string) =>
  `${PAIR}
deriving DecidableEq
run_meta
  let some e := (Meta.instanceExtension.getState (← getEnv)).instanceNames.find? ((← getCurrNamespace) ++ \`${decl}) | throwError "missing"
  Meta.instanceExtension.add e .scoped`;
const ELIM_USER = `@[elab_as_elim] def pick {motive : Nat → Sort u} (all : ∀ n, motive n) (n : Nat) : motive n := all n`;

type Phase = "structural" | "rebuilt";
interface Hostile {
  readonly extension: string;
  readonly phase: Phase;
  readonly source: string;
  readonly mode?: "raw";
}
const MDATA_VALUE = "{ v with value := .mdata {} v.value }";
const HOSTILE = {
  instClass: {
    extension: INST,
    phase: "structural",
    source: `structure Odd where
  size : Nat
def odd : LE Odd := ⟨fun _ y => y.size = 1⟩
run_meta
  let g := (← getCurrNamespace) ++ \`odd
  Meta.instanceExtension.add { keys := #[.const \`\`Decidable 1], val := mkConst g, priority := 1000, globalName? := g, synthOrder := #[], attrKind := .global }`,
  },
  instHead: {
    extension: INST,
    phase: "structural",
    source: forgeInstance("{ e with keys := #[.const ``LE 2] }"),
  },
  instImported: {
    extension: INST,
    phase: "structural",
    source: "run_meta Meta.addInstance ``instDecidableTrue .global 1000",
  },
  instOpaque: {
    extension: INST,
    phase: "structural",
    source: `opaque sealed : Decidable (1 = 1) := isTrue rfl\n${tagInstance("sealed")}`,
  },
  instUnsafe: {
    extension: INST,
    phase: "structural",
    source: `unsafe def loose : Decidable (1 = 1) := isTrue rfl\n${tagInstance("loose")}`,
  },
  instPrivate: {
    extension: INST,
    phase: "structural",
    source:
      "private instance concealed (n : Nat) : Decidable (n + 0 = n) := isTrue rfl",
  },
  instPrivateType: {
    extension: INST,
    phase: "structural",
    source: "private inductive Hidden where\n  | left\n  | right (n : Nat)",
  },
  instPriority: {
    extension: INST,
    phase: "structural",
    source: `${FACT}\ninstance (priority := 900) urgent (n : Nat) : Decidable (Fact (n + 1)) := isTrue rfl`,
  },
  instScoped: {
    extension: INST,
    phase: "structural",
    source: forgeInstance("e", ".scoped"),
  },
  instScopedDerived: {
    extension: INST,
    phase: "structural",
    source: scopedCopy("instDecidableEqPair"),
  },
  instScopedSizeOf: {
    extension: INST,
    phase: "structural",
    source: scopedCopy("Pair._sizeOf_inst"),
  },
  instScopedDerivedRaw: {
    extension: INST,
    phase: "rebuilt",
    source: scopedCopy("instDecidableEqPair"),
    mode: "raw",
  },
  instScopedSizeOfRaw: {
    extension: INST,
    phase: "rebuilt",
    source: scopedCopy("Pair._sizeOf_inst"),
    mode: "raw",
  },
  elimNamed: {
    extension: ELIM,
    phase: "rebuilt",
    source: `run_meta
  let pair := (← getCurrNamespace) ++ \`Pair
  let nat := mkConst \`\`Nat
  let ctor (s : String) : Constructor := { name := pair.str s, type := .forallE \`n nat (mkConst pair) .default }
  addDecl (.inductDecl [] 0 [{ name := pair, type := .sort 1, ctors := [ctor "left", ctor "right"] }] false)
  let n := (pair.str "left").str "elim"
  addDecl (.defnDecl { name := n, levelParams := [], type := nat, value := mkNatLit 0, hints := .abbrev, safety := .safe })
  modifyEnv (Elab.Term.elabAsElim.ext.addEntry (asyncDecl := n) · n)`,
  },
  elimValue: {
    extension: ELIM,
    phase: "rebuilt",
    source: forgeBlock({ target: "left.elim" }),
  },
  elimSibling: {
    extension: ELIM,
    phase: "rebuilt",
    source: forgeBlock({ target: "right.elim" }),
  },
  elimMissing: {
    extension: ELIM,
    phase: "rebuilt",
    source: forgeBlock({ dropped: "right.elim" }),
  },
  elimType: {
    extension: ELIM,
    phase: "rebuilt",
    source: forgeBlock({
      target: "left.elim",
      change: "{ v with type := .mdata {} v.type }",
    }),
  },
  elimLevels: {
    extension: ELIM,
    phase: "rebuilt",
    source: forgeBlock({
      target: "left.elim",
      change: "{ v with levelParams := v.levelParams ++ [`extra] }",
    }),
  },
  elimSafety: {
    extension: ELIM,
    phase: "rebuilt",
    source: forgeBlock({
      target: "left.elim",
      change: "{ v with safety := .unsafe }",
    }),
  },
  elimCases: {
    extension: ELIM,
    phase: "rebuilt",
    source: forgeBlock({ target: "casesOn" }),
  },
  elimIndex: {
    extension: ELIM,
    phase: "rebuilt",
    source: forgeBlock({ target: "ctorIdx" }),
  },
  elimMotive: {
    extension: ELIM,
    phase: "rebuilt",
    source: forgeBlock({ target: "ctorElimType" }),
  },
  elimShared: {
    extension: ELIM,
    phase: "rebuilt",
    source: forgeBlock({ target: "ctorElim" }),
  },
  elimUserRaw: {
    extension: ELIM,
    phase: "rebuilt",
    source: ELIM_USER,
    mode: "raw",
  },
  likeHelper: {
    extension: LIKE,
    phase: "rebuilt",
    source: forgeBlock({ target: "ctorElim", matcher: true }),
  },
  instKind: {
    extension: INST,
    phase: "structural",
    source: forgeInstance("{ e with attrKind := .local }"),
  },
  instValue: {
    extension: INST,
    phase: "structural",
    source: forgeInstance("{ e with val := mkConst (ns ++ `other) }"),
  },
  instKeys: {
    extension: INST,
    phase: "rebuilt",
    source: forgeInstance("{ e with keys := #[.const ``Decidable 1, .star] }"),
  },
  instOrder: {
    extension: INST,
    phase: "rebuilt",
    source: forgeInstance("{ e with synthOrder := e.synthOrder.reverse }"),
  },
  instLevels: {
    extension: INST,
    phase: "rebuilt",
    source: forgeInstance("{ e with val := mkConst (ns ++ `fact) [1] }"),
  },
  instDerivedKind: {
    extension: INST,
    phase: "rebuilt",
    source: `${PAIR}
deriving DecidableEq
run_meta
  let some e := (Meta.instanceExtension.getState (← getEnv)).instanceNames.find? ((← getCurrNamespace) ++ \`instDecidableEqPair) | throwError "missing"
  Meta.instanceExtension.add { e with attrKind := .local }`,
  },
  elimUser: {
    extension: ELIM,
    phase: "structural",
    source: ELIM_USER,
  },
  likeUser: {
    extension: LIKE,
    phase: "structural",
    source: `def plain (n : Nat) : Nat := n
run_meta modifyEnv (Meta.markMatcherLike · ((← getCurrNamespace) ++ \`plain))`,
  },
  likeBase: {
    extension: LIKE,
    phase: "structural",
    source: forgeMatcher({ tags: ["likeBase"] }),
  },
  likeUnscoped: {
    extension: LIKE,
    phase: "structural",
    source: forgeMatcher({ scoped: false }),
  },
  likeForeign: {
    extension: LIKE,
    phase: "structural",
    source: forgeMatcher({ ind: "Nat" }),
  },
  likeUnsafe: {
    extension: LIKE,
    phase: "structural",
    source: forgeMatcher({
      het: "{ v with safety := .unsafe }",
      base: "{ v with safety := .unsafe }",
    }),
  },
  likeValue: {
    extension: LIKE,
    phase: "rebuilt",
    source: forgeMatcher({ het: MDATA_VALUE }),
  },
  likeType: {
    extension: LIKE,
    phase: "rebuilt",
    source: forgeMatcher({
      het: "{ v with type := .mdata {} v.type }",
    }),
  },
  likeLevels: {
    extension: LIKE,
    phase: "rebuilt",
    source: forgeMatcher({
      base: "{ v with levelParams := v.levelParams ++ [`extra] }",
    }),
  },
  likeBody: {
    extension: LIKE,
    phase: "rebuilt",
    source: forgeMatcher({ base: MDATA_VALUE }),
  },
  elimBody: {
    extension: ELIM,
    phase: "rebuilt",
    source: forgeMatcher({ base: MDATA_VALUE, tags: ["elim"] }),
  },
} as const satisfies Record<string, Hostile>;
const HOSTILE_KEYS = [
  "instClass",
  "instHead",
  "instImported",
  "instOpaque",
  "instUnsafe",
  "instPrivate",
  "instPrivateType",
  "instPriority",
  "instScoped",
  "instScopedDerived",
  "instScopedSizeOf",
  "instScopedDerivedRaw",
  "instScopedSizeOfRaw",
  "elimNamed",
  "elimValue",
  "elimSibling",
  "elimMissing",
  "elimType",
  "elimLevels",
  "elimSafety",
  "elimCases",
  "elimIndex",
  "elimMotive",
  "elimShared",
  "elimUserRaw",
  "likeHelper",
  "instKind",
  "instValue",
  "instKeys",
  "instOrder",
  "instLevels",
  "instDerivedKind",
  "elimUser",
  "likeUser",
  "likeBase",
  "likeUnscoped",
  "likeForeign",
  "likeUnsafe",
  "likeValue",
  "likeType",
  "likeLevels",
  "likeBody",
  "elimBody",
] as const satisfies ReadonlyArray<keyof typeof HOSTILE>;

const outcomeOf = (line: string) => {
  const accepted = /^accepted (\d+)$/u.exec(line)?.[1];
  if (accepted !== undefined) return `accepted ${accepted}`;
  const rebuilt =
    /^olean-extension Case\d+: ([\w.]+) entry for ".+" differs from the entry Lean builds$/u.exec(
      line
    )?.[1];
  if (rebuilt !== undefined) return `rebuilt ${rebuilt}`;
  const structural =
    /^olean-extension Case\d+: ([\w.]+) \(not an? .+: ".+"\)$/u.exec(line)?.[1];
  return structural === undefined ? line : `structural ${structural}`;
};

it.live(
  "admits generated matchers and Decidable instances only when they equal what Lean rebuilds",
  () =>
    Effect.scoped(
      Effect.gen(function* () {
        const root = yield* Effect.acquireRelease(
          Effect.sync(() =>
            fs.realpathSync(
              fs.mkdtempSync(path.join(os.tmpdir(), "generated-entry-"))
            )
          ),
          (dir) =>
            Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
        );
        const lean = (args: ReadonlyArray<string>) =>
          Effect.tryPromise(() =>
            exec(LEAN, ["-j1", ...args], {
              cwd: root,
              env: { PATH: path.dirname(LEAN), LEAN_PATH: root },
            })
          );
        const drawn = drawTapeRuns({ seed: 0x264, runs: 5, gen: genShape });
        const matchers = ({ fields, classes }: Shape) =>
          `accepted ${String(fields.length >= LINEAR_FROM ? classes.length : 0)}`;
        const cases: ReadonlyArray<readonly [string, string, "raw"?]> = [
          ...Arr.map(
            drawn,
            ({ value }) => [wide(value), matchers(value)] as const
          ),
          ...Arr.map(
            SAFE_KEYS,
            (key) => [SAFE[key][1], `accepted ${String(SAFE[key][0])}`] as const
          ),
          ...Arr.map(HOSTILE_KEYS, (key) => {
            const item: Hostile = HOSTILE[key];
            const expected = `${item.phase} ${item.extension}`;
            return item.mode === undefined
              ? ([item.source, expected] as const)
              : ([item.source, expected, item.mode] as const);
          }),
        ];
        const names = Arr.map(cases, (_, i) => `Case${String(i)}`);
        for (const [i, [text, , mode]] of cases.entries()) {
          fs.writeFileSync(
            path.join(root, `Case${String(i)}.mode`),
            mode ?? "checked"
          );
          fs.writeFileSync(
            path.join(root, `Case${String(i)}.lean`),
            `import Lean\nopen Lean\nuniverse u\nnamespace Case${String(i)}\n${text}\nend Case${String(i)}\n`
          );
        }
        fs.writeFileSync(
          path.join(root, "cases.txt"),
          `${Arr.join(names, "\n")}\n`
        );
        fs.writeFileSync(
          path.join(root, "Inspector.lean"),
          Str.replace(
            "def main : IO Unit",
            "def inspectorMain : IO Unit"
          )(OLEAN_INSPECTOR)
        );
        fs.writeFileSync(path.join(root, "Builder.lean"), BUILDER);
        fs.writeFileSync(path.join(root, "Runner.lean"), RUNNER);
        yield* Effect.all(
          [
            lean(["-o", "Inspector.olean", "Inspector.lean"]),
            lean(["Builder.lean"]),
          ],
          { concurrency: 2 }
        );
        const { stdout } = yield* lean(["--run", "Runner.lean", ...names]);
        const outcomes = Arr.map(Str.split("\n")(Str.trim(stdout)), outcomeOf);
        yield* replayTapeRuns({
          drawn,
          gen: genShape,
          prop: (shape, run) =>
            Effect.sync(() =>
              assert.strictEqual(outcomes[run], matchers(shape), wide(shape))
            ),
        });
        assert.deepStrictEqual(
          outcomes,
          Arr.map(cases, ([, expected]) => expected)
        );
      })
    ),
  TIMEOUT
);
