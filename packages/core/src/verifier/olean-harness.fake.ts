import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";
import * as Predicate from "effect/Predicate";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import type { Sha256Digest } from "../contract/text-primitives.ts";
import { runStrictLeanAudit } from "./lean-runner.ts";
import * as LeanServices from "./lean-services.fake.ts";
import { makeLeanDriverCache } from "./sandbox/driver-cache.ts";
import {
  KERNEL_PIN,
  type LeanDriverCache,
  type LeanPolicyConfig,
  type SandboxMode,
  type VerifierDiagnosticCode,
  type VerifierError,
} from "./types.ts";

const elan = process.env.ELAN_HOME;
export const LEAN = path.join(
  elan !== undefined && elan !== "" ? elan : path.join(os.homedir(), ".elan"),
  KERNEL_PIN.elanBinDir,
  "lean"
);

const FORGE_RANGE = ["Lean.DeclarationRange"];
const FORGE_SIMP = ["Lean.Meta.Tactic.Simp.Attr"];
const FORGE_INST = ["Lean.Meta.Instances"];

const forger = (
  names: string,
  type: string,
  value: string,
  extraImports: ReadonlyArray<string> = []
) => {
  const imports = Arr.join(
    Arr.map(["Lean.Environment", ...extraImports], (m) => `import ${m}`),
    "\n"
  );
  return `${imports}
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := \`Init }] {} (loadExts := false)
  let decls := ([${names}] : List Name).map fun name => Declaration.thmDecl
    { name, levelParams := [], type := mkConst \`\`${type}, value := mkConst \`\`${value} }
  let mut out := env.setMainModule \`Dep
  for decl in decls do
    match out.addDeclCore 0 1000 decl none (doCheck := false) with
    | .ok next => out := next
    | .error _ => throw <| IO.userError "forge failed"
  writeModule out args.head!
`;
};
const SCOPED =
  '.num (.str (.str (.num (.str (.str `Dep.helper "_@") "Dep") 7) "_hygCtx") "_hyg") 3';
const FORGERS = {
  hygienic: forger(`${SCOPED}, .str (${SCOPED}) "eq_1"`, "True", "True.intro"),
  forged: Str.replace(
    "  writeModule",
    "  out := declRangeExt.insert out `Dep.forged default\n  writeModule"
  )(forger("`Dep.forged", "False", "True.intro", FORGE_RANGE)),
  withoutRange: forger("`Dep.fact", "True", "True.intro"),
  misindexed: Str.replace(
    "  writeModule",
    `  out := Meta.simpExtension.addEntry out (.thm
    { keys := #[.const \`\`Nat 0], proof := mkConst \`Dep.fact, origin := .decl \`Dep.fact, rfl := false })
  writeModule`
  )(forger("`Dep.fact", "True", "True.intro", FORGE_SIMP)),
  misordered: Str.replace(
    "  writeModule",
    `  out := Meta.instanceExtension.addEntry out
    { keys := #[.const \`\`Decidable 1, .const \`\`True 0], val := mkConst \`Dep.fact, priority := 1000,
      globalName? := \`Dep.fact, synthOrder := #[0], attrKind := .global }
  writeModule`
  )(
    Str.replace(
      ".thmDecl\n    { name",
      ".defnDecl\n    { hints := .abbrev, safety := .safe, name"
    )(
      Str.replace(
        "type := mkConst ``Decidable",
        "type := mkApp (mkConst ``Decidable) (mkConst ``True)"
      )(forger("`Dep.fact", "Decidable", "instDecidableTrue", FORGE_INST))
    )
  ),
  misnamed: forger(
    '.num (.str (.str `Dep "a,Main.ok") "_hyg") 1',
    "True",
    "True.intro"
  ),
};
const BASE = `def Dep.twice (n : Nat) : Nat := n + n
theorem Dep.twice_eq (n : Nat) : Dep.twice n = 2 * n := by unfold Dep.twice; omega
`;
const PICK = "noncomputable def Dep.pick : Nat := Classical.choice ⟨0⟩\n";
const TOP = "import Dep.Base\ntheorem Dep.four : Dep.twice 2 = 4 := rfl\n";
const DEPS = {
  honest: { "Dep.Base": BASE, Dep: TOP },
  swapped: {
    "Dep.Base": Str.replace("n + n", "n + n + 0")(BASE),
    Dep: TOP,
  },
  axiomatic: { Dep: "axiom Dep.gift : 1 = 2\n" },
  opaque: { Dep: "opaque Dep.sealed : Nat\n" },
  vacuous: { Dep: "theorem Dep.hollow (h : False) : 1 = 2 := h.elim\n" },
  choosing: {
    Dep: `${PICK}def Dep.ghost (n : Nat) (_h : n = Dep.pick) : Nat := n\n`,
  },
  inlined: {
    Dep: `${PICK}noncomputable def Dep.run._unsafe_rec : Nat := Dep.pick
@[macro_inline] def Dep.run (n : Nat) (_h : n = Dep.pick) : Nat := n\n`,
  },
  specification: {
    Dep: `${PICK}def Dep.Safe (n : Nat) : Prop := Dep.pick = n
@[simp] theorem Dep.safe_iff (n : Nat) : Dep.Safe n ↔ Dep.pick = n := Iff.rfl
@[simp] theorem Dep.add_zero (n : Nat) : n + 0 = n := rfl\n`,
  },
  notation: {
    Dep: 'notation "⟪" x "⟫" => Nat.succ x\ntheorem Dep.fine : ⟪1⟫ = 2 := rfl\n',
  },
  tactic: {
    Dep: 'macro "finish" : tactic => `(tactic| rfl)\ntheorem Dep.fine : 1 = 1 := by finish\n',
  },
  metaprogram: {
    Dep: "import Lean.Elab.Term\ntheorem Dep.fine : 1 = 1 := rfl\n",
  },
  simpDefinition: {
    Dep: "@[simp] def Dep.twice (n : Nat) : Nat := n + n\ntheorem Dep.fine : Dep.twice 1 = 2 := rfl\n",
  },
  misnamed: {},
  misindexed: {},
  misordered: {},
  hygienic: {},
  initializer: {
    Dep: 'initialize throw (IO.userError "initializer executed")\n',
  },
  moduleSystem: { Dep: "module\npublic theorem Dep.fine : 1 = 1 := rfl\n" },
  stowaway: {
    Other: "theorem Other.fine : 1 = 1 := rfl\n",
    Dep: "import Other\ntheorem Dep.fine : 1 = 1 := rfl\n",
  },
  tactics: {
    "Dep.Syntax": `import Lean
open Lean Elab Tactic
initialize do
  let args := (← IO.FS.readFile "/proc/self/cmdline").splitOn (String.singleton (Char.ofNat 0))
  if args.contains "audit" then throw (IO.userError "library code ran in the audit")
syntax "⟪" term "⟫" : term
macro_rules | \`(⟪ $x ⟫) => \`(Nat.succ $x)
elab "finish" : tactic => do evalTactic (← \`(tactic| first | rfl | omega))
partial def Dep.spin (n : Nat) : Nat := Dep.spin (n + 1)
theorem Dep.hollow (h : False) : 1 = 2 := h.elim
`,
    Dep: `import Dep.Syntax
def Dep.twice (n : Nat) : Nat := ⟪n⟫ + n - 1
@[simp] theorem Dep.twice_eq (n : Nat) : Dep.twice n = 2 * n := by
  unfold Dep.twice; omega
`,
  },
  modular: {
    Dep: `module
public meta import Lean
public section
open Lean Elab Tactic
meta initialize do
  let args := (← IO.FS.readFile "/proc/self/cmdline").splitOn (String.singleton (Char.ofNat 0))
  if args.contains "audit" then throw (IO.userError "library code ran in the audit")
elab "finish" : tactic => do evalTactic (← \`(tactic| first | rfl | omega))
theorem Dep.fine : 1 = 1 := rfl
`,
  },
  layered: {
    Dep: "import Lean\ntheorem Dep.fine : 1 = 1 := rfl\n",
    Plain: "import Dep\ntheorem Plain.fine : 1 = 1 := rfl\n",
    Upper: "import Plain\ntheorem Upper.fine : 1 = 1 := rfl\n",
  },
  tampering: {
    Dep: `import Lean
initialize do
  if ← System.FilePath.pathExists "Main.lean" then
    IO.FS.createDirAll "Init"
    IO.FS.writeFile "Init/Prelude.olean" ""
theorem Dep.fine : 1 = 1 := rfl
`,
  },
  coded: {
    Dep: "@[noinline] def Dep.secret : Nat := (List.range 42).length - 1\n",
  },
  codedModule: {
    Dep: "module\npublic section\n@[noinline] def Dep.secret : Nat := (List.range 42).length - 1\n",
  },
  gifted: {
    Dep: `import Lean
axiom Dep.gift : 1 = 2
theorem Dep.far : ∃ n : Nat, 3 < n := absurd Dep.gift (by decide)
`,
  },
  unproved: {
    Dep: `import Lean
theorem Dep.gap : 1 = 2 := sorry
`,
  },
  aeneas: { Aeneas: "theorem Aeneas.fine : 1 = 1 := rfl\n" },
  forged: {},
  withoutRange: {},
  forgedParent: {},
} as const satisfies Record<string, Readonly<Record<string, string>>>;
export type Dep = keyof typeof DEPS;

export const rel = ({ m, ext }: { readonly m: string; readonly ext: string }) =>
  `${Str.replaceAll(".", "/")(m)}.${ext}`;
const write = (file: string, text: string) => {
  fs.mkdirSync(path.dirname(file), { recursive: true });
  fs.writeFileSync(file, text);
};
export const compile = ({
  root,
  dep,
}: {
  readonly root: string;
  readonly dep: Dep;
}) => {
  const dir = path.join(root, "deps", dep);
  fs.mkdirSync(dir, { recursive: true });
  const built = (steps: ReadonlyArray<ReadonlyArray<string>>) =>
    LeanServices.buildFixture({ lean: LEAN, cwd: dir, steps });
  const forge = (name: keyof typeof FORGERS) => {
    const forgery = path.join(root, "forgeries", dep);
    write(path.join(forgery, `${name}.lean`), FORGERS[name]);
    return Effect.andThen(
      LeanServices.buildFixture({
        lean: LEAN,
        cwd: forgery,
        steps: [["--run", `${name}.lean`, "Dep.olean"]],
      }),
      Effect.sync(() => {
        fs.copyFileSync(
          path.join(forgery, "Dep.olean"),
          path.join(dir, "Dep.olean")
        );
      })
    );
  };
  if (dep === "forgedParent") {
    write(
      path.join(dir, "Dep", "Child.lean"),
      "theorem Dep.Child.ok : 1 = 1 := rfl\n"
    );
    return Effect.andThen(
      forge("forged"),
      built([["-o", "Dep/Child.olean", "Dep/Child.lean"]])
    );
  }
  if (
    dep === "forged" ||
    dep === "withoutRange" ||
    dep === "misnamed" ||
    dep === "misindexed" ||
    dep === "misordered" ||
    dep === "hygienic"
  )
    return forge(dep);
  const modules = Rec.toEntries<string, string>(DEPS[dep]);
  for (const [m, text] of modules)
    write(path.join(dir, rel({ m, ext: "lean" })), text);
  return built(
    Arr.map(modules, ([m]) => [
      "-o",
      rel({ m, ext: "olean" }),
      rel({ m, ext: "lean" }),
    ])
  );
};
export const project = ({
  root,
  name,
  files,
}: {
  readonly root: string;
  readonly name: string;
  readonly files: Record<string, string>;
}) => {
  const dir = path.join(root, "projects", name);
  for (const [m, text] of Rec.toEntries(files))
    write(path.join(dir, rel({ m, ext: "lean" })), text);
  return dir;
};

const buildHostServices = () => Layer.build(LeanServices.layer);
type HostServices = Effect.Success<ReturnType<typeof buildHostServices>>;
const CACHE_SERVICES = new WeakMap<LeanDriverCache, HostServices>();

export const withFixture = <A, E, R>({
  deps,
  run,
}: {
  readonly deps: ReadonlyArray<Dep>;
  readonly run: (
    root: string,
    cache: LeanDriverCache
  ) => Effect.Effect<A, E, R>;
}) =>
  Effect.scoped(
    Effect.gen(function* () {
      const root = yield* Effect.acquireRelease(
        Effect.sync(() =>
          fs.realpathSync(
            fs.mkdtempSync(path.join(os.tmpdir(), "olean-reuse-"))
          )
        ),
        (d) => Effect.sync(() => fs.rmSync(d, { recursive: true, force: true }))
      );
      const cache = yield* Effect.acquireRelease(
        Effect.sync(() => makeLeanDriverCache()),
        (c) =>
          Effect.sync(() => {
            CACHE_SERVICES.delete(c);
            c.dispose();
          })
      );
      CACHE_SERVICES.set(cache, yield* buildHostServices());
      yield* Effect.forEach(deps, (dep) => compile({ root, dep }), {
        concurrency: process.env["FORMAL_MUTANT_PLAN"] !== undefined ? 2 : 4,
        discard: true,
      });
      return yield* run(root, cache);
    })
  );

export const observed = (beforeSpawn: (args: ReadonlyArray<string>) => void) =>
  Layer.effect(
    CPS.ChildProcessSpawner,
    Effect.map(CPS.ChildProcessSpawner, (real) =>
      CPS.make((command) =>
        Effect.suspend(() => {
          if (command._tag === "StandardCommand")
            beforeSpawn(Arr.filter(command.args, Predicate.isString));
          return real.spawn(command);
        })
      )
    )
  );

export const auditOnce = (i: {
  readonly dir: string;
  readonly cache: LeanDriverCache;
  readonly specHash?: Sha256Digest;
  readonly config?: LeanPolicyConfig;
  readonly sandboxMode?: SandboxMode;
  readonly memoryMaxMiB?: number;
  readonly expectedAxioms?: ReadonlyArray<string>;
  readonly beforeSpawn?: (args: ReadonlyArray<string>) => void;
}) => {
  const run = Effect.map(
    runStrictLeanAudit({
      config: {
        projectDir: i.dir,
        workspaceDir: i.dir,
        driverCache: i.cache,
        sandboxMode: i.sandboxMode ?? "strict",
        ...(i.memoryMaxMiB === undefined
          ? {}
          : { memoryMaxMiB: i.memoryMaxMiB }),
        expectedAxioms: i.expectedAxioms ?? [],
        ...i.config,
      },
      request: {
        moduleName: "Main",
        specHash: i.specHash ?? "unpinned",
        sourcePath: "Main.lean",
      },
    }),
    (report) => report.receipt
  );
  const base =
    i.beforeSpawn === undefined
      ? run
      : run.pipe(Effect.provide(observed(i.beforeSpawn)));
  const shared = CACHE_SERVICES.get(i.cache);
  return Effect.result(
    shared === undefined
      ? base.pipe(Effect.provide(LeanServices.layer))
      : Effect.provideContext(base, shared)
  );
};
const CHECKER_CRASH =
  /^(?:leanchecker|kernel replay) failed: (?:Exited \(code (?:132|134|135|136|139)\)|Signaled \((?:SIGILL|SIGABRT|SIGBUS|SIGFPE|SIGSEGV)\))$/u;
export const settled = <A, R>(
  run: Effect.Effect<Result.Result<A, VerifierError>, never, R>
) =>
  run.pipe(
    Effect.repeat({
      times: 4,
      while: (result) =>
        Result.isFailure(result) && CHECKER_CRASH.test(result.failure.message),
    })
  );
export const audit = (input: Parameters<typeof auditOnce>[0]) =>
  settled(auditOnce(input));
type Audited = Effect.Success<ReturnType<typeof audit>>;

export const refused = ({
  result,
  code,
  message,
  label,
}: {
  readonly result: Audited;
  readonly code: VerifierDiagnosticCode;
  readonly message: RegExp;
  readonly label: string;
}) => {
  assert.isTrue(Result.isFailure(result), label);
  if (Result.isSuccess(result)) return "";
  assert.strictEqual(
    result.failure.code,
    code,
    `${label} ${result.failure.message}`
  );
  assert.match(result.failure.message, message, label);
  return result.failure.message;
};
export const accepted = ({
  result,
  label,
}: {
  readonly result: Audited;
  readonly label: string;
}) => {
  assert.isTrue(Result.isSuccess(result), `${label} ${JSON.stringify(result)}`);
  return Effect.fromResult(result);
};

export const LINES = 5;
export const source = (theorems: number) =>
  `${Arr.join(
    Arr.makeBy(
      theorems,
      (i) => `theorem Main.t${String(i)}\n  :\n  True\n  :=\n  True.intro`
    ),
    "\n"
  )}\n`;
