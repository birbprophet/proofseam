import { execFile } from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import { promisify } from "node:util";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Layer from "effect/Layer";
import * as Predicate from "effect/Predicate";
import * as CPS from "effect/process/ChildProcessSpawner";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

export const TIMEOUT = 120_000;
const exec = promisify(execFile);
const elan = process.env.ELAN_HOME;
const LEAN = path.join(
  elan !== undefined && elan !== "" ? elan : path.join(os.homedir(), ".elan"),
  V.KERNEL_PIN.elanBinDir,
  "lean"
);

const FORGER = `import Lean
open Lean
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := \`Init }] {} (loadExts := false)
  let decl := Declaration.thmDecl
    { name := \`Dep.forged, levelParams := [], type := mkConst \`\`False, value := mkConst \`\`True.intro }
  match (env.setMainModule \`Dep).addDeclCore 0 1000 decl none (doCheck := false) with
  | .ok env => writeModule env args.head!
  | .error _ => throw <| IO.userError "forge failed"
`;
const BASE = `def Dep.twice (n : Nat) : Nat := n + n
theorem Dep.twice_eq (n : Nat) : Dep.twice n = 2 * n := by unfold Dep.twice; omega
`;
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
    Dep: "noncomputable def Dep.pick : Nat := Classical.choice ⟨0⟩\n",
  },
  initializer: {
    Dep: 'initialize throw (IO.userError "initializer executed")\n',
  },
  moduleSystem: { Dep: "module\npublic theorem Dep.fine : 1 = 1 := rfl\n" },
  stowaway: {
    Other: "theorem Other.fine : 1 = 1 := rfl\n",
    Dep: "import Other\ntheorem Dep.fine : 1 = 1 := rfl\n",
  },
  aeneas: { Aeneas: "theorem Aeneas.fine : 1 = 1 := rfl\n" },
  forged: {},
} as const satisfies Record<string, Readonly<Record<string, string>>>;
export type Dep = keyof typeof DEPS;
export const DEP_KEYS = [
  "honest",
  "swapped",
  "axiomatic",
  "opaque",
  "vacuous",
  "choosing",
  "initializer",
  "moduleSystem",
  "stowaway",
  "aeneas",
  "forged",
] as const satisfies ReadonlyArray<Dep>;

export const rel = ({ m, ext }: { readonly m: string; readonly ext: string }) =>
  `${Str.replaceAll(".", "/")(m)}.${ext}`;
const write = (file: string, text: string) => {
  fs.mkdirSync(path.dirname(file), { recursive: true });
  fs.writeFileSync(file, text);
};
const lean = (cwd: string, args: ReadonlyArray<string>) =>
  Effect.tryPromise(() =>
    exec(LEAN, ["-j1", ...args], {
      cwd,
      env: { PATH: path.dirname(LEAN), LEAN_PATH: cwd },
    })
  );
const compile = (root: string, dep: Dep) => {
  const dir = path.join(root, "deps", dep);
  fs.mkdirSync(dir, { recursive: true });
  if (dep === "forged") {
    write(path.join(root, "Forger.lean"), FORGER);
    return lean(root, ["--run", "Forger.lean", path.join(dir, "Dep.olean")]);
  }
  return Effect.forEach(
    Rec.toEntries<string, string>(DEPS[dep]),
    ([m, text]) => {
      write(path.join(dir, rel({ m, ext: "lean" })), text);
      return lean(dir, [
        "-o",
        rel({ m, ext: "olean" }),
        rel({ m, ext: "lean" }),
      ]);
    },
    { concurrency: 1, discard: true }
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

export const withFixture = <A, E, R>({
  deps,
  run,
}: {
  readonly deps: ReadonlyArray<Dep>;
  readonly run: (
    root: string,
    cache: V.LeanDriverCache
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
        Effect.sync(() => V.makeLeanDriverCache()),
        (c) => Effect.sync(() => c.dispose())
      );
      yield* Effect.forEach(deps, (dep) => compile(root, dep), {
        concurrency: 4,
        discard: true,
      });
      return yield* run(root, cache);
    })
  );

const observed = (beforeSpawn: (args: ReadonlyArray<string>) => void) =>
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
  readonly cache: V.LeanDriverCache;
  readonly specHash?: C.Sha256Digest;
  readonly config?: V.LeanDependencyConfig;
  readonly sandboxMode?: V.SandboxMode;
  readonly beforeSpawn?: (args: ReadonlyArray<string>) => void;
}) =>
  Effect.gen(function* () {
    const backend = yield* V.VerifierBackend;
    const request = {
      moduleName: "Main",
      specHash: i.specHash ?? "unpinned",
      sourcePath: "Main.lean",
    } as const;
    return yield* backend.verifyModule(request);
  }).pipe(
    Effect.provide(
      V.makeLean4VerifierLayer({
        projectDir: i.dir,
        workspaceDir: i.dir,
        driverCache: i.cache,
        sandboxMode: i.sandboxMode ?? "strict",
        ...i.config,
      }).pipe(
        Layer.provide(observed(i.beforeSpawn ?? (() => {}))),
        Layer.provide(NodeServices.layer)
      )
    ),
    Effect.result
  );
const CHECKER_CRASH = "leanchecker failed: Exited";
export const settled = <A, R>(
  run: Effect.Effect<Result.Result<A, V.VerifierError>, never, R>
) =>
  run.pipe(
    Effect.repeat({
      times: 4,
      while: (result) =>
        Result.isFailure(result) && result.failure.message === CHECKER_CRASH,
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
  readonly code: V.VerifierDiagnosticCode;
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
