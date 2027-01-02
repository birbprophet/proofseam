import { spawn } from "node:child_process";
import { readdirSync } from "node:fs";
import { homedir } from "node:os";
import { delimiter, join } from "node:path";
import { fileURLToPath } from "node:url";

import {
  LAKE_GIT_ENV,
  withLakeWorkspaceLockPromise,
} from "@proofseam/core/realize";
import * as Arr from "effect/Array";
import * as Config from "effect/Config";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import {
  checkPureModules,
  readPureSources,
} from "./kcheck-optimize-gate/realize.ts";

const root = fileURLToPath(new URL("../../../", import.meta.url));
const leanDir = join(root, "lean");
const rustManifest = join(root, "rust", "Cargo.toml");
const kcheck = join(root, "rust", "target", "debug", "proofseam-kcheck");
const timeout = 300_000;
const minTargets = 5000;
const minDecls = 13_000;
const checkerArgs = [
  "--strict-axioms",
  "--allow-axiom",
  "propext",
  "--allow-axiom",
  "Classical.choice",
  "--allow-axiom",
  "Quot.sound",
  "-",
];
const okSummary =
  /^ok format=\S+ lean=\S+ names=\d+ levels=\d+ exprs=\d+ decls=(\d+) axioms=(\d+) defs=\d+ thms=(\d+) opaques=\d+ quots=\d+ inductives=\d+ ctors=\d+ recs=\d+\n$/u;

const readEnv = (key: string, fallback: string): string =>
  Effect.runSync(Config.String(key).pipe(Config.withDefault(fallback)));

const env = {
  ...process.env,
  ...LAKE_GIT_ENV,
  LEAN_NUM_THREADS: "1",
  PATH: `${join(readEnv("ELAN_HOME", join(homedir(), ".elan")), "bin")}${delimiter}${readEnv("PATH", "")}`,
};

type Exit = {
  readonly code: number | null;
  readonly stdout: string;
  readonly stderr: string;
};

const start = (cmd: string, args: ReadonlyArray<string>, cwd: string) =>
  spawn(cmd, [...args], { cwd, env, timeout, stdio: "pipe" });

class ProcessError extends Schema.TaggedError<
  ProcessError,
  { readonly brand: unique symbol }
>()("ProcessError", {
  cause: Schema.Unknown,
}) {}

const finish = (
  child: ReturnType<typeof start>,
  collect = true
): Promise<Exit> =>
  Effect.runPromise(
    Effect.callback<Exit, ProcessError>((resume) => {
      let stdout = "";
      let stderr = "";
      child.stderr.setEncoding("utf8").on("data", (chunk: string) => {
        stderr += chunk;
      });
      if (collect)
        child.stdout.setEncoding("utf8").on("data", (chunk: string) => {
          stdout += chunk;
        });
      child.stdin.on("error", () => undefined);
      child.once("error", (cause) => {
        resume(Effect.fail(ProcessError.make({ cause })));
      });
      child.once("close", (code) => {
        resume(Effect.succeed({ code, stdout, stderr }));
      });
    })
  );

const run = async (
  cmd: string,
  args: ReadonlyArray<string>,
  input = "",
  cwd = leanDir
): Promise<Exit> => {
  const child = start(cmd, args, cwd);
  const exit = finish(child);
  child.stdin.end(input);
  return exit;
};

const requireClean = (label: string, exit: Exit): string => {
  if (exit.code !== 0 || exit.stderr !== "")
    throw new Error(
      `${label} failed (exit ${String(exit.code)}): ${Str.slice(0, 2000)(exit.stderr + exit.stdout)}`
    );
  return exit.stdout;
};

const judge = (exit: Exit, floors: Record<"decls" | "thms", number>) => {
  const summary = requireClean("proofseam-kcheck", exit);
  const match = okSummary.exec(summary);
  if (match === null)
    throw new Error(`unparsable proofseam-kcheck output: ${summary}`);
  const decls = Number(match[1]);
  const axioms = Number(match[2]);
  const thms = Number(match[3]);
  if (!(decls >= floors.decls && thms >= floors.thms))
    throw new Error(
      `too few declarations: decls=${String(decls)} thms=${String(thms)}, need decls>=${String(floors.decls)} thms>=${String(floors.thms)}`
    );
  if (!(axioms <= 3)) throw new Error(`too many axioms: ${String(axioms)}`);
  return Str.trim(summary);
};

const exportArgs = (module: string, names: ReadonlyArray<string>) => [
  "env",
  "leanexport",
  module,
  "--",
  ...names,
];

const buildLean = async (): Promise<void> => {
  const flags =
    readEnv("PROOFSEAM_LEAN_PREBUILT", "") === "1" ? ["--no-build"] : [];
  requireClean(
    "lake build",
    await run("lake", ["build", "--wfail", "proofseam", ...flags])
  );
};

const buildChecker = async (): Promise<void> => {
  const built = await run(
    "cargo",
    [
      "build",
      "--locked",
      "--manifest-path",
      rustManifest,
      "--target-dir",
      join(root, "rust", "target"),
      "-p",
      "proofseam-kcheck",
    ],
    "",
    root
  );
  if (built.code !== 0) throw new Error(`cargo build failed: ${built.stderr}`);
};

const enumerate = `import proofseam
import Lean.CoreM
open Lean
#eval show CoreM Unit from do
  let env ← getEnv
  for (name, info) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? name then
      let owner := env.header.modules[idx.toNat]!.module
      if (\`proofseam).isPrefixOf owner then
        let kind := if info.isUnsafe || info.isPartial then "unsafe"
          else if info matches .thmInfo _ then "thm" else "decl"
        IO.println s!"{owner} {kind} {name}"
`;

const listTargets = async () => {
  await buildLean();
  const listing = requireClean(
    "target enumeration",
    await run("lake", ["env", "lean", "--stdin"], enumerate)
  );
  const constants = Arr.map(Str.split("\n")(Str.trim(listing)), (line) => {
    const [owner, kind, name = "", ...rest] = Str.split(" ")(line);
    if (name === "" || rest.length > 0)
      throw new Error(`unparsable target: ${line}`);
    return { owner, kind, name };
  });
  const escaped = Arr.filter(
    constants,
    ({ kind, name }) =>
      kind === "unsafe" && !/\._(?:impl|unsafe_rec)$/u.test(name)
  );
  if (escaped.length > 0)
    throw new Error(
      `unchecked unsafe declarations: ${Arr.join(
        Arr.map(escaped, ({ name }) => name),
        ", "
      )}`
    );
  const targets = Arr.filter(constants, ({ kind }) => kind !== "unsafe");
  const owners = new Set(Arr.map(targets, ({ owner }) => owner));
  const modules = Arr.map(
    Arr.filter(
      readdirSync(join(leanDir, "proofseam"), {
        encoding: "utf8",
        recursive: true,
      }),
      Str.endsWith(".lean")
    ),
    (file) =>
      `proofseam.${Str.replaceAll(/[\\/]/gu, ".")(Str.slice(0, -5)(file))}`
  );
  const absent = Arr.filter(modules, (module) => !owners.has(module));
  if (modules.length === 0 || absent.length > 0)
    throw new Error(`modules without targets: ${Arr.join(absent, ", ")}`);
  if (targets.length < minTargets)
    throw new Error(
      `too few targets: ${String(targets.length)}, need ${String(minTargets)}`
    );
  return { targets, modules: modules.length };
};

type Target = Awaited<ReturnType<typeof listTargets>>["targets"][number];

const checkLibrary = async (targets: ReadonlyArray<Target>) => {
  const exporter = start(
    "lake",
    exportArgs(
      "proofseam",
      Arr.map(targets, ({ name }) => name)
    ),
    leanDir
  );
  const checker = start(kcheck, checkerArgs, leanDir);
  const exits = Promise.all([finish(exporter, false), finish(checker)]);
  exporter.stdin.end();
  exporter.stdout.pipe(checker.stdin);
  checker.once("close", () => exporter.stdout.destroy());
  const [exported, checked] = await exits;
  const thms = Arr.filter(targets, ({ kind }) => kind === "thm").length;
  if (checked.code === 0) requireClean("leanexport", exported);
  return judge(checked, { decls: Math.max(minDecls, targets.length), thms });
};

const checkRejections = async (targets: ReadonlyArray<Target>) => {
  const sample = Arr.filter(
    targets,
    ({ owner }) => owner === "proofseam.anchor"
  );
  const payload = requireClean(
    "sample leanexport",
    await run(
      "lake",
      exportArgs(
        "proofseam.anchor",
        Arr.map(sample, ({ name }) => name)
      )
    )
  );
  const floors = {
    decls: sample.length,
    thms: Arr.filter(sample, ({ kind }) => kind === "thm").length,
  };
  const check = (input: string) => run(kcheck, checkerArgs, input);
  judge(await check(payload), floors);
  const theorem =
    /^\{"thm":\{"all":\[\d+\],"levelParams":\[\],"name":\d+,"type":(\d+),"value":(\d+)\}\}$/gmu;
  const theorems = Arr.fromIterable(Str.matchAll(payload, theorem));
  const last = theorems.at(-1);
  const other = Option.getOrUndefined(
    Arr.findLast(theorems, (entry) => entry[1] !== last?.[1])
  );
  const lastStart = last?.index;
  if (last === undefined || lastStart === undefined || other === undefined)
    throw new Error("sample export has no theorem pair to tamper with");
  const forged = `${Str.slice(0, lastStart)(payload)}${Str.replace(
    /"value":\d+/u,
    `"value":${other[2] ?? ""}`
  )(last[0])}${Str.slice(lastStart + last[0].length)(payload)}`;
  const nameId = Option.getOrElse(
    Str.match(/^\{"in":\d+,/gmu)(payload),
    () => []
  ).length;
  const axiom = `${payload}{"in":${String(nameId + 1)},"str":{"pre":0,"str":"forged"}}\n{"axiom":{"isUnsafe":false,"levelParams":[],"name":${String(nameId + 1)},"type":${last[1] ?? ""}}}\n`;
  const header = Str.slice(
    0,
    Option.getOrElse(Str.indexOf("\n")(payload), () => -1) + 1
  )(payload);
  const cases = [
    ["empty export", "", 1, /empty NDJSON stream/u],
    ["header-only export", header, 0, /too few declarations: decls=0 /u],
    ["tampered proof", forged, 1, /mismatch/u],
    ["forged axiom", axiom, 3, /disallowed axiom: forged/u],
  ] as const;
  for (const [label, input, code, reason] of cases) {
    if (input === payload) throw new Error(`${label}: export was not modified`);
    const exit = await check(input);
    let rejection = "";
    try {
      judge(exit, floors);
    } catch (error) {
      rejection = Str.trim(String(error));
    }
    if (exit.code !== code || !reason.test(rejection))
      throw new Error(
        `${label} not rejected as expected (exit ${String(exit.code)}): ${rejection}`
      );
    process.stdout.write(
      `kcheck-self-check: rejected ${label}: ${rejection}\n`
    );
  }
};

const requirePureModules = (): string => {
  const report = checkPureModules({ sources: readPureSources(root) });
  if (!report.ok)
    throw new Error(
      `kcheck-core pure modules broke the realize contract: ${Arr.join(
        Arr.map(
          Arr.filter(report.checks, ({ ok }) => !ok),
          ({ detail, name }) => `${name}: ${detail}`
        ),
        "; "
      )}`
    );
  return Arr.join(
    Arr.map(report.checks, ({ detail, name }) => `${name}=${detail}`),
    " | "
  );
};

const readLockTimeoutMs = (): number | undefined => {
  const raw = readEnv("PROOFSEAM_LAKE_LOCK_TIMEOUT_MS", "");
  if (Str.trim(raw) === "") return undefined;
  if (!/^\d+$/u.test(Str.trim(raw)))
    throw new Error(
      `kcheck-self-check: invalid PROOFSEAM_LAKE_LOCK_TIMEOUT_MS=${raw}`
    );
  return Number(Str.trim(raw));
};

process.stdout.write(
  `kcheck-self-check: realize contract ok: ${requirePureModules()}\n`
);

const lockTimeoutMs = readLockTimeoutMs();
const runLocked = <A>(run: () => Promise<A>) =>
  withLakeWorkspaceLockPromise({
    workspaceDir: leanDir,
    ...(lockTimeoutMs === undefined ? {} : { timeoutMs: lockTimeoutMs }),
    run,
  });
const checkerReady = buildChecker();
void checkerReady.catch(() => undefined);
const { targets, modules, summary } = await runLocked(async () => {
  const listed = await listTargets();
  await checkerReady;
  const [checked] = await Promise.all([
    checkLibrary(listed.targets),
    checkRejections(listed.targets),
  ]);
  return { ...listed, summary: checked };
});
process.stdout.write(
  `${summary}\nkcheck-self-check: ok modules=${String(modules)} targets=${String(targets.length)}\n`
);
