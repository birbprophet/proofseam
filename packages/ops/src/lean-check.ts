import { spawn, spawnSync } from "node:child_process";
import {
  accessSync,
  constants,
  existsSync,
  mkdtempSync,
  readdirSync,
  readFileSync,
  realpathSync,
  rmSync,
  statSync,
} from "node:fs";
import { homedir } from "node:os";
import { delimiter, join, relative, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import {
  LAKE_GIT_ENV,
  withLakeWorkspaceLockPromise,
} from "@proofseam/core/realize";
import * as Arr from "effect/Array";
import * as Config from "effect/Config";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import {
  leanAntiSlopFindings,
  leanCheckStaticOps,
  leanHeader,
  parseLakefile,
  rootFile,
} from "./lean-check-static.ts";

export { leanAntiSlopFindings, parseLakefile };

const root = fileURLToPath(new URL("../../../", import.meta.url));
const leanDir = join(root, "lean");
const oleanRoot = join(leanDir, ".lake", "build", "lib", "lean");
const leanToolchain = Str.trim(
  readFileSync(join(leanDir, "lean-toolchain"), "utf8")
);
const readEnv = (key: string): string | undefined =>
  Effect.runSync(
    Config.option(Config.String(key)).pipe(Effect.map(Option.getOrUndefined))
  );

const env = {
  ...process.env,
  ...LAKE_GIT_ENV,
  ELAN_TOOLCHAIN: leanToolchain,
  LEAN_NUM_THREADS: "1",
  PATH: `${join(readEnv("ELAN_HOME") ?? join(homedir(), ".elan"), "bin")}${delimiter}${readEnv("PATH") ?? ""}`,
};

class LeanCheckExit extends Schema.TaggedError<
  LeanCheckExit,
  { readonly brand: unique symbol }
>()("LeanCheckExit", {
  code: Schema.Number,
  detail: Schema.optionalKey(Schema.String),
}) {}

const fail = (detail: string): never => {
  throw LeanCheckExit.make({ code: 1, detail });
};

const readLockTimeoutMs = (): number | undefined => {
  const raw = readEnv("PROOFSEAM_LAKE_LOCK_TIMEOUT_MS");
  if (raw === undefined || Str.trim(raw) === "") return undefined;
  if (!/^\d+$/u.test(Str.trim(raw)))
    fail(`lean:check: invalid PROOFSEAM_LAKE_LOCK_TIMEOUT_MS=${raw}`);
  return Number(Str.trim(raw));
};

const isExecutable = (path: string): boolean => {
  try {
    accessSync(path, constants.X_OK);
    return statSync(path).isFile();
  } catch {
    return false;
  }
};

const requireTool = (name: string): void => {
  const found = Arr.some(
    Str.split(delimiter)(env.PATH),
    (dir) => dir !== "" && isExecutable(join(dir, name))
  );
  if (!found) fail(`lean:check: ${name} unavailable on PATH`);
};

const walk = (dir: string, suffix: string): Array<string> =>
  Arr.flatMap(readdirSync(dir, { withFileTypes: true }), (entry) => {
    const path = join(dir, entry.name);
    if (entry.isDirectory()) return walk(path, suffix);
    return entry.isFile() && Str.endsWith(suffix)(entry.name) ? [path] : [];
  });

class LeanCommandError extends Schema.TaggedError<
  LeanCommandError,
  { readonly brand: unique symbol }
>()("LeanCommandError", {
  message: Schema.String,
  cause: Schema.optionalKey(Schema.Unknown),
}) {}

const capture = (
  cmd: string,
  args: ReadonlyArray<string>,
  input?: string,
  timeout = 0
): Promise<string> =>
  Effect.runPromise(
    Effect.callback<string, LeanCommandError>((resume) => {
      const child = spawn(cmd, [...args], {
        timeout,
        killSignal: "SIGKILL",
        cwd: leanDir,
        env,
        stdio: ["pipe", "pipe", "pipe"],
      });
      let stdout = "";
      let stderr = "";
      child.stdout.setEncoding("utf8");
      child.stderr.setEncoding("utf8");
      child.stdout.on("data", (chunk: string) => {
        stdout += chunk;
      });
      child.stderr.on("data", (chunk: string) => {
        stderr += chunk;
      });
      child.stdin.on("error", () => undefined);
      child.once("error", (error) => {
        resume(
          Effect.fail(
            LeanCommandError.make({ message: error.message, cause: error })
          )
        );
      });
      child.once("close", (code, signal) => {
        if (code === 0) resume(Effect.succeed(stdout));
        else
          resume(
            Effect.fail(
              LeanCommandError.make({
                message: `${cmd} exited with ${signal ?? String(code)}: ${stdout}${stderr}`,
              })
            )
          );
      });
      child.stdin.end(input);
    })
  );

const isMain = (): boolean => {
  const argv1 = process.argv[1];
  if (argv1 === undefined || argv1 === "") return false;
  try {
    return (
      realpathSync(resolve(argv1)) ===
      realpathSync(fileURLToPath(import.meta.url))
    );
  } catch {
    return false;
  }
};

const runMain = async (): Promise<void> => {
  const lakefile = parseLakefile(
    readFileSync(join(leanDir, "lakefile.toml"), "utf8")
  );
  const libRoots = lakefile.roots;
  const exeSrcDirSet = new Set(lakefile.exeSrcDirs);
  const allSources = Arr.sort(
    Arr.filter(
      walk(leanDir, ".lean"),
      (file) =>
        !Arr.contains(Str.split(/[\\/]/u)(relative(leanDir, file)), ".lake")
    ),
    Order.String
  );
  const isExeSource = (file: string): boolean => {
    const parts = Str.split(/[\\/]/u)(relative(leanDir, file));
    return parts.length > 1 && exeSrcDirSet.has(parts[0]);
  };
  const sources = Arr.filter(allSources, (file) => !isExeSource(file));
  const exeSources = Arr.filter(allSources, isExeSource);

  const modules = Arr.map(sources, (file) => {
    const rel = Str.replace(
      /\.lean$/u,
      ""
    )(Str.replaceAll("\\", "/")(relative(leanDir, file)));
    return {
      moduleName: Str.replaceAll("/", ".")(rel),
      olean: join(oleanRoot, `${rel}.olean`),
      rel,
    };
  });

  const exeModules = Arr.map(exeSources, (file) => {
    const parts = Str.split(/[\\/]/u)(relative(leanDir, file));
    const rel = Str.replace(/\.lean$/u, "")(Arr.join(Arr.drop(parts, 1), "/"));
    return {
      moduleName: Str.replaceAll("/", ".")(rel),
      olean: join(oleanRoot, `${rel}.olean`),
      rel,
    };
  });

  const allModules = [...modules, ...exeModules];

  const violations: Array<string> = [
    ...Arr.flatMap(sources, (file, i) => {
      const rel = Str.replaceAll("\\", "/")(relative(root, file));
      return leanAntiSlopFindings({
        file: rel,
        source: readFileSync(file, "utf8"),
        isRoot:
          rootFile.test(rel) ||
          Arr.contains(libRoots, modules[i]?.moduleName ?? ""),
        forbidPlausible: true,
      });
    }),
    ...Arr.flatMap(exeSources, (file) => {
      const rel = Str.replaceAll("\\", "/")(relative(root, file));
      return leanAntiSlopFindings({
        file: rel,
        source: readFileSync(file, "utf8"),
        isRoot: false,
        forbidPlausible: false,
      });
    }),
    ...Arr.map(lakefile.errors, (error) => `lean/lakefile.toml: ${error}`),
  ];
  for (const option of [
    "warningAsError",
    "autoImplicit",
    "relaxedAutoImplicit",
  ] as const) {
    const want = option === "warningAsError";
    if (lakefile.options[option] !== want)
      violations.push(
        `lean/lakefile.toml: missing ${option} = ${String(want)}`
      );
  }
  if (sources.length === 0) violations.push("lean:check: no Lean sources");
  if (libRoots.length === 0)
    violations.push("lean/lakefile.toml: no [[lean_lib]] root");
  const graph = new Map(
    Arr.map(modules, ({ moduleName }, i) => [
      moduleName,
      Arr.map(
        leanHeader(readFileSync(sources[i] ?? "", "utf8")).imports,
        ({ name }) => name
      ),
    ])
  );
  for (const orphan of leanCheckStaticOps.orphanModules(libRoots, graph))
    violations.push(`lean:check: ${orphan} unreachable from library roots`);
  if (violations.length > 0) fail(Arr.join(violations, "\n"));

  requireTool("lake");
  requireTool("leanchecker");
  requireTool("rustc");

  const expected = new Set(Arr.map(allModules, ({ rel }) => `${rel}.olean`));
  const lockTimeoutMs = readLockTimeoutMs();
  const runLocked = (run: () => Promise<void>) =>
    withLakeWorkspaceLockPromise({
      workspaceDir: leanDir,
      ...(lockTimeoutMs === undefined ? {} : { timeoutMs: lockTimeoutMs }),
      run,
    });
  await runLocked(async () => {
    if (existsSync(oleanRoot)) {
      for (const file of walk(oleanRoot, ".olean")) {
        const rel = Str.replaceAll("\\", "/")(relative(oleanRoot, file));
        if (expected.has(rel)) continue;
        const stem = Str.replace(/\.olean$/u, "")(rel);
        for (const suffix of [
          ".olean",
          ".olean.hash",
          ".ilean",
          ".ilean.hash",
          ".trace",
        ]) {
          rmSync(join(oleanRoot, `${stem}${suffix}`), { force: true });
        }
      }
    }

    const buildArgs = [
      "build",
      "--wfail",
      "proofseam",
      "Assay",
      ...lakefile.exeNames,
      ...(readEnv("PROOFSEAM_LEAN_PREBUILT") === "1" ? ["--no-build"] : []),
    ];
    const build = spawnSync("lake", buildArgs, {
      cwd: leanDir,
      env,
      encoding: "utf8",
      maxBuffer: 64 * 1024 * 1024,
      stdio: ["ignore", "pipe", "pipe"],
    });
    if (build.error) throw build.error;
    process.stdout.write(build.stdout);
    process.stderr.write(build.stderr);
    if (build.status !== 0)
      throw LeanCheckExit.make({ code: build.status ?? 1 });
    if (/\bwarning:/iu.test(build.stdout + build.stderr))
      fail("lean:check: lake build logged a warning");

    const missing = Arr.map(
      Arr.filter(allModules, ({ olean }) => !existsSync(olean)),
      ({ rel }) => rel
    );
    if (missing.length > 0)
      fail(`lean:check: missing built modules ${Arr.join(missing, ", ")}`);

    const stale = Arr.filter(
      Arr.map(walk(oleanRoot, ".olean"), (file) =>
        Str.replaceAll("\\", "/")(relative(oleanRoot, file))
      ),
      (rel) => !expected.has(rel)
    );
    if (stale.length > 0)
      fail(`lean:check: stale olean modules ${Arr.join(stale, ", ")}`);

    const pbt = join(leanDir, ".lake", "build", "bin", "pbt");
    const trace = Schema.decodeSync(
      Schema.fromJsonString(Schema.Struct({ outputs: Schema.NonEmptyString }))
    )(readFileSync(`${pbt}.trace`, "utf8"));
    const actualHash = Str.trim(
      await capture(
        "lean",
        ["--stdin"],
        'import Lake.Build.Trace\n#eval show IO Unit from do IO.println (← Lake.computeFileHash ".lake/build/bin/pbt")\n',
        60_000
      )
    );
    if (actualHash !== trace.outputs)
      fail("lean:check: pbt differs from Lake link output");
    process.stdout.write(await capture(pbt, [], undefined, 60_000));

    const targetNames = Arr.join(
      Arr.map(allModules, ({ moduleName }) => `\`${moduleName}`),
      ", "
    );
    const audit = Arr.join(
      [
        ...Arr.map(allModules, ({ moduleName }) => `import ${moduleName}`),
        "import Lean.CoreM",
        "import Lean.Util.CollectAxioms",
        "open Lean",
        "#eval show CoreM Unit from do",
        "  let env ← getEnv",
        `  let targets := [${targetNames}]`,
        "  let allowed := [`propext, `Classical.choice, `Quot.sound]",
        "  let names := env.constants.fold (init := #[]) fun names name _ =>",
        "    match env.getModuleIdxFor? name with",
        "    | some idx =>",
        "      if h : idx.toNat < env.header.modules.size then",
        "        if targets.contains env.header.modules[idx].module then names.push name else names",
        "      else names",
        "    | none => names",
        "  for name in names do",
        "    let axioms ← collectAxioms name",
        "    let unexpected := axioms.filter fun ax => !allowed.contains ax",
        "    unless unexpected.isEmpty do",
        '      throwError s!"forbidden axioms in {name}: {unexpected}"',
      ],
      "\n"
    );

    await Promise.all([
      capture("lake", ["env", "lean", "--stdin"], audit),
      checkRustEmission(),
      ...Arr.map(kcheckOracles, checkKCheckOracle),
      runCheckers(allModules),
    ]);
  });
  process.stdout.write(
    `lean:check: ${String(sources.length + exeSources.length)} files scanned, ${String(allModules.length)} modules replayed\n`
  );
};

const probe = Arr.join(
  [
    "import proofseam.rustemit",
    "open Proofseam.RustEmit",
    "#eval show IO Unit from do",
    "  let operations : List (ArithOp × String) := [",
    '    (.checkedAddU64, "checked_add_u64"), (.checkedSubU64, "checked_sub_u64"),',
    '    (.checkedMulU64, "checked_mul_u64"), (.checkedDivU64, "checked_div_u64"),',
    '    (.saturatingAddU64, "saturating_add_u64"), (.saturatingSubU64, "saturating_sub_u64"),',
    '    (.saturatingMulU64, "saturating_mul_u64")]',
    "  let inputs : List Nat := [0, 1, 2, 3, 2^32-1, 2^32, 2^63, 2^64-2, 2^64-1]",
    "  match emitArithModule (operations.map Prod.fst) with",
    "  | .error msg => throw (IO.userError msg)",
    "  | .ok src => IO.println src",
    "  for (op, name) in operations do",
    '    IO.println ("#[test] fn check_" ++ name ++ "() {")',
    "    for a in inputs do",
    "      for b in inputs do",
    '        let call := s!"{name}({a}, {b})"',
    '        let actual := if name.startsWith "checked" then call else s!"Some({call})"',
    "        let expected := match evalArithOp op a b with",
    '          | none => "None"',
    '          | some n => s!"Some({n})"',
    '        IO.println s!"assert_eq!({actual}, {expected}, \\"{call}\\");"',
    '    IO.println "}"',
  ],
  "\n"
);

const checkRustEmission = async (): Promise<void> => {
  const emitted = await capture("lake", ["env", "lean", "--stdin"], probe);
  const count = Arr.length(
    Arr.fromIterable(Str.matchAll(emitted, /assert_eq!/gu))
  );
  if (count !== 567)
    fail(`lean:check: expected 567 Rust assertions, got ${String(count)}`);
  const dir = mkdtempSync(join(leanDir, ".lake", "rust-emission-"));
  try {
    const binary = join(dir, "check");
    await capture(
      "rustc",
      ["--edition=2024", "--test", "-", "-o", binary],
      emitted
    );
    const result = await capture(binary, []);
    if (!Str.includes("7 passed")(result)) throw new Error(result);
    process.stdout.write("lean:check: 567 compiled Rust comparisons passed\n");
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
};

const runCheckers = async (
  allModules: ReadonlyArray<{ readonly moduleName: string }>
): Promise<void> => {
  const expected = Arr.map(allModules, ({ moduleName }) => moduleName);
  const outputs = await Promise.all(
    Arr.map(Arr.range(0, 3), (worker) => {
      const group = Arr.filter(allModules, (_, index) => index % 4 === worker);
      const script = Arr.join(
        [
          "import LeanChecker",
          "open Lean",
          "unsafe def run : IO Unit := do",
          ...Arr.flatMap(group, ({ moduleName }) => [
            `  replayFromImports \`${moduleName}`,
            `  IO.println "replayed ${moduleName}"`,
          ]),
          "#eval run",
        ],
        "\n"
      );
      return capture("lake", ["env", "lean", "--stdin"], script);
    })
  );
  const replayed = new Set(
    Arr.flatMap(outputs, (output) =>
      Arr.map(
        Arr.fromIterable(Str.matchAll(output, /^replayed (\S+)$/gmu)),
        (match) => match[1] ?? ""
      )
    )
  );
  if (
    replayed.size !== expected.length ||
    Arr.some(expected, (moduleName) => !replayed.has(moduleName))
  )
    fail(
      `lean:check: replayed ${String(replayed.size)} of ${String(expected.length)} modules`
    );
};

const kcheckOracles = [
  {
    golden: "conformance",
    moduleName: "proofseam.kcheck.conformance",
    vectors: "Proofseam.KCheck.Conformance.vectors 61",
  },
  {
    golden: "whnf-boundary.ndjson",
    moduleName: "proofseam.kcheck.whnfconformance",
    vectors: "Proofseam.KCheck.WhnfConformance.boundaryVectors 174",
  },
] as const;

const readGoldenVectors = (fullPath: string): string => {
  if (!statSync(fullPath).isDirectory()) return readFileSync(fullPath, "utf8");
  const entries = Arr.sort(readdirSync(fullPath), Order.String);
  if (
    entries.length === 0 ||
    Arr.some(entries, (name) => !/^part-\d+\.ndjson$/u.test(name))
  )
    fail(`lean:check: invalid golden vector directory: ${fullPath}`);
  return Arr.join(
    Arr.map(entries, (name) => readFileSync(join(fullPath, name), "utf8")),
    ""
  );
};

const checkKCheckOracle = async ({
  golden,
  moduleName,
  vectors,
}: (typeof kcheckOracles)[number]): Promise<void> => {
  const path = `rust/proofseam-kcheck/vectors/${golden}`;
  const expected = readGoldenVectors(join(root, path));
  const actual = await capture(
    "lake",
    ["env", "lean", "--stdin"],
    `import ${moduleName}\n#eval (${vectors}).forM IO.println\n`
  );
  const count = Arr.length(
    Arr.filter(Str.split("\n")(actual), (line) => line !== "")
  );
  if (count === 0 || actual !== expected)
    fail(`lean:check: ${path} drifted from Lean oracle`);
  process.stdout.write(
    `lean:check: ${String(count)} ${golden} vectors matched\n`
  );
};

if (isMain()) {
  try {
    await runMain();
  } catch (error) {
    if (Schema.is(LeanCheckExit)(error)) {
      if (error.detail !== undefined) process.stderr.write(`${error.detail}\n`);
      process.exit(error.code);
    }
    throw error;
  }
}
