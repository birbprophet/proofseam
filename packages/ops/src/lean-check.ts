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

import * as Arr from "effect/Array";
import * as Config from "effect/Config";
import * as Effect from "effect/Effect";
import { between } from "effect/Number";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

declare const Bun:
  | { readonly TOML: { readonly parse: (text: string) => unknown } }
  | undefined;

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
  ELAN_TOOLCHAIN: leanToolchain,
  LEAN_NUM_THREADS: "1",
  PATH: `${join(readEnv("ELAN_HOME") ?? join(homedir(), ".elan"), "bin")}${delimiter}${readEnv("PATH") ?? ""}`,
};

const fail = (message: string): never => {
  process.stderr.write(`${message}\n`);
  process.exit(1);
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

const blankRange = (out: Array<string>, start: number, end: number): void => {
  for (let i = start; i < end; i += 1) {
    if (out[i] !== "\n") out[i] = " ";
  }
};

const isIdentPart = (char: string | undefined): boolean =>
  char !== undefined && /[\p{Letter}\p{Number}_']/u.test(char);

const stripLeanStrings = (source: string): string => {
  const out = Str.split("")(source);
  const end = source.length;
  const scanRawString = (start: number): number => {
    if (start > 0 && isIdentPart(source[start - 1])) return -1;
    let i = start + 1;
    while (source[i] === "#") i += 1;
    if (source[i] !== '"') return -1;
    const hashes = i - start - 1;
    let cursor = i + 1;
    while (cursor < end) {
      if (source[cursor] === '"') {
        let matched = hashes === 0;
        for (let hash = 0; hash < hashes; hash += 1) {
          matched = source[cursor + 1 + hash] === "#";
          if (!matched) break;
        }
        if (matched) {
          const close = cursor + hashes + 1;
          blankRange(out, start, close);
          return close;
        }
      }
      cursor += 1;
    }
    blankRange(out, start, end);
    return end;
  };
  const scanString = (start: number): number => {
    let i = start + 1;
    let chunkStart = start;
    while (i < end) {
      if (source[i] === "\\") {
        i += 2;
        continue;
      }
      if (source[i] === '"') {
        blankRange(out, chunkStart, i + 1);
        return i + 1;
      }
      if (source[i] === "{" && source[start - 1] === "!") {
        blankRange(out, chunkStart, i + 1);
        const close = scanCode(i + 1, 1);
        blankRange(out, close - 1, close);
        i = close;
        chunkStart = close;
        continue;
      }
      i += 1;
    }
    blankRange(out, chunkStart, end);
    return end;
  };
  const scanCharLiteral = (start: number): number => {
    let i = start + 1;
    if (source[i] === "\\") {
      i += 2;
      while (i < end && /[0-9a-fA-F]/u.test(source[i] ?? "")) i += 1;
    } else if (source[i] !== undefined && source[i] !== "\n") {
      const code = Option.getOrElse(Str.charCodeAt(i)(source), () => 0);
      i += between(code, { minimum: 0xd800, maximum: 0xdbff }) ? 2 : 1;
    }
    if (source[i] !== "'") return start + 1;
    blankRange(out, start, i + 1);
    return i + 1;
  };
  function scanCode(start: number, depth: number): number {
    let level = depth;
    let i = start;
    while (i < end) {
      const char = source[i];
      if (char === "r") {
        const rawEnd = scanRawString(i);
        if (rawEnd >= 0) {
          i = rawEnd;
          continue;
        }
        i += 1;
      } else if (char === '"') {
        i = scanString(i);
        continue;
      } else if (char === "'") {
        i = scanCharLiteral(i);
        continue;
      } else if (char === "{") {
        level += 1;
      } else if (char === "}") {
        level -= 1;
        if (depth > 0 && level === 0) return i + 1;
      }
      i += 1;
    }
    return i;
  }
  scanCode(0, 0);
  return Arr.join(out, "");
};

const forbidden: ReadonlyArray<readonly [RegExp, string]> = [
  [
    /\b(?:sorry|sorryAx|admit|axiom|opaque|unsafe|partial|native_decide|ofReduceBool|trustCompiler)\b/u,
    "soundness escape",
  ],
  [
    /(?:@|\battribute\s*)\[[^\]]*\b(?:extern|implemented_by|init|builtin_init)\b/u,
    "unsafe attribute",
  ],
  [/\bset_option\s+warningAsError\s+false\b/u, "warningAsError disabled"],
  [/\bset_option\s+(?:weak\.)?linter\.[\w.]+\s+false\b/u, "linter disabled"],
  [
    /\bset_option\s+(?:autoImplicit|relaxedAutoImplicit|debug\.skipKernelTC)\s+true\b/u,
    "unsafe option enabled",
  ],
  [/(?<![\w.'])#(?!v\[)[a-zA-Z_]/u, "library hash command"],
  [
    /\b(?:run_cmd|run_elab|run_meta|elab|elab_rules|macro|macro_rules|syntax|addDecl|initialize|builtin_initialize)\b/u,
    "metaprogramming",
  ],
];
const leanImport = [
  /\bimport\s+(?:all\s+)?Lean(?:\s|\.|$)/u,
  "Lean metaprogramming import",
] as const;
const rootFile = /^lean\/[^/]+\.lean$/u;
const leanIdent = /^[\p{L}_«][\p{L}\p{N}_'.!?«»]*$/u;

const leanHeader = (source: string) => {
  const tokens = Arr.map(
    Arr.fromIterable(Str.matchAll(stripLeanStrings(source), /\S+/gu)),
    (m) => {
      const start = m.index ?? 0;
      return { text: m[0], start, end: start + m[0].length };
    }
  );
  const imports: Array<{
    readonly name: string;
    readonly start: number;
    readonly meta: boolean;
  }> = [];
  let i = 0;
  let end = 0;
  let prelude = false;
  while (tokens[i]?.text === "prelude" || tokens[i]?.text === "module") {
    prelude ||= tokens[i]?.text === "prelude";
    end = tokens[i]?.end ?? end;
    i += 1;
  }
  for (;;) {
    const first = tokens[i];
    let j = i;
    while (tokens[j]?.text === "public" || tokens[j]?.text === "meta") j += 1;
    if (first === undefined || tokens[j]?.text !== "import") break;
    j += tokens[j + 1]?.text === "all" ? 2 : 1;
    const name = tokens[j];
    if (name === undefined || !leanIdent.test(name.text)) break;
    imports.push({
      name: Str.replaceAll(/[«»]/gu, "")(name.text),
      start: first.start,
      meta: Arr.some(tokens.slice(i, j), ({ text }) => text === "meta"),
    });
    end = name.end;
    i = j + 1;
  }
  return { imports, end, prelude };
};

export const leanAntiSlopFindings = ({
  file,
  source,
  isRoot,
  forbidPlausible,
}: {
  readonly file: string;
  readonly source: string;
  readonly isRoot: boolean;
  readonly forbidPlausible: boolean;
}): Array<string> => {
  const stripped = stripLeanStrings(Str.replaceAll(/[«»]/gu, "")(source));
  const rules = [...forbidden, leanImport];
  const ruleHits = Arr.flatMap(rules, ([pattern, label]) => {
    const match = pattern.exec(stripped);
    if (match === null) return [];
    const line = Str.split("\n")(Str.slice(0, match.index)(stripped)).length;
    return [`${file}:${String(line)}: forbidden ${label}`];
  });
  const headerStripped = stripLeanStrings(source);
  const { imports, end, prelude } = leanHeader(source);
  const lineAt = (index: number) =>
    Str.split("\n")(Str.slice(0, index)(headerStripped)).length;
  const headerHits = Arr.flatMap(imports, ({ name, start, meta }, index) => {
    if (
      Arr.findFirstIndex(
        imports,
        (other) => other.name === name && other.meta === meta
      ).pipe(Option.getOrElse(() => index)) < index
    )
      return [
        `${file}:${String(lineAt(start))}: forbidden duplicate import ${name}`,
      ];
    if (name === "Init" && !prelude)
      return [
        `${file}:${String(lineAt(start))}: forbidden explicit Init import`,
      ];
    if (
      forbidPlausible &&
      (name === "Plausible" || Str.startsWith("Plausible.")(name))
    )
      return [
        `${file}:${String(lineAt(start))}: forbidden Plausible import in verified library`,
      ];
    return [];
  });
  const rest = isRoot ? /\S/u.exec(Str.slice(end)(headerStripped)) : null;
  const rootHits =
    rest === null
      ? []
      : [
          `${file}:${String(lineAt(end + rest.index))}: forbidden declaration in library root`,
        ];
  return [...ruleHits, ...headerHits, ...rootHits];
};

const safeExeSrcDir = /^[a-z0-9]+(?:-[a-z0-9]+)*$/u;

const Lakefile = Schema.Struct({
  lean_lib: Schema.optionalKey(
    Schema.Array(
      Schema.Struct({
        name: Schema.optionalKey(Schema.NonEmptyString),
        roots: Schema.optionalKey(Schema.Array(Schema.NonEmptyString)),
      })
    )
  ),
  lean_exe: Schema.optionalKey(
    Schema.Array(
      Schema.Struct({
        name: Schema.optionalKey(Schema.NonEmptyString),
        srcDir: Schema.optionalKey(Schema.NonEmptyString),
        root: Schema.optionalKey(Schema.NonEmptyString),
      })
    )
  ),
  leanOptions: Schema.optionalKey(Schema.Record(Schema.String, Schema.Json)),
});

export const parseLakefile = (text: string) => {
  const invalid = (error: string) => ({
    roots: [] as ReadonlyArray<string>,
    exeNames: [] as ReadonlyArray<string>,
    exeSrcDirs: [] as ReadonlyArray<string>,
    options: {} as Readonly<Record<string, Schema.Json>>,
    errors: [error] as ReadonlyArray<string>,
  });
  if (typeof Bun === "undefined")
    return invalid("Bun.TOML unavailable; run with bun");
  let parsed: unknown;
  try {
    parsed = Bun.TOML.parse(text);
  } catch (error) {
    return invalid(`invalid TOML: ${String(error)}`);
  }
  const decoded = Schema.decodeUnknownOption(Lakefile)(parsed);
  if (Option.isNone(decoded))
    return invalid("invalid [[lean_lib]], [[lean_exe]], or leanOptions");
  const libs = decoded.value.lean_lib ?? [];
  const exes = decoded.value.lean_exe ?? [];
  const rootGroups = Arr.map(
    libs,
    ({ name, roots: explicit }) =>
      explicit ?? (name === undefined ? [] : [name])
  );
  const roots = Arr.flatten(rootGroups);
  const exeErrors: Array<string> = [];
  const exeNames: Array<string> = [];
  const exeSrcDirs: Array<string> = [];
  for (const exe of exes) {
    if (exe.name === undefined) {
      exeErrors.push("[[lean_exe]] without name");
      continue;
    }
    if (exe.srcDir === undefined || !safeExeSrcDir.test(exe.srcDir)) {
      exeErrors.push(
        `[[lean_exe]] ${exe.name} requires isolated kebab-case srcDir`
      );
      continue;
    }
    if (
      Arr.some(
        roots,
        (r) => r === exe.srcDir || Str.startsWith(`${exe.srcDir}.`)(r)
      )
    ) {
      exeErrors.push(
        `[[lean_exe]] ${exe.name} srcDir overlaps [[lean_lib]] root ${exe.srcDir}`
      );
      continue;
    }
    exeNames.push(exe.name);
    exeSrcDirs.push(exe.srcDir);
  }
  return {
    roots,
    exeNames,
    exeSrcDirs,
    options: decoded.value.leanOptions ?? {},
    errors: [
      ...(Arr.some(rootGroups, (names) => names.length === 0)
        ? ["[[lean_lib]] without name or roots"]
        : []),
      ...exeErrors,
    ],
  };
};

const orphanModules = (
  roots: ReadonlyArray<string>,
  graph: ReadonlyMap<string, ReadonlyArray<string>>
): Array<string> => {
  const reached = new Set<string>();
  const queue = Arr.filter(roots, (name) => graph.has(name));
  for (let name = queue.pop(); name !== undefined; name = queue.pop()) {
    if (reached.has(name)) continue;
    reached.add(name);
    queue.push(...Arr.filter(graph.get(name) ?? [], (dep) => graph.has(dep)));
  }
  return Arr.sort(
    Arr.filter(Arr.fromIterable(graph.keys()), (name) => !reached.has(name)),
    Order.String
  );
};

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
  for (const orphan of orphanModules(libRoots, graph))
    violations.push(`lean:check: ${orphan} unreachable from library roots`);
  if (violations.length > 0) fail(Arr.join(violations, "\n"));

  requireTool("lake");
  requireTool("leanchecker");
  requireTool("rustc");

  const expected = new Set(Arr.map(allModules, ({ rel }) => `${rel}.olean`));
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
  if (build.status !== 0) process.exit(build.status ?? 1);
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
    golden: "conformance.ndjson",
    moduleName: "proofseam.kcheck.conformance",
    vectors: "Proofseam.KCheck.Conformance.vectors 61",
  },
  {
    golden: "whnf-boundary.ndjson",
    moduleName: "proofseam.kcheck.whnfconformance",
    vectors: "Proofseam.KCheck.WhnfConformance.boundaryVectors 174",
  },
] as const;

const checkKCheckOracle = async ({
  golden,
  moduleName,
  vectors,
}: (typeof kcheckOracles)[number]): Promise<void> => {
  const path = `rust/proofseam-kcheck/vectors/${golden}`;
  const expected = readFileSync(join(root, path), "utf8");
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
  await runMain();
}
