import { spawnSync } from "node:child_process";
import { createHash } from "node:crypto";
import {
  accessSync,
  closeSync,
  constants,
  createReadStream,
  existsSync,
  mkdirSync,
  mkdtempSync,
  openSync,
  readdirSync,
  readFileSync,
  realpathSync,
  rmSync,
  statSync,
  writeFileSync,
} from "node:fs";
import { cpus, homedir, tmpdir } from "node:os";
import { delimiter, join, resolve } from "node:path";
import { fileURLToPath } from "node:url";

import * as Arr from "effect/Array";
import * as Config from "effect/Config";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

const root = fileURLToPath(new URL("../../../", import.meta.url));
const rustDir = join(root, "rust");
const defaultArenaDir = join(rustDir, "target", "arena");
const hostPattern = /^[A-Za-z0-9._-]+$/u;
const positiveIntPattern = /^[1-9][0-9]*$/u;
const unsignedIntPattern = /^[0-9]+$/u;
const events = "instructions:u,cycles:u,cache-misses:u,branch-misses:u";

type TargetCpu = "portable" | "x86-64-v3" | "native";
const defaultTargetCpu: TargetCpu = "native";

const targetCpuFlags: Record<TargetCpu, string> = {
  portable: "",
  "x86-64-v3": "-C target-cpu=x86-64-v3",
  native: "-C target-cpu=native",
};

const readEnv = (key: string, fallback = ""): string =>
  Effect.runSync(Config.String(key).pipe(Config.withDefault(fallback)));

const fail = (message: string, code = 1): never => {
  process.stderr.write(`error: ${message}\n`);
  process.exit(code);
};

const isExecutable = (filePath: string): boolean => {
  try {
    accessSync(filePath, constants.X_OK);
    return statSync(filePath).isFile();
  } catch {
    return false;
  }
};

const isReadableNonEmptyFile = (filePath: string): boolean => {
  try {
    accessSync(filePath, constants.R_OK);
    const info = statSync(filePath);
    return info.isFile() && info.size > 0;
  } catch {
    return false;
  }
};

const isReadableFile = (filePath: string): boolean => {
  try {
    accessSync(filePath, constants.R_OK);
    return statSync(filePath).isFile();
  } catch {
    return false;
  }
};

const findOnPath = (binary: string): string | undefined => {
  const pathEnv = readEnv("PATH");
  for (const dir of Str.split(delimiter)(pathEnv)) {
    if (dir === "") continue;
    const candidate = join(dir, binary);
    if (isExecutable(candidate)) return candidate;
  }
  return undefined;
};

class HashError extends Schema.TaggedError<
  HashError,
  { readonly brand: unique symbol }
>()("HashError", {
  cause: Schema.Unknown,
}) {}

const sha256File = (filePath: string): Promise<string> =>
  Effect.runPromise(
    Effect.callback<string, HashError>((resume) => {
      const hash = createHash("sha256");
      const stream = createReadStream(filePath);
      stream.on("data", (chunk) => {
        hash.update(chunk);
      });
      stream.on("error", (cause) => {
        resume(Effect.fail(HashError.make({ cause })));
      });
      stream.on("end", () => {
        resume(Effect.succeed(hash.digest("hex")));
      });
    })
  );

const filesEqual = (left: string, right: string): boolean => {
  const leftSize = statSync(left).size;
  const rightSize = statSync(right).size;
  if (leftSize !== rightSize) return false;
  const leftBuf = readFileSync(left);
  const rightBuf = readFileSync(right);
  return leftBuf.equals(rightBuf);
};

const parseTargetCpu = (raw: string): TargetCpu => {
  if (raw === "portable" || raw === "x86-64-v3" || raw === "native") return raw;
  return fail(
    `invalid --target-cpu value: ${raw} (expected portable, x86-64-v3, or native)`,
    2
  );
};

const requireValue = (
  args: ReadonlyArray<string>,
  index: number,
  flag: string
): string => {
  const value = args[index + 1];
  if (value === undefined || value === "")
    return fail(`${flag} requires a value`, 2);
  return value;
};

const readHostFromArena = (arenaDir: string): string => {
  const hostFile = join(arenaDir, "host");
  if (!isReadableNonEmptyFile(hostFile))
    return fail(`missing arena host file: ${hostFile}`);
  const host = Str.trim(
    Option.getOrElse(
      Arr.head(Str.split("\n")(readFileSync(hostFile, "utf8"))),
      () => ""
    )
  );
  if (host === "" || !hostPattern.test(host))
    return fail(`invalid arena host value in ${hostFile}`);
  return host;
};

const capture = (
  cmd: string,
  args: ReadonlyArray<string>,
  cwd = root,
  env?: NodeJS.ProcessEnv
): {
  readonly status: number;
  readonly stdout: string;
  readonly stderr: string;
} => {
  const res = spawnSync(cmd, [...args], {
    cwd,
    env: env ?? process.env,
    encoding: "utf8",
    stdio: ["ignore", "pipe", "pipe"],
    maxBuffer: 64 * 1024 * 1024,
  });
  if (res.error) return fail(`failed to execute ${cmd}: ${res.error.message}`);
  return {
    status: res.status ?? 1,
    stdout: res.stdout,
    stderr: res.stderr,
  };
};

const buildUsage = (): string =>
  "usage: arena-kcheck build [--init <path>] [--std <path>] [--target-cpu <portable|x86-64-v3|native>] [--allow-axiom <name>]... [--strict-axioms] [init.ndjson] [std.ndjson]\n";

const measureUsage = (): string =>
  "usage: arena-kcheck measure [--bin <path>] [--ref <path>] [--cache-dir <dir>] [--corpuses <init,std,mathlib>] [--input <name>=<path>]... [--jobs <1,8>] [--runs <n>] [--allow-axiom <name>]... [--strict-axioms] [--parse-only] [--extra-arg <arg>]...\n";

const resolveProfdata = (
  host: string,
  expectedLlvm: string
): {
  readonly path: string;
  readonly version: string;
} => {
  const override = readEnv("LLVM_PROFDATA");
  let candidate: string | undefined;
  if (override !== "") {
    if (!isExecutable(override))
      return fail(`LLVM_PROFDATA is not executable: ${override}`);
    candidate = override;
  } else {
    const sysrootRes = capture("rustc", ["--print", "sysroot"]);
    if (sysrootRes.status !== 0)
      return fail(`rustc --print sysroot failed: ${sysrootRes.stderr}`);
    const sysroot = Str.trim(sysrootRes.stdout);
    const sysrootProfdata = join(
      sysroot,
      "lib",
      "rustlib",
      host,
      "bin",
      "llvm-profdata"
    );
    candidate = isExecutable(sysrootProfdata)
      ? sysrootProfdata
      : findOnPath("llvm-profdata");
  }
  if (candidate === undefined)
    return fail(
      "llvm-profdata not found (install rustup component llvm-tools or set LLVM_PROFDATA)"
    );
  const versionRes = capture(candidate, ["--version"]);
  if (versionRes.status !== 0)
    return fail(`llvm-profdata --version failed: ${versionRes.stderr}`);
  const version = Str.trim(versionRes.stdout);
  if (!Str.includes(`LLVM version ${expectedLlvm}`)(version))
    return fail(
      `llvm-profdata version does not match rustc LLVM version ${expectedLlvm}:\n${version}`
    );
  return { path: candidate, version };
};

const collectProfrawFiles = (
  dir: string,
  prefix: string
): ReadonlyArray<string> =>
  Arr.filter(readdirSync(dir), (entry) => {
    if (!Str.startsWith(prefix)(entry) || !Str.endsWith(".profraw")(entry))
      return false;
    return statSync(join(dir, entry)).size > 0;
  });

const joinFlags = (base: string, extra: string): string =>
  base === "" ? extra : `${base} ${extra}`;

const runBuild = async (args: ReadonlyArray<string>): Promise<void> => {
  let initPath = "";
  let stdPath = "";
  let targetCpu: TargetCpu = defaultTargetCpu;
  const trainArgs: Array<string> = [];
  const positional: Array<string> = [];

  for (let i = 0; i < args.length; i += 1) {
    const arg = args[i] ?? "";
    if (arg === "--init") {
      initPath = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--std") {
      stdPath = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--target-cpu") {
      targetCpu = parseTargetCpu(requireValue(args, i, arg));
      i += 1;
    } else if (arg === "--allow-axiom") {
      trainArgs.push("--allow-axiom", requireValue(args, i, arg));
      i += 1;
    } else if (arg === "--strict-axioms") {
      trainArgs.push("--strict-axioms");
    } else if (arg === "-h" || arg === "--help") {
      process.stdout.write(buildUsage());
      return;
    } else if (arg === "--") {
      for (let j = i + 1; j < args.length; j += 1) {
        const item = args[j];
        if (item !== undefined) positional.push(item);
      }
      break;
    } else if (Str.startsWith("-")(arg)) {
      process.stderr.write(`error: unknown option: ${arg}\n${buildUsage()}`);
      process.exit(2);
    } else {
      positional.push(arg);
    }
  }

  if (positional.length > 2) {
    process.stderr.write(buildUsage());
    process.exit(2);
  }

  const defaultCache = join(homedir(), "kcheck-bench-cache");
  if (initPath === "")
    initPath =
      positional[0] ?? readEnv("INIT", join(defaultCache, "init.ndjson"));
  if (stdPath === "")
    stdPath = positional[1] ?? readEnv("STD", join(defaultCache, "std.ndjson"));

  if (!isReadableNonEmptyFile(initPath))
    return fail(`INIT input must be a readable non-empty file: ${initPath}`);
  if (!isReadableNonEmptyFile(stdPath))
    return fail(`STD input must be a readable non-empty file: ${stdPath}`);

  const initReal = realpathSync(initPath);
  const stdReal = realpathSync(stdPath);
  if (initReal === stdReal)
    return fail(`INIT and STD must be distinct files: ${initReal}`);

  const rustcVvRes = capture("rustc", ["-vV"]);
  if (rustcVvRes.status !== 0)
    return fail(`rustc -vV failed: ${rustcVvRes.stderr}`);
  const rustcVv = Str.trim(rustcVvRes.stdout);
  const lines = Str.split("\n")(rustcVv);
  const hostLine = Arr.findFirst(lines, Str.startsWith("host: "));
  const host = Option.isSome(hostLine)
    ? Str.trim(Str.slice("host: ".length)(hostLine.value))
    : "";
  if (host === "" || !hostPattern.test(host))
    return fail("unable to determine valid rustc host triple");

  const llvmLine = Arr.findFirst(lines, Str.startsWith("LLVM version: "));
  const llvm = Option.isSome(llvmLine)
    ? Str.trim(Str.slice("LLVM version: ".length)(llvmLine.value))
    : "";
  if (llvm === "") return fail("unable to determine rustc LLVM version");

  const profdata = resolveProfdata(host, llvm);
  const work = mkdtempSync(join(tmpdir(), "arena-kcheck-"));
  try {
    if (/\s/u.test(work))
      return fail(`temporary directory path contains whitespace: ${work}`);

    const rawDir = join(work, "raw");
    const genDir = join(work, "gen");
    mkdirSync(rawDir, { recursive: true });
    mkdirSync(defaultArenaDir, { recursive: true });

    const profileEnv: NodeJS.ProcessEnv = {
      ...process.env,
      CARGO_PROFILE_RELEASE_PANIC: "abort",
      CARGO_PROFILE_RELEASE_OVERFLOW_CHECKS: "false",
      CARGO_PROFILE_RELEASE_LTO: "fat",
      CARGO_PROFILE_RELEASE_CODEGEN_UNITS: "1",
      CARGO_PROFILE_RELEASE_OPT_LEVEL: "3",
    };

    const cpuFlags = targetCpuFlags[targetCpu];
    const buildArgs = [
      "build",
      "--locked",
      "--release",
      "--target",
      host,
      "-p",
      "proofseam-kcheck",
    ];

    const genRes = spawnSync("cargo", buildArgs, {
      cwd: rustDir,
      env: {
        ...profileEnv,
        CARGO_TARGET_DIR: genDir,
        RUSTFLAGS: joinFlags(cpuFlags, `-C profile-generate=${rawDir}`),
      },
      stdio: "inherit",
    });
    if (genRes.error || genRes.status !== 0)
      return fail("PGO instrumentation build failed");

    const trainer = join(genDir, host, "release", "proofseam-kcheck");
    if (!isExecutable(trainer))
      return fail(`instrumented trainer binary missing: ${trainer}`);

    const trainInit = spawnSync(
      trainer,
      ["--jobs", "1", ...trainArgs, initReal],
      {
        env: {
          ...process.env,
          LLVM_PROFILE_FILE: join(rawDir, "init-%m-%p.profraw"),
        },
        stdio: "inherit",
      }
    );
    if (trainInit.error || trainInit.status !== 0)
      return fail("INIT PGO training run failed");

    const trainStd = spawnSync(
      trainer,
      ["--jobs", "1", ...trainArgs, stdReal],
      {
        env: {
          ...process.env,
          LLVM_PROFILE_FILE: join(rawDir, "std-%m-%p.profraw"),
        },
        stdio: "inherit",
      }
    );
    if (trainStd.error || trainStd.status !== 0)
      return fail("STD PGO training run failed");

    const initRaw = collectProfrawFiles(rawDir, "init-");
    if (initRaw.length === 0)
      return fail("no non-empty INIT profile data generated");

    const stdRaw = collectProfrawFiles(rawDir, "std-");
    if (stdRaw.length === 0)
      return fail("no non-empty STD profile data generated");

    const allRaw = Arr.map(
      Arr.filter(readdirSync(rawDir), Str.endsWith(".profraw")),
      (entry) => join(rawDir, entry)
    );
    const mergedPath = join(work, "merged.profdata");
    const mergeRes = capture(profdata.path, [
      "merge",
      "-o",
      mergedPath,
      ...allRaw,
    ]);
    if (mergeRes.status !== 0)
      return fail(`llvm-profdata merge failed: ${mergeRes.stderr}`);
    if (!isReadableNonEmptyFile(mergedPath))
      return fail("merged profdata is empty");

    const [profdataSha256, initSha256, stdSha256] = await Promise.all([
      sha256File(mergedPath),
      sha256File(initReal),
      sha256File(stdReal),
    ]);

    const useRes = capture("cargo", buildArgs, rustDir, {
      ...profileEnv,
      CARGO_TARGET_DIR: defaultArenaDir,
      RUSTFLAGS: joinFlags(cpuFlags, `-C profile-use=${mergedPath}`),
    });
    if (useRes.stderr !== "") process.stderr.write(useRes.stderr);
    if (useRes.stdout !== "") process.stdout.write(useRes.stdout);
    if (useRes.status !== 0) return fail("PGO profile-use build failed");

    const warningPattern =
      /warning:.*profile|profile.*mismatch|no profile data/iu;
    const profileWarnings = Arr.filter(Str.split("\n")(useRes.stderr), (line) =>
      warningPattern.test(line)
    ).length;

    const bin = join(defaultArenaDir, host, "release", "proofseam-kcheck");
    if (!isExecutable(bin)) return fail(`arena binary missing: ${bin}`);

    const binarySha256 = await sha256File(bin);
    const cpuModel = cpus()[0]?.model ?? "unknown";

    writeFileSync(join(defaultArenaDir, "host"), `${host}\n`, "utf8");
    const infoLines = [
      `host=${host}`,
      `cpu_model=${cpuModel}`,
      `target_cpu=${targetCpu}`,
      `rustflags=${cpuFlags}`,
      `train_args=${Arr.join(trainArgs, " ")}`,
      "profile_panic=abort",
      "profile_overflow_checks=false",
      "profile_lto=fat",
      "profile_codegen_units=1",
      "profile_opt_level=3",
      `llvm_profdata=${profdata.path}`,
      `llvm_profdata_version=${Str.trim(Str.replaceAll(/\n/gu, " ")(profdata.version))}`,
      `init_path=${initReal}`,
      `init_sha256=${initSha256}`,
      `std_path=${stdReal}`,
      `std_sha256=${stdSha256}`,
      `profdata_sha256=${profdataSha256}`,
      `profile_warnings=${String(profileWarnings)}`,
      `binary_path=${bin}`,
      `binary_sha256=${binarySha256}`,
      "rustc_vv_begin",
      rustcVv,
      "rustc_vv_end",
      "",
    ];
    const info = Arr.join(infoLines, "\n");
    writeFileSync(join(defaultArenaDir, "build-info.txt"), info, "utf8");
    process.stdout.write(info);
  } finally {
    rmSync(work, { recursive: true, force: true });
  }
};

const runArena = (args: ReadonlyArray<string>): void => {
  const host = readHostFromArena(defaultArenaDir);
  const bin = join(defaultArenaDir, host, "release", "proofseam-kcheck");
  if (!isExecutable(bin))
    return fail(`missing executable arena binary: ${bin}`);
  const res = spawnSync(bin, ["--jobs", "1", ...args], { stdio: "inherit" });
  if (res.error) return fail(`failed to execute ${bin}: ${res.error.message}`);
  process.exit(res.status ?? 1);
};

const compareVersionsDesc: Order.Order<string> = Order.make(
  (left: string, right: string) => {
    const splitParts = (value: string): ReadonlyArray<string> =>
      Str.split(/[^0-9]+/u)(value);
    const lp = splitParts(left);
    const rp = splitParts(right);
    const len = Math.max(lp.length, rp.length);
    for (let i = 0; i < len; i += 1) {
      const ln = Number(lp[i] ?? "0");
      const rn = Number(rp[i] ?? "0");
      if (ln < rn) return 1;
      if (ln > rn) return -1;
    }
    return Str.Order(right, left);
  }
);

const tryPerf = (candidate: string): ReadonlyArray<string> | undefined => {
  if (!isExecutable(candidate)) return undefined;
  const direct = spawnSync(candidate, ["stat", "-e", events, "--", "true"], {
    stdio: "ignore",
  });
  if (!direct.error && direct.status === 0) return [candidate];
  const sudo = findOnPath("sudo");
  if (sudo !== undefined) {
    const elevated = spawnSync(
      sudo,
      ["-n", candidate, "stat", "-e", events, "--", "true"],
      { stdio: "ignore" }
    );
    if (!elevated.error && elevated.status === 0)
      return [sudo, "-n", candidate];
  }
  return undefined;
};

const resolvePerfCmd = (): ReadonlyArray<string> => {
  const perfOverride = readEnv("PERF");
  if (perfOverride !== "") {
    const resolved = tryPerf(perfOverride);
    if (resolved === undefined)
      return fail(
        `PERF candidate cannot run perf stat (${events}): ${perfOverride}`
      );
    return resolved;
  }
  const onPath = findOnPath("perf");
  if (onPath !== undefined) {
    const resolved = tryPerf(onPath);
    if (resolved !== undefined) return resolved;
  }
  const toolsRoot = "/usr/lib/linux-tools";
  if (existsSync(toolsRoot)) {
    const dirs = Arr.sort(readdirSync(toolsRoot), compareVersionsDesc);
    for (const entry of dirs) {
      const candidate = join(toolsRoot, entry, "perf");
      const resolved = tryPerf(candidate);
      if (resolved !== undefined) return resolved;
    }
  }
  return fail(
    `no working perf binary found for events ${events} (without modifying sysctl)`
  );
};

const parsePerfMetric = (content: string, event: string): string => {
  for (const line of Str.split("\n")(content)) {
    const parts = Str.split(",")(line);
    if (parts[2] === event) return parts[0];
  }
  return "";
};

const parseWallSeconds = (raw: string): number => {
  const parts = Str.split(":")(Str.trim(raw));
  if (parts.length === 2) return Number(parts[0]) * 60 + Number(parts[1]);
  if (parts.length === 3)
    return Number(parts[0]) * 3600 + Number(parts[1]) * 60 + Number(parts[2]);
  return Number(raw);
};

const runOneMeasurement = async (options: {
  readonly perfCmd: ReadonlyArray<string>;
  readonly label: string;
  readonly targetBin: string;
  readonly corpus: string;
  readonly inputPath: string;
  readonly jobs: string;
  readonly runIdx: number;
  readonly extraArgs: ReadonlyArray<string>;
  readonly outFile: string;
  readonly errFile: string;
  readonly work: string;
}): Promise<void> => {
  const tag = `${options.label}_${options.corpus}_j${options.jobs}_r${String(options.runIdx)}`;
  const perfLog = join(options.work, `${tag}.perf`);
  const timeLog = join(options.work, `${tag}.time`);
  writeFileSync(perfLog, "");
  writeFileSync(timeLog, "");
  writeFileSync(options.outFile, "");
  writeFileSync(options.errFile, "");

  const perfExe = options.perfCmd[0] ?? "";
  const perfPrefix = options.perfCmd.slice(1);
  const fullArgs = [
    ...perfPrefix,
    "stat",
    "-x,",
    "-e",
    events,
    "-o",
    perfLog,
    "--",
    "/usr/bin/time",
    "-v",
    "-o",
    timeLog,
    "--",
    options.targetBin,
    "--jobs",
    options.jobs,
    ...options.extraArgs,
    options.inputPath,
  ];

  const outFd = openSync(options.outFile, "w");
  const errFd = openSync(options.errFile, "w");
  let rc = 0;
  try {
    const res = spawnSync(perfExe, fullArgs, {
      stdio: ["ignore", outFd, errFd],
    });
    if (res.error)
      return fail(`failed to execute perf for ${tag}: ${res.error.message}`);
    rc = res.status ?? 1;
  } finally {
    closeSync(outFd);
    closeSync(errFd);
  }

  const perfContent = readFileSync(perfLog, "utf8");
  const timeContent = readFileSync(timeLog, "utf8");
  const insnRaw = parsePerfMetric(perfContent, "instructions:u");
  const cycRaw = parsePerfMetric(perfContent, "cycles:u");
  const cacheRaw = parsePerfMetric(perfContent, "cache-misses:u");
  const branchRaw = parsePerfMetric(perfContent, "branch-misses:u");

  const rssMatch = /Maximum resident set size \(kbytes\):\s*([0-9]+)/u.exec(
    timeContent
  );
  const wallMatch =
    /Elapsed \(wall clock\) time \(h:mm:ss or m:ss\):\s*([^\n]+)/u.exec(
      timeContent
    );
  const rssRaw = rssMatch?.[1] ?? "";
  const wallRaw = wallMatch?.[1] ?? "";

  if (!unsignedIntPattern.test(insnRaw) || !unsignedIntPattern.test(cycRaw)) {
    process.stderr.write(
      `error: failed to parse perf counters for ${tag}\n${perfContent}`
    );
    process.exit(1);
  }
  if (!unsignedIntPattern.test(rssRaw)) {
    process.stderr.write(
      `error: failed to parse peak RSS for ${tag}\n${timeContent}`
    );
    process.exit(1);
  }

  const insn = Number(insnRaw);
  const cyc = Number(cycRaw);
  const cache = unsignedIntPattern.test(cacheRaw) ? Number(cacheRaw) : 0;
  const branch = unsignedIntPattern.test(branchRaw) ? Number(branchRaw) : 0;
  const ipc = cyc > 0 ? insn / cyc : 0;
  const secs = parseWallSeconds(wallRaw);
  const rssMib = Number(rssRaw) / 1024;
  const outSha = await sha256File(options.outFile);

  const row = [
    options.label,
    options.corpus,
    options.jobs,
    String(options.runIdx),
    String(rc),
    (insn / 1e9).toFixed(3),
    (cyc / 1e9).toFixed(3),
    (cache / 1e6).toFixed(3),
    (branch / 1e6).toFixed(3),
    ipc.toFixed(3),
    secs.toFixed(2),
    rssMib.toFixed(1),
    outSha,
  ];
  process.stdout.write(`${Arr.join(row, "\t")}\n`);

  if (rc !== 0) {
    const errTail = Arr.takeRight(
      Str.split("\n")(readFileSync(options.errFile, "utf8")),
      20
    );
    process.stderr.write(
      `error: ${tag} exited with ${String(rc)}\n${Arr.join(errTail, "\n")}\n`
    );
    process.exit(rc);
  }
};

const runMeasure = async (args: ReadonlyArray<string>): Promise<void> => {
  let bin = "";
  let refBin = "";
  let cacheDir = join(homedir(), "kcheck-bench-cache");
  let corpuses = "init,std,mathlib";
  let jobsSpec = "1";
  let runsRaw = "1";
  const extraArgs: Array<string> = [];
  const explicitInputs: Array<{
    readonly name: string;
    readonly path: string;
  }> = [];

  for (let i = 0; i < args.length; i += 1) {
    const arg = args[i] ?? "";
    if (arg === "--bin") {
      bin = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--ref") {
      refBin = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--cache-dir") {
      cacheDir = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--corpuses") {
      corpuses = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--input") {
      const spec = requireValue(args, i, arg);
      const eqIdx = Str.indexOf("=")(spec);
      if (
        Option.isNone(eqIdx) ||
        eqIdx.value <= 0 ||
        eqIdx.value >= spec.length - 1
      )
        return fail(`invalid --input (expected name=path): ${spec}`, 2);
      explicitInputs.push({
        name: Str.slice(0, eqIdx.value)(spec),
        path: Str.slice(eqIdx.value + 1)(spec),
      });
      i += 1;
    } else if (arg === "--jobs") {
      jobsSpec = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--runs") {
      runsRaw = requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--allow-axiom") {
      extraArgs.push("--allow-axiom", requireValue(args, i, arg));
      i += 1;
    } else if (arg === "--strict-axioms") {
      extraArgs.push("--strict-axioms");
    } else if (arg === "--parse-only") {
      extraArgs.push("--parse-only");
    } else if (arg === "--extra-arg") {
      extraArgs.push(requireValue(args, i, arg));
      i += 1;
    } else if (arg === "-h" || arg === "--help") {
      process.stdout.write(measureUsage());
      return;
    } else {
      process.stderr.write(`error: unknown option: ${arg}\n${measureUsage()}`);
      process.exit(2);
    }
  }

  if (!positiveIntPattern.test(runsRaw))
    return fail(`--runs must be a positive integer: ${runsRaw}`, 2);
  const runs = Number(runsRaw);

  if (bin === "") {
    const host = readHostFromArena(defaultArenaDir);
    bin = join(defaultArenaDir, host, "release", "proofseam-kcheck");
  }
  bin = resolve(bin);
  if (!isExecutable(bin))
    return fail(`candidate binary is not executable: ${bin}`);

  if (refBin !== "") {
    refBin = resolve(refBin);
    if (!isExecutable(refBin))
      return fail(`reference binary is not executable: ${refBin}`);
  }

  if (!isExecutable("/usr/bin/time"))
    return fail("/usr/bin/time is required but not executable");

  const perfCmd = resolvePerfCmd();

  const jobsList = Arr.filter(Str.split(/[,\s]+/u)(jobsSpec), (j) => j !== "");
  if (jobsList.length === 0) return fail("no --jobs specified", 2);
  for (const job of jobsList) {
    if (!positiveIntPattern.test(job))
      return fail(`invalid --jobs entry: ${job}`, 2);
  }

  const inputs: Array<{ readonly name: string; readonly path: string }> = [];
  if (explicitInputs.length > 0) {
    for (const entry of explicitInputs) {
      if (!isReadableFile(entry.path))
        return fail(`missing corpus input ${entry.name}=${entry.path}`);
      inputs.push(entry);
    }
  } else {
    for (const name of Str.split(/[,\s]+/u)(corpuses)) {
      if (name === "") continue;
      const inputPath = join(cacheDir, `${name}.ndjson`);
      if (!isReadableFile(inputPath))
        return fail(`missing corpus file: ${inputPath}`);
      inputs.push({ name, path: inputPath });
    }
  }
  if (inputs.length === 0) return fail("no corpora selected", 2);

  const work = mkdtempSync(join(tmpdir(), "arena-measure-"));
  try {
    process.stdout.write(`perf_cmd=${Arr.join(perfCmd, " ")}\n`);
    process.stdout.write(`bin=${bin}\n`);
    if (refBin !== "") process.stdout.write(`ref=${refBin}\n`);
    process.stdout.write(
      "label\tcorpus\tjobs\trun\texit\tinsn_G\tcyc_G\tcache_miss_M\tbranch_miss_M\tipc\twall_s\trss_MiB\tstdout_sha256\n"
    );

    for (const entry of inputs) {
      let baselineOut = "";
      for (const jobs of jobsList) {
        for (let r = 1; r <= runs; r += 1) {
          let refOut = "";
          if (refBin !== "") {
            refOut = join(work, `ref_${entry.name}_j${jobs}_r${String(r)}.out`);
            const refErr = join(
              work,
              `ref_${entry.name}_j${jobs}_r${String(r)}.err`
            );
            await runOneMeasurement({
              perfCmd,
              label: "ref",
              targetBin: refBin,
              corpus: entry.name,
              inputPath: entry.path,
              jobs,
              runIdx: r,
              extraArgs,
              outFile: refOut,
              errFile: refErr,
              work,
            });
          }

          const candOut = join(
            work,
            `cand_${entry.name}_j${jobs}_r${String(r)}.out`
          );
          const candErr = join(
            work,
            `cand_${entry.name}_j${jobs}_r${String(r)}.err`
          );
          await runOneMeasurement({
            perfCmd,
            label: "cand",
            targetBin: bin,
            corpus: entry.name,
            inputPath: entry.path,
            jobs,
            runIdx: r,
            extraArgs,
            outFile: candOut,
            errFile: candErr,
            work,
          });

          if (refBin !== "" && !filesEqual(refOut, candOut))
            return fail(
              `stdout mismatch between ref and cand on ${entry.name} --jobs ${jobs} run ${String(r)}`
            );

          if (baselineOut === "") baselineOut = candOut;
          else if (!filesEqual(baselineOut, candOut))
            return fail(
              `stdout mismatch across jobs/runs for cand on ${entry.name} --jobs ${jobs} run ${String(r)}`
            );
        }
      }
    }
  } finally {
    rmSync(work, { recursive: true, force: true });
  }
};

const usage = (): string =>
  "usage: arena-kcheck <build|run|measure> [options...]\n";

const argv = process.argv.slice(2);
const command = argv[0];
const rest = argv.slice(1);

if (command === "build") {
  await runBuild(rest);
} else if (command === "run") {
  runArena(rest);
} else if (command === "measure") {
  await runMeasure(rest);
} else if (command === "-h" || command === "--help") {
  process.stdout.write(usage());
} else {
  process.stderr.write(usage());
  process.exit(2);
}
