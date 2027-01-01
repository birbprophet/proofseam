import { createHash } from "node:crypto";
import {
  accessSync,
  constants,
  lstatSync,
  mkdirSync,
  readdirSync,
  readFileSync,
  realpathSync,
  statSync,
  writeFileSync,
} from "node:fs";
import { delimiter, join, resolve, sep } from "node:path";

import * as Arr from "effect/Array";
import * as Config from "effect/Config";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  type BenchCommand,
  DEFAULT_CONCURRENCY,
  DEFAULT_JOBS,
  DEFAULT_MIN_AVAILABLE_MEM_MIB,
  DEFAULT_PAIRS,
  DEFAULT_TIMEOUT_MS,
  type DuelOptions,
  kcheckBenchSchemaOps,
  LARGE_INPUT_BYTES_THRESHOLD,
  type MutateOptions,
} from "./schemas.ts";

const numberOrder = Order.make((a: number, b: number) => {
  if (a < b) return -1;
  if (a > b) return 1;
  return 0;
});

const decodeUtf8Strict = (bytes: Uint8Array): Result.Result<string, string> =>
  Result.try({
    try: () =>
      new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes),
    catch: () => "file content is not valid UTF-8",
  });

const readUtf8File = (filePath: string): Result.Result<string, string> =>
  Result.flatMap(
    Result.try({
      try: () => readFileSync(filePath),
      catch: (err) =>
        `failed to read file ${filePath}: ${err instanceof Error ? err.message : String(err)}`,
    }),
    decodeUtf8Strict
  );

const sha256File = (filePath: string): Result.Result<string, string> =>
  Result.try({
    try: () =>
      createHash("sha256").update(readFileSync(filePath)).digest("hex"),
    catch: (err) =>
      `failed to hash file ${filePath}: ${err instanceof Error ? err.message : String(err)}`,
  });

const sha256Bytes = (bytes: Uint8Array): string =>
  createHash("sha256").update(bytes).digest("hex");

const readEnv = (key: string, fallback = ""): string =>
  Effect.runSync(Config.String(key).pipe(Config.withDefault(fallback)));

const isExecutableFile = (filePath: string): boolean => {
  try {
    accessSync(filePath, constants.X_OK);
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
    if (isExecutableFile(candidate)) return candidate;
  }
  return undefined;
};

const hasControlChar = (raw: string): boolean => {
  for (let i = 0; i < raw.length; i += 1) {
    const codeOpt = Str.charCodeAt(i)(raw);
    if (
      Option.isSome(codeOpt) &&
      (codeOpt.value <= 0x1f || codeOpt.value === 0x7f)
    ) {
      return true;
    }
  }
  return false;
};

const rejectPathTraversal = (raw: string): Result.Result<string, string> => {
  if (raw === "" || Str.trim(raw) === "") {
    return Result.fail("path must be non-empty");
  }
  if (hasControlChar(raw)) {
    return Result.fail(`path contains control characters: ${raw}`);
  }
  const normalized = Str.replaceAll("\\", "/")(raw);
  const segments = Str.split("/")(normalized);
  if (Arr.some(segments, (segment) => segment === "..")) {
    return Result.fail(`path traversal segment '..' is forbidden: ${raw}`);
  }
  return Result.succeed(raw);
};

const validateSafeRelativePath = (
  raw: string
): Result.Result<string, string> => {
  if (raw === "" || Str.trim(raw) === "") {
    return Result.fail("relative path must be non-empty");
  }
  if (hasControlChar(raw)) {
    return Result.fail(`relative path contains control characters: ${raw}`);
  }
  if (Str.includes("\\")(raw)) {
    return Result.fail(`relative path must use POSIX '/' separators: ${raw}`);
  }
  if (
    Str.startsWith("/")(raw) ||
    kcheckBenchSchemaOps.WINDOWS_DRIVE_RE.test(raw)
  ) {
    return Result.fail(`path must be relative, not absolute: ${raw}`);
  }
  const segments = Str.split("/")(raw);
  for (const segment of segments) {
    if (segment === "" || segment === "." || segment === "..") {
      return Result.fail(`unsafe relative path segment in: ${raw}`);
    }
  }
  return Result.succeed(raw);
};

const resolvePathWithinRoot = (input: {
  readonly rootDir: string;
  readonly relPath: string;
}): Result.Result<string, string> =>
  Result.gen(function* () {
    const { rootDir, relPath } = input;
    const safeRel = yield* validateSafeRelativePath(relPath);
    const rootReal = yield* Result.try({
      try: () => {
        const st = statSync(rootDir);
        if (!st.isDirectory()) return "";
        return realpathSync(rootDir);
      },
      catch: () => `root directory does not exist: ${rootDir}`,
    });
    if (rootReal === "") {
      return yield* Result.fail(`root directory does not exist: ${rootDir}`);
    }
    const segments = Str.split("/")(safeRel);
    for (let i = 0; i < segments.length; i += 1) {
      const partial = join(rootReal, ...Arr.take(segments, i + 1));
      const isSym = yield* Result.try({
        try: () => lstatSync(partial).isSymbolicLink(),
        catch: () => `target file is missing or unreadable: ${safeRel}`,
      });
      if (isSym) {
        return yield* Result.fail(
          `target path traverses a symbolic link: ${safeRel}`
        );
      }
    }
    const fullPath = join(rootReal, safeRel);
    const isFile = yield* Result.try({
      try: () => lstatSync(fullPath).isFile(),
      catch: () => `target path is not a regular file: ${safeRel}`,
    });
    if (!isFile) {
      return yield* Result.fail(
        `target path is not a regular file: ${safeRel}`
      );
    }
    const targetReal = yield* Result.try({
      try: () => realpathSync(fullPath),
      catch: () => `cannot resolve target file: ${safeRel}`,
    });
    const rootPrefix = Str.endsWith(sep)(rootReal)
      ? rootReal
      : `${rootReal}${sep}`;
    if (!Str.startsWith(rootPrefix)(targetReal)) {
      return yield* Result.fail(`target escapes root directory: ${safeRel}`);
    }
    return targetReal;
  });

const parseStrictIntFlag = (
  flag: string,
  raw: string
): Result.Result<number, string> => {
  if (!kcheckBenchSchemaOps.UNSIGNED_INT_RE.test(raw)) {
    return Result.fail(`${flag} expects a non-negative integer, got: ${raw}`);
  }
  const value = Number(raw);
  if (!Number.isSafeInteger(value)) {
    return Result.fail(`${flag} integer out of safe range: ${raw}`);
  }
  return Result.succeed(value);
};

const readFlagValue = (
  args: ReadonlyArray<string>,
  index: number,
  flag: string
): Result.Result<string, string> => {
  const value = args[index + 1];
  if (value === undefined || value === "") {
    return Result.fail(`${flag} requires a value`);
  }
  return Result.succeed(value);
};

const parseDuelArgs = (
  args: ReadonlyArray<string>
): Result.Result<DuelOptions, string> =>
  Result.gen(function* () {
    let baselinePath: string | undefined;
    let candidatePath: string | undefined;
    let inputPath: string | undefined;
    let pairs: number | undefined;
    let jobs: number | undefined;
    let concurrency: number | undefined;
    let profiler: string | undefined;
    let minAvailableMemMib: number | undefined;
    let largeInputThresholdBytes: number | undefined;
    let timeoutMs: number | undefined;
    const extraArgs: Array<string> = [];
    let json = false;

    for (let i = 0; i < args.length; i += 1) {
      const arg = args[i] ?? "";
      if (arg === "--baseline" || arg === "--ref") {
        if (baselinePath !== undefined)
          return yield* Result.fail("duplicate --baseline/--ref flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        baselinePath = yield* rejectPathTraversal(val);
        continue;
      }
      if (arg === "--candidate" || arg === "--bin") {
        if (candidatePath !== undefined)
          return yield* Result.fail("duplicate --candidate/--bin flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        candidatePath = yield* rejectPathTraversal(val);
        continue;
      }
      if (arg === "--input") {
        if (inputPath !== undefined)
          return yield* Result.fail("duplicate --input flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        inputPath = yield* rejectPathTraversal(val);
        continue;
      }
      if (arg === "--pairs") {
        if (pairs !== undefined)
          return yield* Result.fail("duplicate --pairs flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        pairs = yield* parseStrictIntFlag(arg, val);
        continue;
      }
      if (arg === "--jobs") {
        if (jobs !== undefined)
          return yield* Result.fail("duplicate --jobs flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        jobs = yield* parseStrictIntFlag(arg, val);
        continue;
      }
      if (arg === "--concurrency") {
        if (concurrency !== undefined)
          return yield* Result.fail("duplicate --concurrency flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        concurrency = yield* parseStrictIntFlag(arg, val);
        continue;
      }
      if (arg === "--profiler") {
        if (profiler !== undefined)
          return yield* Result.fail("duplicate --profiler flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        profiler = val;
        continue;
      }
      if (arg === "--min-mem-mib") {
        if (minAvailableMemMib !== undefined)
          return yield* Result.fail("duplicate --min-mem-mib flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        minAvailableMemMib = yield* parseStrictIntFlag(arg, val);
        continue;
      }
      if (arg === "--large-threshold-bytes") {
        if (largeInputThresholdBytes !== undefined)
          return yield* Result.fail("duplicate --large-threshold-bytes flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        largeInputThresholdBytes = yield* parseStrictIntFlag(arg, val);
        continue;
      }
      if (arg === "--timeout-ms") {
        if (timeoutMs !== undefined)
          return yield* Result.fail("duplicate --timeout-ms flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        timeoutMs = yield* parseStrictIntFlag(arg, val);
        continue;
      }
      if (arg === "--extra-arg") {
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        extraArgs.push(val);
        continue;
      }
      if (arg === "--json") {
        json = true;
        continue;
      }
      return yield* Result.fail(`unknown duel flag`);
    }

    const decoded = yield* Result.mapError(
      kcheckBenchSchemaOps.decodeBenchCommand({
        mode: "duel",
        baselinePath,
        candidatePath,
        inputPath,
        pairs: pairs ?? DEFAULT_PAIRS,
        jobs: jobs ?? DEFAULT_JOBS,
        concurrency: concurrency ?? DEFAULT_CONCURRENCY,
        profiler: profiler ?? "auto",
        minAvailableMemMib: minAvailableMemMib ?? DEFAULT_MIN_AVAILABLE_MEM_MIB,
        largeInputThresholdBytes:
          largeInputThresholdBytes ?? LARGE_INPUT_BYTES_THRESHOLD,
        timeoutMs: timeoutMs ?? DEFAULT_TIMEOUT_MS,
        extraArgs,
        json,
      }),
      (err) => err.message
    );
    if (decoded.mode !== "duel") {
      return yield* Result.fail("unexpected command mode");
    }
    return decoded;
  });

const parseMutateArgs = (
  args: ReadonlyArray<string>
): Result.Result<MutateOptions, string> =>
  Result.gen(function* () {
    let manifestPath: string | undefined;
    let sourceRoot: string | undefined;
    let checkCmd: string | undefined;
    const checkArgs: Array<string> = [];
    let timeoutMs: number | undefined;
    let json = false;

    for (let i = 0; i < args.length; i += 1) {
      const arg = args[i] ?? "";
      if (arg === "--manifest") {
        if (manifestPath !== undefined)
          return yield* Result.fail("duplicate --manifest flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        manifestPath = yield* rejectPathTraversal(val);
        continue;
      }
      if (arg === "--source-root") {
        if (sourceRoot !== undefined)
          return yield* Result.fail("duplicate --source-root flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        sourceRoot = yield* rejectPathTraversal(val);
        continue;
      }
      if (arg === "--check-cmd") {
        if (checkCmd !== undefined)
          return yield* Result.fail("duplicate --check-cmd flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        checkCmd = yield* Result.mapError(
          rejectPathTraversal(val),
          () => "invalid --check-cmd path"
        );
        continue;
      }
      if (arg === "--check-arg") {
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        checkArgs.push(val);
        continue;
      }
      if (arg === "--timeout-ms") {
        if (timeoutMs !== undefined)
          return yield* Result.fail("duplicate --timeout-ms flag");
        const val = yield* readFlagValue(args, i, arg);
        i += 1;
        timeoutMs = yield* parseStrictIntFlag(arg, val);
        continue;
      }
      if (arg === "--json") {
        json = true;
        continue;
      }
      return yield* Result.fail(`unknown mutate flag`);
    }

    const decoded = yield* Result.mapError(
      kcheckBenchSchemaOps.decodeBenchCommand({
        mode: "mutate",
        manifestPath,
        sourceRoot,
        checkCmd,
        checkArgs,
        timeoutMs: timeoutMs ?? DEFAULT_TIMEOUT_MS,
        json,
      }),
      (err) => err.message
    );
    if (decoded.mode !== "mutate") {
      return yield* Result.fail("unexpected command mode");
    }
    return decoded;
  });

const parseBenchArgs = (
  argv: ReadonlyArray<string>
): Result.Result<BenchCommand, string> => {
  const mode = argv[0];
  const rest = Arr.drop(argv, 1);
  if (mode === "duel") return parseDuelArgs(rest);
  if (mode === "mutate") return parseMutateArgs(rest);
  return Result.fail(
    `unknown or missing subcommand: ${mode ?? "<none>"} (expected duel or mutate)`
  );
};

const applyExactSingleMatch = (input: {
  readonly source: string;
  readonly find: string;
  readonly replace: string;
}): Result.Result<string, string> => {
  const { source, find, replace } = input;
  if (find === "") {
    return Result.fail("mutation find pattern must be non-empty");
  }
  if (find === replace) {
    return Result.fail("mutation find and replace must differ");
  }
  const firstOpt = Str.indexOf(find)(source);
  if (Option.isNone(firstOpt)) {
    return Result.fail("mutation find pattern matched 0 times");
  }
  const first = firstOpt.value;
  const rest = Str.slice(first + 1)(source);
  if (Option.isSome(Str.indexOf(find)(rest))) {
    return Result.fail("mutation find pattern matched more than once");
  }
  return Result.succeed(
    `${Str.slice(0, first)(source)}${replace}${Str.slice(first + find.length)(source)}`
  );
};

const restoreExactSingleMatch = (input: {
  readonly mutated: string;
  readonly find: string;
  readonly replace: string;
  readonly original: string;
}): Result.Result<string, string> => {
  const { mutated, find, replace, original } = input;
  const expectedMutated = applyExactSingleMatch({
    source: original,
    find,
    replace,
  });
  if (Result.isFailure(expectedMutated)) {
    return expectedMutated;
  }
  if (mutated !== expectedMutated.success) {
    return Result.fail(
      "mutated source does not match expected single-match transformation"
    );
  }
  return Result.succeed(original);
};

const sourceDigest = (root: string, destination?: string): string => {
  const hash = createHash("sha256");
  const visit = (relative: string): void => {
    const dir = join(root, relative);
    const entries = Arr.sort(readdirSync(dir), Str.Order);
    for (const name of entries) {
      if (name === ".git" || name === "node_modules") continue;
      const path = join(relative, name);
      const file = join(root, path);
      const st = lstatSync(file);
      hash
        .update(path)
        .update("\0")
        .update(String(st.mode & 0o7777))
        .update("\0");
      if (st.isDirectory()) {
        hash.update("D");
        if (destination !== undefined) mkdirSync(join(destination, path));
        visit(path);
      } else if (st.isFile()) {
        const bytes = readFileSync(file);
        hash.update(`F${String(bytes.length)}:`).update(bytes);
        if (destination !== undefined)
          writeFileSync(join(destination, path), bytes, {
            flag: "wx",
            mode: st.mode & 0o777,
          });
      } else {
        throw new Error("unsupported source file");
      }
    }
  };
  visit("");
  return hash.digest("hex");
};

export const kcheckBenchFsArgsOps = {
  applyExactSingleMatch,
  decodeUtf8Strict,
  findOnPath,
  isExecutableFile,
  numberOrder,
  parseBenchArgs,
  readEnv,
  readUtf8File,
  rejectPathTraversal,
  resolvePathWithinRoot,
  restoreExactSingleMatch,
  sha256Bytes,
  sha256File,
  sourceDigest,
  validateSafeRelativePath,
};
