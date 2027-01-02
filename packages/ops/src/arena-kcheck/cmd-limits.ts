import { mkdtempSync, rmSync } from "node:fs";
import { tmpdir } from "node:os";
import { basename, join, resolve } from "node:path";

import * as Arr from "effect/Array";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { parseLimitsArgs, resolveLimitsFileTimeoutMs } from "./args-limits.ts";
import { corpusOps } from "./corpus.ts";
import { compareLimits } from "./limits-compare.ts";
import { classifyLimitProbe, formatLimitRow } from "./limits-search.ts";
import { CorpusError, resolveBuildPaths, ROOT, runtimeOps } from "./runtime.ts";
import { parseSha256Sums } from "./stats-parity.ts";
import {
  DEFAULT_ROUND_NAME,
  type LimitComparisonSummary,
  type LimitFlag,
  PINNED_ARENA_COUNTS,
  PINNED_ARENA_TARBALL,
  PINNED_ARENA_TARBALL_SHA256,
} from "./types.ts";

const limitsUsage = (): string =>
  "usage: arena-kcheck limits --ref <path> [--bin <path>] [--repo <dir>] [--out-dir <dir>] [--cache-dir <dir>] [--corpus <arena|round-2026-12|all|path>] [--corpus-dir <dir>] [--round-dir <dir>] [--round-archive <path>] [--files <path>...] [--sample <n>] [--flags <steps,depth,nodes>] [--max-cap <n>] [--timeout-ms <n>] [--file-timeout-ms <n>] [--jobs <1,64>] [--allow-axiom <name>]... [--strict-axioms] [--extra-arg <arg>]... [--fail-on-regression|--no-fail-on-regression]\n";

const runLimits = async (args: ReadonlyArray<string>): Promise<void> => {
  const parsed = parseLimitsArgs(args);
  if (!parsed.ok) {
    process.stderr.write(`error: ${parsed.error}\n${limitsUsage()}`);
    process.exit(2);
  }
  if (parsed.help) {
    process.stdout.write(limitsUsage());
    return;
  }
  const opts = parsed.value;

  let bin = opts.bin;
  if (bin === "") {
    const paths = resolveBuildPaths({
      repoFlag: opts.repoFlag,
      outDirFlag: opts.outDirFlag,
      defaultRoot: ROOT,
    });
    const host = runtimeOps.readHostFromArena(paths.outDir);
    bin = join(paths.outDir, host, "release", "proofseam-kcheck");
  }
  bin = resolve(bin);
  if (!runtimeOps.isExecutable(bin)) {
    return runtimeOps.fail(`candidate binary is not executable: ${bin}`);
  }
  const refBin = resolve(opts.refBin);
  if (!runtimeOps.isExecutable(refBin)) {
    return runtimeOps.fail(`reference binary is not executable: ${refBin}`);
  }

  const exitWithError = (message: string, code = 1): void => {
    process.stderr.write(`error: ${message}\n`);
    process.exitCode = code;
  };

  const throwCorpusError = (message: string): never => {
    throw CorpusError.make({ message });
  };

  let work: string | undefined;
  try {
    const selectedFiles: Array<string> = [];

    if (opts.files.length > 0) {
      for (const item of opts.files) {
        const resolved = resolve(item);
        if (!runtimeOps.isReadableFile(resolved)) {
          exitWithError(`file is not readable: ${resolved}`);
          return;
        }
        selectedFiles.push(resolved);
      }
    } else if (opts.corpusDirFlag !== "") {
      const resolvedDir = resolve(opts.corpusDirFlag);
      if (!runtimeOps.isReadableDir(resolvedDir)) {
        exitWithError(`--corpus-dir is not readable: ${resolvedDir}`);
        return;
      }
      const loaded = await corpusOps.loadCorpusCases(
        resolvedDir,
        basename(resolvedDir),
        undefined,
        throwCorpusError
      );
      for (const item of loaded.cases) {
        if (item.expected === "accept") selectedFiles.push(item.fullPath);
      }
    } else {
      const mode = opts.corpus === "" ? "all" : opts.corpus;
      const shaSumsPath = join(opts.cacheDir, "SHA256SUMS");
      const expectedSums = runtimeOps.isReadableNonEmptyFile(shaSumsPath)
        ? parseSha256Sums(runtimeOps.readUtf8Strict(shaSumsPath))
        : new Map<string, string>();

      const addCorpusFromCache = async (
        name: "arena" | typeof DEFAULT_ROUND_NAME,
        required: boolean
      ): Promise<boolean> => {
        const dirFlag = name === DEFAULT_ROUND_NAME ? opts.roundDirFlag : "";
        const archiveFlag =
          name === DEFAULT_ROUND_NAME ? opts.roundArchiveFlag : "";
        const targetDir =
          dirFlag !== "" ? resolve(dirFlag) : join(opts.cacheDir, name);
        const archivePath =
          archiveFlag !== ""
            ? resolve(archiveFlag)
            : join(
                opts.cacheDir,
                name === "arena"
                  ? PINNED_ARENA_TARBALL
                  : `${DEFAULT_ROUND_NAME}.tar.gz`
              );
        const hasDir = runtimeOps.isReadableDir(targetDir);
        const hasArchive = runtimeOps.isReadableNonEmptyFile(archivePath);
        if (!hasDir && !hasArchive) {
          if (required) {
            exitWithError(
              `corpus ${name} not found (checked ${targetDir} and ${archivePath})`
            );
            return false;
          }
          return true;
        }
        if (hasArchive) {
          await corpusOps.verifyArchiveDigest(
            archivePath,
            expectedSums,
            name === "arena" ? PINNED_ARENA_TARBALL_SHA256 : undefined,
            name,
            throwCorpusError
          );
        }
        let dirPath = targetDir;
        if (!hasDir) {
          work ??= mkdtempSync(join(tmpdir(), "arena-limits-"));
          dirPath = join(work, name);
          corpusOps.extractTarArchive(archivePath, dirPath, throwCorpusError);
        }
        const loaded = await corpusOps.loadCorpusCases(
          dirPath,
          name,
          name === "arena" ? PINNED_ARENA_COUNTS : undefined,
          throwCorpusError
        );
        for (const item of loaded.cases) {
          if (item.expected === "accept") selectedFiles.push(item.fullPath);
        }
        return true;
      };

      if (mode === "arena") {
        if (!(await addCorpusFromCache("arena", true))) return;
      } else if (mode === DEFAULT_ROUND_NAME) {
        if (!(await addCorpusFromCache(DEFAULT_ROUND_NAME, true))) return;
      } else if (mode === "all") {
        if (!(await addCorpusFromCache("arena", true))) return;
        if (!(await addCorpusFromCache(DEFAULT_ROUND_NAME, false))) return;
      } else {
        const resolved = resolve(mode);
        if (runtimeOps.isReadableFile(resolved)) {
          selectedFiles.push(resolved);
        } else if (runtimeOps.isReadableDir(resolved)) {
          const loaded = await corpusOps.loadCorpusCases(
            resolved,
            basename(resolved),
            undefined,
            throwCorpusError
          );
          for (const item of loaded.cases) {
            if (item.expected === "accept") selectedFiles.push(item.fullPath);
          }
        } else {
          exitWithError(
            `unknown --corpus value (expected arena, ${DEFAULT_ROUND_NAME}, all, or readable path): ${mode}`,
            2
          );
          return;
        }
      }
    }

    const sortedUnique = Arr.sort([...new Set(selectedFiles)], Str.Order);
    if (sortedUnique.length === 0) {
      exitWithError("no files selected for limits check", 2);
      return;
    }
    const finalFiles =
      opts.sample === undefined || opts.sample >= sortedUnique.length
        ? sortedUnique
        : sortedUnique.slice(0, opts.sample);

    const caps: Partial<Record<LimitFlag, number>> =
      opts.maxCap === undefined
        ? {}
        : {
            "max-steps": opts.maxCap,
            "max-depth": opts.maxCap,
            "max-nodes": opts.maxCap,
          };

    const jobsCount = Number(opts.jobs);
    const effectiveFileTimeoutMs = resolveLimitsFileTimeoutMs({
      fileTimeoutMs: opts.fileTimeoutMs,
      sample: opts.sample,
      timeoutMs: opts.timeoutMs,
    });

    process.stdout.write(`bin=${bin}\n`);
    process.stdout.write(`ref=${refBin}\n`);
    process.stdout.write(`files=${String(finalFiles.length)}\n`);
    process.stdout.write(`flags=${Arr.join(opts.flags, ",")}\n`);
    process.stdout.write(`jobs=${opts.jobs}\n`);
    process.stdout.write(`timeout_ms=${String(opts.timeoutMs)}\n`);
    process.stdout.write(
      `file_timeout_ms=${effectiveFileTimeoutMs === undefined ? "none" : String(effectiveFileTimeoutMs)}\n`
    );
    process.stdout.write(
      `fail_on_regression=${String(opts.failOnRegression)}\n`
    );
    process.stdout.write("file\tflag\tref\tcand\tdelta\tstatus\n");

    const tracker = runtimeOps.createChildTracker();
    const onSigint = (): void => {
      tracker.abort("SIGINT");
    };
    const onSigterm = (): void => {
      tracker.abort("SIGTERM");
    };
    process.on("SIGINT", onSigint);
    process.on("SIGTERM", onSigterm);

    let summary: LimitComparisonSummary;
    try {
      summary = await compareLimits({
        files: finalFiles,
        flags: opts.flags,
        caps,
        failOnRegression: opts.failOnRegression,
        jobs: jobsCount,
        ...(effectiveFileTimeoutMs === undefined
          ? {}
          : { fileTimeoutMs: effectiveFileTimeoutMs }),
        isAborted: tracker.isAborted,
        abortReason: tracker.reason,
        onRow: (row) => {
          process.stdout.write(`${formatLimitRow(row)}\n`);
        },
        probe: async ({ side, file, flag, limit, remainingFileMs }) => {
          if (tracker.isAborted()) {
            return { status: "error", reason: "aborted" };
          }
          if (remainingFileMs !== undefined && remainingFileMs <= 0) {
            return { status: "error", reason: "budget_exceeded" };
          }
          const hitFileBudget =
            remainingFileMs !== undefined && remainingFileMs < opts.timeoutMs;
          const effectiveTimeoutMs =
            remainingFileMs === undefined
              ? opts.timeoutMs
              : Math.min(opts.timeoutMs, remainingFileMs);
          const targetBin = side === "ref" ? refBin : bin;
          const result = await corpusOps.runOneParityCase({
            bin: targetBin,
            casePath: basename(file),
            fullPath: file,
            expected: "accept",
            flags: [
              ...opts.extraArgs,
              "--jobs",
              "1",
              `--${flag}`,
              String(limit),
            ],
            timeoutMs: effectiveTimeoutMs,
            tracker,
          });
          if (tracker.isAborted()) {
            return { status: "error", reason: "aborted" };
          }
          if (result.outcome === "timeout" && hitFileBudget) {
            return { status: "error", reason: "budget_exceeded" };
          }
          return classifyLimitProbe({
            exitCode: result.exitCode,
            timedOut: result.outcome === "timeout",
            stdoutSha256: result.stdoutSha256,
          });
        },
      });
    } finally {
      process.off("SIGINT", onSigint);
      process.off("SIGTERM", onSigterm);
    }

    process.stdout.write(
      `checked=${String(summary.checked)} improved=${String(summary.improved)} same=${String(summary.same)} regressed=${String(summary.regressed)} max_regression=${String(summary.maxRegression)} timed_out=${String(summary.timedOut)} budgeted=${String(summary.budgeted)} errors=${String(summary.errored)}\n`
    );
    process.stdout.write(
      `status=${summary.ok ? "ok" : `fail (${summary.failureReason ?? "unknown"})`}\n`
    );

    if (summary.aborted) {
      const reason = tracker.reason();
      process.exitCode = reason === "SIGTERM" ? 143 : 130;
      return;
    }
    if (!summary.ok) {
      process.exitCode = 1;
      return;
    }
  } catch (err) {
    if (Schema.is(CorpusError)(err)) {
      exitWithError(err.message);
      return;
    }
    throw err;
  } finally {
    if (work !== undefined) {
      rmSync(work, { recursive: true, force: true });
    }
  }
};

export const limitsCmdOps = {
  runLimits,
};
