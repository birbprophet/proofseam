import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { cpus, homedir, tmpdir } from "node:os";
import { basename, join, resolve } from "node:path";

import * as Arr from "effect/Array";
import * as Num from "effect/Number";

import { corpusOps } from "./corpus.ts";
import { parityReportOps } from "./parity-report.ts";
import { resolveBuildPaths, ROOT, runtimeOps } from "./runtime.ts";
import { parseSha256Sums } from "./stats-parity.ts";
import {
  DEFAULT_ROUND_NAME,
  DEFAULT_TIMEOUT_MS,
  type ParityCorpusSpec,
  PINNED_ARENA_COUNTS,
  PINNED_ARENA_TARBALL,
  PINNED_ARENA_TARBALL_SHA256,
  POSITIVE_INT_PATTERN,
  type ReportVal,
} from "./types.ts";

const parityUsage = (): string =>
  "usage: arena-kcheck parity [--bin <path>] [--ref <path>] [--repo <dir>] [--out-dir <dir>] [--cache-dir <dir>] [--corpus-dir <dir>] [--round-dir <dir>] [--round-archive <path>] [--require-round] [--jobs <n>] [--concurrency <n>] [--timeout-ms <n>] [--allow-axiom <name>]... [--strict-axioms] [--max-steps <n>] [--max-depth <n>] [--max-nodes <n>] [--parse-only] [--extra-arg <arg>]... [--json <path>] [--fail-on-diff] [--dry-run]\n";

const runParity = async (args: ReadonlyArray<string>): Promise<void> => {
  let bin = "";
  let refBin = "";
  let repoFlag = "";
  let outDirFlag = "";
  let cacheDir = join(homedir(), "kcheck-bench-cache");
  let corpusDirFlag = "";
  let roundDirFlag = "";
  let roundArchiveFlag = "";
  let requireRound = false;
  let jobsRaw = "1";
  let concurrencyRaw = String(
    Num.clamp(cpus().length, { minimum: 1, maximum: 8 })
  );
  let timeoutMsRaw = String(DEFAULT_TIMEOUT_MS);
  let jsonOutPath = "";
  let failOnDiff = false;
  let dryRun = false;
  const extraFlags: Array<string> = [];

  for (let i = 0; i < args.length; i += 1) {
    const arg = args[i] ?? "";
    if (arg === "--bin") {
      bin = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--ref") {
      refBin = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--repo") {
      repoFlag = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--out-dir") {
      outDirFlag = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--cache-dir") {
      cacheDir = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--corpus-dir") {
      corpusDirFlag = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--round-dir") {
      roundDirFlag = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--round-archive") {
      roundArchiveFlag = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--require-round") {
      requireRound = true;
    } else if (arg === "--jobs") {
      jobsRaw = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--concurrency") {
      concurrencyRaw = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--timeout-ms") {
      timeoutMsRaw = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--allow-axiom") {
      extraFlags.push("--allow-axiom", runtimeOps.requireValue(args, i, arg));
      i += 1;
    } else if (arg === "--strict-axioms") {
      extraFlags.push("--strict-axioms");
    } else if (arg === "--parse-only") {
      extraFlags.push("--parse-only");
    } else if (arg === "--max-steps") {
      extraFlags.push("--max-steps", runtimeOps.requireValue(args, i, arg));
      i += 1;
    } else if (arg === "--max-depth") {
      extraFlags.push("--max-depth", runtimeOps.requireValue(args, i, arg));
      i += 1;
    } else if (arg === "--max-nodes") {
      extraFlags.push("--max-nodes", runtimeOps.requireValue(args, i, arg));
      i += 1;
    } else if (arg === "--extra-arg") {
      extraFlags.push(runtimeOps.requireValue(args, i, arg));
      i += 1;
    } else if (arg === "--json") {
      jsonOutPath = runtimeOps.requireValue(args, i, arg);
      i += 1;
    } else if (arg === "--fail-on-diff") {
      failOnDiff = true;
    } else if (arg === "--dry-run") {
      dryRun = true;
    } else if (arg === "-h" || arg === "--help") {
      process.stdout.write(parityUsage());
      return;
    } else {
      process.stderr.write(`error: unknown option: ${arg}\n${parityUsage()}`);
      process.exit(2);
    }
  }

  if (!POSITIVE_INT_PATTERN.test(jobsRaw))
    return runtimeOps.fail(`--jobs must be a positive integer: ${jobsRaw}`, 2);
  if (!POSITIVE_INT_PATTERN.test(concurrencyRaw))
    return runtimeOps.fail(
      `--concurrency must be a positive integer: ${concurrencyRaw}`,
      2
    );
  if (!POSITIVE_INT_PATTERN.test(timeoutMsRaw))
    return runtimeOps.fail(
      `--timeout-ms must be a positive integer: ${timeoutMsRaw}`,
      2
    );

  const concurrency = Number(concurrencyRaw);
  const timeoutMs = Number(timeoutMsRaw);
  const kcheckFlags = ["--jobs", jobsRaw, ...extraFlags];

  if (bin === "") {
    const paths = resolveBuildPaths({
      repoFlag,
      outDirFlag,
      defaultRoot: ROOT,
    });
    const host = runtimeOps.readHostFromArena(paths.outDir);
    bin = join(paths.outDir, host, "release", "proofseam-kcheck");
  }
  bin = resolve(bin);
  if (!runtimeOps.isExecutable(bin))
    return runtimeOps.fail(`candidate binary is not executable: ${bin}`);

  if (refBin !== "") {
    refBin = resolve(refBin);
    if (!runtimeOps.isExecutable(refBin))
      return runtimeOps.fail(`reference binary is not executable: ${refBin}`);
  }

  const shaSumsPath = join(cacheDir, "SHA256SUMS");
  const expectedSums = runtimeOps.isReadableNonEmptyFile(shaSumsPath)
    ? parseSha256Sums(runtimeOps.readUtf8Strict(shaSumsPath))
    : new Map<string, string>();

  const work = mkdtempSync(join(tmpdir(), "arena-parity-"));
  try {
    const corpora: Array<ParityCorpusSpec> = [];

    if (corpusDirFlag !== "") {
      const resolvedCorpus = resolve(corpusDirFlag);
      if (!runtimeOps.isReadableDir(resolvedCorpus)) {
        return runtimeOps.fail(
          `--corpus-dir is not readable: ${resolvedCorpus}`
        );
      }
      corpora.push({
        name: basename(resolvedCorpus),
        dirPath: resolvedCorpus,
        archivePath: "",
        archiveSha256: "",
        pinnedCounts: undefined,
        pinnedArchiveSha256: undefined,
        tempRoot: "",
      });
    } else {
      const arenaArchive = join(cacheDir, PINNED_ARENA_TARBALL);
      const arenaDir = join(cacheDir, "arena");
      const hasArchive = runtimeOps.isReadableNonEmptyFile(arenaArchive);
      const hasDir = runtimeOps.isReadableDir(arenaDir);
      if (!hasArchive && !hasDir) {
        return runtimeOps.fail(
          `neither ${arenaDir} nor ${arenaArchive} found in cache dir ${cacheDir}`
        );
      }
      const archiveSha = hasArchive
        ? await corpusOps.verifyArchiveDigest(
            arenaArchive,
            expectedSums,
            PINNED_ARENA_TARBALL_SHA256,
            "arena"
          )
        : "";
      let dirPath = arenaDir;
      let tempRoot = "";
      if (!hasDir) {
        tempRoot = join(work, "arena");
        corpusOps.extractTarArchive(arenaArchive, tempRoot);
        dirPath = tempRoot;
      }
      corpora.push({
        name: "arena",
        dirPath,
        archivePath: hasArchive ? arenaArchive : "",
        archiveSha256: archiveSha,
        pinnedCounts: PINNED_ARENA_COUNTS,
        pinnedArchiveSha256: PINNED_ARENA_TARBALL_SHA256,
        tempRoot,
      });

      const defaultRoundDir = join(cacheDir, DEFAULT_ROUND_NAME);
      const defaultRoundArchive = join(
        cacheDir,
        `${DEFAULT_ROUND_NAME}.tar.gz`
      );
      const roundDir =
        roundDirFlag !== "" ? resolve(roundDirFlag) : defaultRoundDir;
      const roundArchive =
        roundArchiveFlag !== ""
          ? resolve(roundArchiveFlag)
          : defaultRoundArchive;
      const hasRoundDir = runtimeOps.isReadableDir(roundDir);
      const hasRoundArchive = runtimeOps.isReadableNonEmptyFile(roundArchive);

      if (roundDirFlag !== "" && !hasRoundDir) {
        return runtimeOps.fail(`--round-dir is not readable: ${roundDir}`);
      }
      if (roundArchiveFlag !== "" && !hasRoundArchive) {
        return runtimeOps.fail(
          `--round-archive is missing or empty: ${roundArchive}`
        );
      }

      if (hasRoundDir || hasRoundArchive) {
        const roundSha = hasRoundArchive
          ? await corpusOps.verifyArchiveDigest(
              roundArchive,
              expectedSums,
              undefined,
              DEFAULT_ROUND_NAME
            )
          : "";
        let roundTargetDir = roundDir;
        let roundTemp = "";
        if (!hasRoundDir) {
          roundTemp = join(work, DEFAULT_ROUND_NAME);
          corpusOps.extractTarArchive(roundArchive, roundTemp);
          roundTargetDir = roundTemp;
        }
        corpora.push({
          name: DEFAULT_ROUND_NAME,
          dirPath: roundTargetDir,
          archivePath: hasRoundArchive ? roundArchive : "",
          archiveSha256: roundSha,
          pinnedCounts: undefined,
          pinnedArchiveSha256: undefined,
          tempRoot: roundTemp,
        });
      } else if (requireRound) {
        return runtimeOps.fail(
          `${DEFAULT_ROUND_NAME} corpus not found (checked ${roundDir} and ${roundArchive})`
        );
      }
    }

    const [binSha, refSha] = await Promise.all([
      runtimeOps.sha256File(bin),
      refBin === "" ? Promise.resolve("") : runtimeOps.sha256File(refBin),
    ]);

    process.stdout.write(`bin=${bin}\n`);
    process.stdout.write(`bin_sha256=${binSha}\n`);
    if (refBin !== "") {
      process.stdout.write(`ref=${refBin}\n`);
      process.stdout.write(`ref_sha256=${refSha}\n`);
    }
    process.stdout.write(`flags=${Arr.join(kcheckFlags, " ")}\n`);
    process.stdout.write(`concurrency=${String(concurrency)}\n`);
    process.stdout.write(`timeout_ms=${String(timeoutMs)}\n`);
    if (
      corpusDirFlag === "" &&
      !Arr.some(corpora, (c) => c.name === DEFAULT_ROUND_NAME)
    ) {
      process.stdout.write(`round_2026_12=absent\n`);
    }

    const jsonReports: Array<Readonly<Record<string, ReportVal>>> = [];
    let overallOk = true;

    for (const corpus of corpora) {
      const loaded = await corpusOps.loadCorpusCases(
        corpus.dirPath,
        corpus.name,
        corpus.pinnedCounts
      );

      process.stdout.write(`\n[corpus:${corpus.name}]\n`);
      process.stdout.write(`corpus_dir=${corpus.dirPath}\n`);
      if (corpus.archivePath !== "") {
        process.stdout.write(`archive_path=${corpus.archivePath}\n`);
        process.stdout.write(`archive_sha256=${corpus.archiveSha256}\n`);
      }
      process.stdout.write(`manifest_sha256=${loaded.manifestSha256}\n`);
      process.stdout.write(
        `cases_total=${String(loaded.cases.length)} good=${String(loaded.goodCount)} bad=${String(loaded.badCount)}\n`
      );

      if (dryRun) {
        process.stdout.write("status=dry-run\n");
        jsonReports.push({
          name: corpus.name,
          dir: corpus.dirPath,
          archivePath: corpus.archivePath || null,
          archiveSha256: corpus.archiveSha256 || null,
          manifestSha256: loaded.manifestSha256,
          counts: {
            total: loaded.cases.length,
            good: loaded.goodCount,
            bad: loaded.badCount,
          },
          dryRun: true,
        });
        continue;
      }

      const candResults = await corpusOps.mapWithConcurrency(
        loaded.cases,
        concurrency,
        (item) =>
          corpusOps.runOneParityCase({
            bin,
            casePath: item.path,
            fullPath: item.fullPath,
            expected: item.expected,
            flags: kcheckFlags,
            timeoutMs,
          })
      );

      const refResults =
        refBin === ""
          ? []
          : await corpusOps.mapWithConcurrency(
              loaded.cases,
              concurrency,
              (item) =>
                corpusOps.runOneParityCase({
                  bin: refBin,
                  casePath: item.path,
                  fullPath: item.fullPath,
                  expected: item.expected,
                  flags: kcheckFlags,
                  timeoutMs,
                })
            );

      const outcome = parityReportOps.reportCorpusParity({
        corpus,
        totalCases: loaded.cases.length,
        goodCount: loaded.goodCount,
        badCount: loaded.badCount,
        manifestSha256: loaded.manifestSha256,
        candResults,
        refResults,
        refBin,
        failOnDiff,
      });
      if (!outcome.ok) overallOk = false;
      jsonReports.push(outcome.report);
    }

    if (jsonOutPath !== "") {
      const resolvedJson = resolve(jsonOutPath);
      const payload = runtimeOps.encodeJsonPretty({
        bin,
        binSha256: binSha,
        ref: refBin === "" ? null : refBin,
        refSha256: refSha === "" ? null : refSha,
        flags: kcheckFlags,
        concurrency,
        timeoutMs,
        dryRun,
        ok: overallOk,
        corpora: jsonReports,
      });
      writeFileSync(resolvedJson, `${payload}\n`, "utf8");
      process.stdout.write(`json_receipt=${resolvedJson}\n`);
    }

    if (!overallOk) {
      process.exit(1);
    }
  } finally {
    rmSync(work, { recursive: true, force: true });
  }
};

export const parityCmdOps = {
  runParity,
};
