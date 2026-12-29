import * as fs from "node:fs";
import * as path from "node:path";

import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { countLines, scanMarkers } from "./scan.ts";
import {
  MARKERS,
  MAX_TCB_FILE_BYTES,
  MAX_TCB_MANIFEST_BYTES,
  parseTcbManifest,
  type TcbManifest,
  type TcbManifestEntry,
  type TcbMarker,
} from "./schema.ts";

export const MANIFEST_FILE =
  "packages/ops/src/tcb-manifest-guard/tcb.manifest.json";

export const TRUST_ROOT_RULES = [
  {
    dir: "lean",
    ext: ".lean",
    excludeDirs: ["lean/.lake", "lean/pbt"] as ReadonlyArray<string>,
    excludeFiles: [] as ReadonlyArray<string>,
  },
  {
    dir: "rust/proofseam-kcheck-core/src",
    ext: ".rs",
    excludeDirs: [
      "rust/proofseam-kcheck-core/src/nbe/check",
      "rust/proofseam-kcheck-core/src/nbe/constant",
    ] as ReadonlyArray<string>,
    excludeFiles: [
      "rust/proofseam-kcheck-core/src/nbe/value.rs",
      "rust/proofseam-kcheck-core/src/nbe/eval.rs",
      "rust/proofseam-kcheck-core/src/nbe/check.rs",
      "rust/proofseam-kcheck-core/src/nbe/constant.rs",
    ] as ReadonlyArray<string>,
  },
  {
    dir: "packages/core/src/verifier",
    ext: ".ts",
    excludeDirs: [] as ReadonlyArray<string>,
    excludeFiles: [] as ReadonlyArray<string>,
  },
] as const;

const OPEN_FLAGS =
  fs.constants.O_RDONLY | fs.constants.O_NOFOLLOW | fs.constants.O_NONBLOCK;

const READ_CHUNK_BYTES = 65_536;

const isEloopError = (error: unknown): boolean =>
  typeof error === "object" &&
  error !== null &&
  "code" in error &&
  error.code === "ELOOP";

const decodeUtf8Fatal = (
  bytes: Buffer,
  label: string
): Result.Result<string, string> =>
  Result.try({
    try: () =>
      new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes),
    catch: () => `${label}: invalid UTF-8 bytes`,
  });

const readBoundedFromFd = (
  fd: number,
  relPath: string,
  maxBytes: number
): Result.Result<Buffer, string> => {
  const chunks: Array<Buffer> = [];
  let total = 0;
  for (;;) {
    const remaining = maxBytes - total + 1;
    const buf = Buffer.allocUnsafe(Math.min(READ_CHUNK_BYTES, remaining));
    const bytesRead = fs.readSync(fd, buf, 0, buf.length, null);
    if (bytesRead === 0) {
      return Result.succeed(Buffer.concat(chunks, total));
    }
    total += bytesRead;
    if (total > maxBytes) {
      return Result.fail(
        `${relPath}: file exceeds maximum size of ${String(maxBytes)} bytes`
      );
    }
    chunks.push(buf.subarray(0, bytesRead));
  }
};

const readConfinedRegularFile = (
  rootReal: string,
  relPath: string,
  maxBytes: number
): Result.Result<string, string> =>
  Result.flatMap(
    Result.try({
      try: () => {
        const segments = Str.split("/")(relPath);
        let current = rootReal;
        let lastStat: fs.Stats | undefined;
        for (let i = 0; i < segments.length; i += 1) {
          const segment = segments[i] ?? "";
          current = path.join(current, segment);
          const stat = fs.lstatSync(current);
          if (stat.isSymbolicLink()) {
            return Result.fail(`${relPath}: symbolic link is not allowed`);
          }
          const isLast = i === segments.length - 1;
          if (isLast) {
            if (!stat.isFile()) {
              return Result.fail(`${relPath}: not a regular file`);
            }
            lastStat = stat;
          } else if (!stat.isDirectory()) {
            return Result.fail(`${relPath}: parent path is not a directory`);
          }
        }
        const resolved = fs.realpathSync.native(current);
        const prefix = Str.endsWith(rootReal, path.sep)
          ? rootReal
          : `${rootReal}${path.sep}`;
        if (!Str.startsWith(resolved, prefix)) {
          return Result.fail(`${relPath}: path escapes repository root`);
        }
        const fd = fs.openSync(resolved, OPEN_FLAGS);
        try {
          const fdStat = fs.fstatSync(fd);
          if (!fdStat.isFile()) {
            return Result.fail(`${relPath}: not a regular file`);
          }
          if (
            lastStat !== undefined &&
            (fdStat.dev !== lastStat.dev || fdStat.ino !== lastStat.ino)
          ) {
            return Result.fail(`${relPath}: file changed during inspection`);
          }
          if (fdStat.size > maxBytes) {
            return Result.fail(
              `${relPath}: file exceeds maximum size of ${String(maxBytes)} bytes`
            );
          }
          return readBoundedFromFd(fd, relPath, maxBytes);
        } finally {
          fs.closeSync(fd);
        }
      },
      catch: (error) => {
        if (isEloopError(error)) {
          return `${relPath}: symbolic link is not allowed`;
        }
        const detail = error instanceof Error ? error.message : String(error);
        return `${relPath}: unreadable file (${detail})`;
      },
    }),
    (inner) => Result.flatMap(inner, (bytes) => decodeUtf8Fatal(bytes, relPath))
  );

const isExcludedTestFile = (ext: string, name: string): boolean => {
  if (ext === ".rs") {
    return Str.endsWith(name, "_test.rs") || name === "tests.rs";
  }
  if (ext === ".ts") {
    return Str.endsWith(name, ".test.ts") || Str.endsWith(name, ".fake.ts");
  }
  return false;
};

export const checkTrustRootCoverage = (input: {
  readonly rootReal: string;
  readonly manifest: TcbManifest;
}): ReadonlyArray<string> => {
  const { rootReal, manifest } = input;
  const manifestPaths = new Set(Arr.map(manifest.files, (f) => f.path));
  const problems: Array<string> = [];

  for (const rule of TRUST_ROOT_RULES) {
    const excludeDirSet = new Set(rule.excludeDirs);
    const excludeFileSet = new Set(rule.excludeFiles);
    for (const excluded of rule.excludeFiles) {
      if (manifestPaths.has(excluded)) {
        problems.push(`${excluded}: excluded hot-path file must not be pinned`);
      }
    }
    for (const excludedDir of rule.excludeDirs) {
      const dirPrefix = `${excludedDir}/`;
      for (const entry of manifest.files) {
        if (Str.startsWith(entry.path, dirPrefix)) {
          problems.push(
            `${entry.path}: excluded directory file must not be pinned`
          );
        }
      }
    }

    const dirSegments = Str.split("/")(rule.dir);
    let current = rootReal;
    let dirOk = true;
    for (const segment of dirSegments) {
      current = path.join(current, segment);
      const statResult = Result.try({
        try: () => fs.lstatSync(current),
        catch: () => undefined,
      });
      if (Result.isFailure(statResult)) {
        problems.push(`${rule.dir}: missing trust-root directory`);
        dirOk = false;
        break;
      }
      if (statResult.success.isSymbolicLink()) {
        problems.push(
          `${rule.dir}: symbolic link is not allowed in trust-root directory`
        );
        dirOk = false;
        break;
      }
      if (!statResult.success.isDirectory()) {
        problems.push(`${rule.dir}: trust-root path is not a directory`);
        dirOk = false;
        break;
      }
    }
    if (!dirOk) {
      continue;
    }

    const walk = (relDir: string): void => {
      const absDir = path.join(rootReal, relDir);
      const entriesResult = Result.try({
        try: () => fs.readdirSync(absDir, { withFileTypes: true }),
        catch: (error) =>
          error instanceof Error ? error.message : String(error),
      });
      if (Result.isFailure(entriesResult)) {
        problems.push(
          `${relDir}: unreadable trust-root directory (${entriesResult.failure})`
        );
        return;
      }
      const sorted = Arr.sort(
        entriesResult.success,
        Order.mapInput(Order.String, (e: fs.Dirent) => e.name)
      );
      for (const dirent of sorted) {
        const rel = `${relDir}/${dirent.name}`;
        if (dirent.isSymbolicLink()) {
          problems.push(
            `${rel}: symbolic link is not allowed in trust-root directory`
          );
          continue;
        }
        if (excludeDirSet.has(rel)) {
          const statResult = Result.try({
            try: () => fs.lstatSync(path.join(rootReal, rel)),
            catch: (error) =>
              error instanceof Error ? error.message : String(error),
          });
          if (Result.isFailure(statResult)) {
            problems.push(
              `${rel}: unreadable trust-root directory (${statResult.failure})`
            );
            continue;
          }
          if (statResult.success.isSymbolicLink()) {
            problems.push(
              `${rel}: symbolic link is not allowed in trust-root directory`
            );
            continue;
          }
          if (!statResult.success.isDirectory()) {
            problems.push(`${rel}: trust-root path is not a directory`);
            continue;
          }
          continue;
        }
        if (dirent.isDirectory()) {
          walk(rel);
          continue;
        }
        if (!dirent.isFile() || !Str.endsWith(dirent.name, rule.ext)) {
          continue;
        }
        if (
          isExcludedTestFile(rule.ext, dirent.name) ||
          excludeFileSet.has(rel)
        ) {
          continue;
        }
        if (!manifestPaths.has(rel)) {
          problems.push(`${rel}: unpinned trust-root file`);
        }
      }
    };

    walk(rule.dir);
  }

  return Arr.sort(problems, Order.String);
};

export const evaluateTcbEntry = (input: {
  readonly entry: TcbManifestEntry;
  readonly content: string;
}): ReadonlyArray<string> => {
  const { entry, content } = input;
  if (
    content.length > MAX_TCB_FILE_BYTES ||
    Buffer.byteLength(content, "utf8") > MAX_TCB_FILE_BYTES
  ) {
    return [
      `${entry.path}: file exceeds maximum size of ${String(MAX_TCB_FILE_BYTES)} bytes`,
    ];
  }
  const problems: Array<string> = [];
  const actualLines = countLines({ src: content, language: entry.language });
  if (actualLines > entry.maxLines) {
    const delta = actualLines - entry.maxLines;
    problems.push(
      `${entry.path}: line count ${String(actualLines)} exceeds maxLines ${String(entry.maxLines)} (+${String(delta)} lines). To authorize legitimate TCB growth: never raise maxLines silently or increase markers to pass; move new tests into *_test.rs / *.mbt.test.ts first; if genuine production TCB growth remains (with zero marker increases), escalate to the coordinator/owner for explicit approval, justify the +${String(delta)} line delta in the PR body for Tier-1 Astra TCB review, and commit the ${MANIFEST_FILE} maxLines update separately.`
    );
  }
  const scanResult = Result.try({
    try: () =>
      scanMarkers({
        src: content,
        language: entry.language,
        embeddedLanguage: entry.embeddedLanguage,
      }),
    catch: (error) => (error instanceof Error ? error.message : String(error)),
  });
  if (Result.isFailure(scanResult)) {
    problems.push(`${entry.path}: scan failed (${scanResult.failure})`);
    return Arr.sort(problems, Order.String);
  }
  const actualMarkers = scanResult.success;
  for (const marker of MARKERS) {
    const allowed = readMarkerLimit(entry.markers, marker);
    const actual = actualMarkers[marker];
    if (actual > allowed) {
      problems.push(
        `${entry.path}: marker '${marker}' count ${String(actual)} exceeds allowed ${String(allowed)}`
      );
    }
  }
  return Arr.sort(problems, Order.String);
};

const readMarkerLimit = (
  markers: Readonly<Partial<Record<TcbMarker, number>>>,
  marker: TcbMarker
): number => {
  const desc = Object.getOwnPropertyDescriptor(markers, marker);
  return typeof desc?.value === "number" ? desc.value : 0;
};

export const auditTcbManifest = (input: {
  readonly manifestText: string;
  readonly sources: ReadonlyMap<string, string>;
}): Result.Result<TcbManifest, ReadonlyArray<string>> => {
  const parsed = parseTcbManifest(input.manifestText);
  if (Result.isFailure(parsed)) {
    return Result.fail(parsed.failure);
  }
  const manifest = parsed.success;
  const problems: Array<string> = [];
  for (const entry of manifest.files) {
    const content = input.sources.get(entry.path);
    if (content === undefined) {
      problems.push(`${entry.path}: missing source file`);
      continue;
    }
    problems.push(...evaluateTcbEntry({ entry, content }));
  }
  if (problems.length > 0) {
    return Result.fail(Arr.sort(problems, Order.String));
  }
  return Result.succeed(manifest);
};

export const checkTcbManifest = (
  root: string
): { readonly exitCode: 0 | 1; readonly text: string } => {
  const rootCheck = Result.try({
    try: () => {
      const stat = fs.lstatSync(root);
      if (!stat.isDirectory()) {
        return Result.fail([`repository root is not a directory: ${root}`]);
      }
      return Result.succeed(fs.realpathSync.native(root));
    },
    catch: (error) => [
      `cannot inspect repository root: ${error instanceof Error ? error.message : String(error)}`,
    ],
  });
  const rootReal = Result.flatMap(rootCheck, (inner) => inner);
  if (Result.isFailure(rootReal)) {
    return {
      exitCode: 1,
      text: Arr.join(
        Arr.map(rootReal.failure, (line) => `tcb manifest guard: ${line}\n`),
        ""
      ),
    };
  }

  const manifestRead = readConfinedRegularFile(
    rootReal.success,
    MANIFEST_FILE,
    MAX_TCB_MANIFEST_BYTES
  );
  if (Result.isFailure(manifestRead)) {
    return {
      exitCode: 1,
      text: `tcb manifest guard: ${manifestRead.failure}\n`,
    };
  }

  const parsed = parseTcbManifest(manifestRead.success);
  if (Result.isFailure(parsed)) {
    return {
      exitCode: 1,
      text: Arr.join(
        Arr.map(parsed.failure, (line) => `tcb manifest guard: ${line}\n`),
        ""
      ),
    };
  }

  const problems: Array<string> = [
    ...checkTrustRootCoverage({
      rootReal: rootReal.success,
      manifest: parsed.success,
    }),
  ];
  for (const entry of parsed.success.files) {
    const fileRead = readConfinedRegularFile(
      rootReal.success,
      entry.path,
      MAX_TCB_FILE_BYTES
    );
    if (Result.isFailure(fileRead)) {
      problems.push(fileRead.failure);
      continue;
    }
    problems.push(...evaluateTcbEntry({ entry, content: fileRead.success }));
  }

  if (problems.length === 0) {
    return {
      exitCode: 0,
      text: `tcb manifest guard: ok (${String(parsed.success.files.length)} files)\n`,
    };
  }

  return {
    exitCode: 1,
    text: Arr.join(
      Arr.map(
        Arr.sort(problems, Order.String),
        (line) => `tcb manifest guard: ${line}\n`
      ),
      ""
    ),
  };
};
