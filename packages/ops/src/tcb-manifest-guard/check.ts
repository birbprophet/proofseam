import { lstatSync, readFileSync, realpathSync } from "node:fs";
import * as path from "node:path";

import * as Arr from "effect/Array";
import * as Order from "effect/Order";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { countLines, scanMarkers } from "./scan.ts";
import {
  MARKERS,
  parseTcbManifest,
  type TcbManifest,
  type TcbManifestEntry,
  type TcbMarker,
} from "./schema.ts";

export const MANIFEST_FILE =
  "packages/ops/src/tcb-manifest-guard/tcb.manifest.json";

const decodeUtf8Fatal = (
  bytes: Buffer,
  label: string
): Result.Result<string, string> =>
  Result.try({
    try: () =>
      new TextDecoder("utf-8", { fatal: true, ignoreBOM: true }).decode(bytes),
    catch: () => `${label}: invalid UTF-8 bytes`,
  });

const readConfinedRegularFile = (
  rootReal: string,
  relPath: string
): Result.Result<string, string> =>
  Result.flatMap(
    Result.try({
      try: () => {
        const segments = Str.split("/")(relPath);
        let current = rootReal;
        for (let i = 0; i < segments.length; i += 1) {
          const segment = segments[i] ?? "";
          current = path.join(current, segment);
          const stat = lstatSync(current);
          if (stat.isSymbolicLink()) {
            return Result.fail(`${relPath}: symbolic link is not allowed`);
          }
          const isLast = i === segments.length - 1;
          if (isLast && !stat.isFile()) {
            return Result.fail(`${relPath}: not a regular file`);
          }
          if (!isLast && !stat.isDirectory()) {
            return Result.fail(`${relPath}: parent path is not a directory`);
          }
        }
        const resolved = realpathSync(current);
        const prefix = Str.endsWith(rootReal, path.sep)
          ? rootReal
          : `${rootReal}${path.sep}`;
        if (!Str.startsWith(resolved, prefix)) {
          return Result.fail(`${relPath}: path escapes repository root`);
        }
        return Result.succeed(readFileSync(current));
      },
      catch: (error) => {
        const detail = error instanceof Error ? error.message : String(error);
        return `${relPath}: unreadable file (${detail})`;
      },
    }),
    (inner) => Result.flatMap(inner, (bytes) => decodeUtf8Fatal(bytes, relPath))
  );

export const evaluateTcbEntry = (input: {
  readonly entry: TcbManifestEntry;
  readonly content: string;
}): ReadonlyArray<string> => {
  const { entry, content } = input;
  const problems: Array<string> = [];
  const actualLines = countLines(content);
  if (actualLines > entry.maxLines) {
    problems.push(
      `${entry.path}: line count ${String(actualLines)} exceeds maxLines ${String(entry.maxLines)}`
    );
  }
  const actualMarkers = scanMarkers({
    src: content,
    language: entry.language,
    embeddedLanguage: entry.embeddedLanguage,
  });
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
      const stat = lstatSync(root);
      if (!stat.isDirectory()) {
        return Result.fail([`repository root is not a directory: ${root}`]);
      }
      return Result.succeed(realpathSync(root));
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

  const manifestRead = readConfinedRegularFile(rootReal.success, MANIFEST_FILE);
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

  const problems: Array<string> = [];
  for (const entry of parsed.success.files) {
    const fileRead = readConfinedRegularFile(rootReal.success, entry.path);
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
