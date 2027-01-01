import { readdirSync, readFileSync } from "node:fs";
import * as path from "node:path";

import * as Arr from "effect/Array";
import * as Result from "effect/Result";

import { auditImports, type Finding } from "./analyze.ts";

const SOURCE_DIR = "packages/core/src";
const PROOF_FILE = /\.(?:test|fake)\.ts$/u;

const describe = ({ file, line, reason, via }: Finding): string =>
  `${file}:${String(line)}: ${reason}${via.length === 0 ? "" : ` (reached from ${Arr.join(via, " -> ")})`}`;

const readSources = (root: string): ReadonlyMap<string, string> => {
  const decoder = new TextDecoder("utf-8", { fatal: true });
  const sources = new Map<string, string>();
  const walk = (dir: string): void => {
    for (const entry of readdirSync(path.join(root, dir), {
      withFileTypes: true,
    })) {
      const file = `${dir}/${entry.name}`;
      if (entry.isDirectory()) walk(file);
      else if (!entry.isFile())
        throw new Error(`${file} is not a regular file or directory`);
      else if (
        /\.[cm]?[jt]sx?$/iu.test(entry.name) &&
        !PROOF_FILE.test(entry.name)
      )
        sources.set(file, decoder.decode(readFileSync(path.join(root, file))));
    }
  };
  walk(SOURCE_DIR);
  return sources;
};

export const checkEagerImports = (
  root: string
): { readonly exitCode: 0 | 1; readonly text: string } => {
  const problems = Result.match(
    Result.try(() =>
      Arr.map(auditImports({ sources: readSources(root) }), describe)
    ),
    {
      onFailure: (error) => [`cannot check ${SOURCE_DIR}: ${String(error)}`],
      onSuccess: (found) => found,
    }
  );
  const lines =
    problems.length === 0
      ? [`importing ${SOURCE_DIR} runs no I/O, WASM, or process side effect`]
      : problems;
  return {
    exitCode: problems.length === 0 ? 0 : 1,
    text: Arr.join(
      Arr.map(lines, (line) => `eager import guard: ${line}\n`),
      ""
    ),
  };
};
