import * as R from "effect/Record";

import type { FormalSuite, SourceTree } from "../select-shards.ts";

export const makeTree = (
  files: Readonly<Record<string, string>>
): SourceTree => {
  const keys = new Set(R.keys(files));
  return {
    files: keys,
    symlinks: new Set(),
    read: (file) => {
      const content = files[file];
      if (content === undefined)
        throw new Error(`missing fixture file: ${file}`);
      return content;
    },
  };
};

export const BASE_FILES = {
  "tsconfig.json": JSON.stringify({ compilerOptions: { paths: {} } }),
  "specs.json": JSON.stringify({ mbt: {} }),
  "docs/note.md": "hello\n",
} satisfies Readonly<Record<string, string>>;

const makeSuite = (
  path: string,
  inputs: ReadonlyArray<string> = [],
  breaks = 2
): FormalSuite => ({
  path,
  breaks,
  inputs: new Set([path, ...inputs]),
});

export const selectShardsRuntimeOps = { makeSuite };
