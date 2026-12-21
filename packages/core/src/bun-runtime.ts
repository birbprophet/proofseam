interface BunGlobOptions {
  readonly cwd?: string;
  readonly dot?: boolean;
  readonly followSymlinks?: boolean;
  readonly onlyFiles?: boolean;
}

interface BunGlobInstance {
  scanSync(options?: string | BunGlobOptions): Iterable<string>;
}

interface BunJsonlChunkResult {
  readonly values: ReadonlyArray<unknown>;
  readonly read: number;
  readonly done: boolean;
  readonly error: Error | null;
}

declare const Bun:
  | {
      readonly JSONL?: {
        readonly parseChunk?: (input: string) => BunJsonlChunkResult;
      };
      readonly Glob?: new (pattern: string) => BunGlobInstance;
    }
  | undefined;

export const bunParseJsonlExact = (input: {
  readonly text: string;
  readonly expectedCount: number;
}): ReadonlyArray<unknown> | undefined => {
  if (typeof Bun === "undefined" || typeof Bun.JSONL?.parseChunk !== "function")
    return undefined;
  const parsed = Bun.JSONL.parseChunk(input.text);
  return parsed.done &&
    parsed.error === null &&
    parsed.values.length === input.expectedCount
    ? parsed.values
    : undefined;
};

export const bunGlobFiles = (input: {
  readonly pattern: string;
  readonly cwd: string;
}): ReadonlyArray<string> | undefined => {
  if (typeof Bun === "undefined" || typeof Bun.Glob !== "function")
    return undefined;
  return [
    ...new Bun.Glob(input.pattern).scanSync({
      cwd: input.cwd,
      dot: true,
      followSymlinks: true,
      onlyFiles: true,
    }),
  ];
};
