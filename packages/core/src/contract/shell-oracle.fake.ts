import { spawn, spawnSync } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";

import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

const decoder = new TextDecoder("utf-8", { fatal: true, ignoreBOM: true });
const BASH_WORKERS = 4;
const OUTCOME_CACHE = new Map<
  string,
  { readonly fails: boolean; readonly ran: boolean }
>();
const WORDS_CACHE = new Map<string, ReadonlyArray<string>>();

const PRELUDE = "gate() { echo ran >&3; return 7; }\nON=1\n";
const TOOL = 'tool() { printf \'%s\\n\' "$#" "$@" >&3; return 7; }\nX=x\n';

const OUTCOME_DRIVER = Arr.join(
  [
    "PRELUDE=$1",
    'while IFS= read -r -d "" mode && IFS= read -r -d "" cmd; do',
    '  if [ "$mode" = "bash" ]; then',
    '    out=$(bash --noprofile --norc -eo pipefail -c "$PRELUDE$cmd" 3>&1 >/dev/null 2>/dev/null </dev/null)',
    "  else",
    '    out=$(bash --noprofile --norc -e -c "$PRELUDE$cmd" 3>&1 >/dev/null 2>/dev/null </dev/null)',
    "  fi",
    "  rc=$?",
    '  if [ "$rc" -ne 0 ]; then f=1; else f=0; fi',
    '  if [ -n "$out" ]; then r=1; else r=0; fi',
    '  printf \'%s%s\\n\' "$f" "$r"',
    "done",
  ],
  "\n"
);

const ARGUMENTS_DRIVER = Arr.join(
  [
    "TOOL=$1",
    'while IFS= read -r -d "" cmd; do',
    '  bash --noprofile --norc -e -c "$TOOL$cmd" 3>&1 >/dev/null 2>/dev/null </dev/null || true',
    "  printf '\\0'",
    "done",
  ],
  "\n"
);

type Shell = "bash" | "sh" | undefined;
interface OutcomeRequest {
  readonly run: string;
  readonly shell: Shell;
}

const outcomeKey = ({ run, shell }: OutcomeRequest) => `${shell ?? ""}\0${run}`;

export const hasOutcome = (req: OutcomeRequest): boolean =>
  OUTCOME_CACHE.has(outcomeKey(req));

export const outcomeUnder = ({ run, shell }: OutcomeRequest) => {
  const key = outcomeKey({ run, shell });
  const hit = OUTCOME_CACHE.get(key);
  if (hit !== undefined) return hit;
  const args = shell === "bash" ? ["-eo", "pipefail"] : ["-e"];
  const { status, output } = spawnSync(
    "bash",
    ["--noprofile", "--norc", ...args, "-c", `${PRELUDE}${run}`],
    { stdio: ["ignore", "ignore", "ignore", "pipe"], timeout: 5000 }
  );
  const res = { fails: status !== 0, ran: String(output[3] ?? "") !== "" };
  OUTCOME_CACHE.set(key, res);
  return res;
};

const shardItems = <T>(
  items: ReadonlyArray<T>,
  workers: number
): ReadonlyArray<ReadonlyArray<T>> => {
  const count = Math.min(workers, items.length);
  const buckets: Array<Array<T>> = Arr.makeBy(count, () => []);
  for (let i = 0; i < items.length; i += 1) {
    const item = items[i];
    const bucket = buckets[i % count];
    if (item !== undefined && bucket !== undefined) bucket.push(item);
  }
  return buckets;
};

export const outcomeUnderBatch = (
  items: ReadonlyArray<OutcomeRequest>
): Effect.Effect<void> =>
  Effect.suspend(() => {
    const seen = new Set<string>();
    const pending: Array<OutcomeRequest> = [];
    for (const item of items) {
      const key = outcomeKey(item);
      if (OUTCOME_CACHE.has(key) || seen.has(key)) continue;
      seen.add(key);
      pending.push(item);
    }
    if (pending.length === 0) return Effect.void;
    const chunks = shardItems(pending, BASH_WORKERS);
    return Effect.forEach(
      chunks,
      (chunk) =>
        Effect.promise(
          () =>
            new Promise<void>((resolve) => {
              const child = spawn(
                "bash",
                ["--noprofile", "--norc", "-c", OUTCOME_DRIVER, "_", PRELUDE],
                { stdio: ["pipe", "pipe", "ignore"] }
              );
              const chunksOut: Array<Buffer> = [];
              const timer = setTimeout(() => {
                child.kill("SIGKILL");
              }, 30_000);
              child.stdout.on("data", (buf: Buffer) => {
                chunksOut.push(buf);
              });
              child.on("close", () => {
                clearTimeout(timer);
                const text = decoder.decode(Buffer.concat(chunksOut));
                const lines = Str.split("\n")(text);
                for (let i = 0; i < chunk.length; i += 1) {
                  const item = chunk[i];
                  const line = lines[i];
                  if (item === undefined) continue;
                  if (line !== undefined && line.length === 2) {
                    OUTCOME_CACHE.set(outcomeKey(item), {
                      fails: line[0] === "1",
                      ran: line[1] === "1",
                    });
                  } else {
                    outcomeUnder(item);
                  }
                }
                resolve();
              });
              child.on("error", () => {
                clearTimeout(timer);
                for (const item of chunk) outcomeUnder(item);
                resolve();
              });
              const payload = Arr.join(
                Arr.map(chunk, (item) => `${item.shell ?? ""}\0${item.run}\0`),
                ""
              );
              child.stdin.end(Buffer.from(payload));
            })
        ),
      { concurrency: BASH_WORKERS, discard: true }
    );
  });

export const argumentsUnder = ({
  cwd,
  run,
}: {
  readonly cwd: string;
  readonly run: string;
}): ReadonlyArray<string> => {
  const hit = WORDS_CACHE.get(run);
  if (hit !== undefined) return hit;
  const { output } = spawnSync(
    "bash",
    ["--noprofile", "--norc", "-e", "-c", `${TOOL}${run}`],
    { stdio: ["ignore", "ignore", "ignore", "pipe"], timeout: 5000, cwd }
  );
  const words = Arr.drop(Str.split("\n")(String(output[3] ?? "")), 1);
  WORDS_CACHE.set(run, words);
  return words;
};

export const argumentsUnderBatch = ({
  cwd,
  runs,
}: {
  readonly cwd: string;
  readonly runs: ReadonlyArray<string>;
}): Effect.Effect<void> =>
  Effect.suspend(() => {
    const pending = Arr.filter(runs, (run) => !WORDS_CACHE.has(run));
    if (pending.length === 0) return Effect.void;
    const chunks = shardItems(pending, BASH_WORKERS);
    return Effect.forEach(
      chunks,
      (chunk, idx) =>
        Effect.promise(
          () =>
            new Promise<void>((resolve) => {
              const workerDir = path.join(cwd, String(idx));
              fs.mkdirSync(workerDir, { recursive: true });
              const child = spawn(
                "bash",
                ["--noprofile", "--norc", "-c", ARGUMENTS_DRIVER, "_", TOOL],
                { stdio: ["pipe", "pipe", "ignore"], cwd: workerDir }
              );
              const chunksOut: Array<Buffer> = [];
              const timer = setTimeout(() => {
                child.kill("SIGKILL");
              }, 30_000);
              child.stdout.on("data", (buf: Buffer) => {
                chunksOut.push(buf);
              });
              child.on("close", () => {
                clearTimeout(timer);
                const text = decoder.decode(Buffer.concat(chunksOut));
                const parts = Str.split("\0")(text);
                for (let i = 0; i < chunk.length; i += 1) {
                  const run = chunk[i];
                  const part = parts[i];
                  if (run === undefined) continue;
                  if (part !== undefined && i < parts.length - 1) {
                    WORDS_CACHE.set(run, Arr.drop(Str.split("\n")(part), 1));
                  } else {
                    argumentsUnder({ cwd: workerDir, run });
                  }
                }
                resolve();
              });
              child.on("error", () => {
                clearTimeout(timer);
                for (const run of chunk)
                  argumentsUnder({ cwd: workerDir, run });
                resolve();
              });
              child.stdin.end(Buffer.from(`${Arr.join(chunk, "\0")}\0`));
            })
        ),
      { concurrency: BASH_WORKERS, discard: true }
    );
  });
