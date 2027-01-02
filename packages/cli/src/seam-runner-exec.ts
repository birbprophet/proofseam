import { spawn } from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";

import * as C from "@proofseam/core/contract";
import * as A from "effect/Array";
import * as Clock from "effect/Clock";
import * as Duration from "effect/Duration";
import * as E from "effect/Effect";
import * as O from "effect/Option";
import * as R from "effect/Result";
import * as T from "effect/String";

import * as Sh from "./cli-shared.ts";

const IGNORED_DIRS = new Set([
  ".git",
  "node_modules",
  "dist",
  ".proofseam-cache",
  ".lake",
  "target",
  ".venv",
  ".alchemy",
]);

const SOURCE_FILE_RE = /\.(?:[cm]?[jt]sx?|lean|rs)$/u;
const MAX_DIAG_BYTES = 16_384;

export interface SeamCommandExecution {
  readonly exitCode: number | null;
  readonly timedOut: boolean;
  readonly elapsedMs: number;
  readonly output: string;
}

export type SeamCommandExecutor = (input: {
  readonly seam: C.SeamDefinition;
  readonly argv: ReadonlyArray<string>;
  readonly cwd: string;
  readonly timeoutMs: number;
}) => E.Effect<SeamCommandExecution>;

const toPosixRel = (rel: string): string =>
  path.sep === "/" ? rel : T.replaceAll(path.sep, "/")(rel);

export const readConfinedRawBytes = (input: {
  readonly cwd: string;
  readonly relPath: string;
  readonly maxBytes?: number | undefined;
}): R.Result<Uint8Array, string> => {
  const { cwd, maxBytes, relPath } = input;
  if (!C.isSeamRepoPath(relPath))
    return R.fail(`Path escapes repo root: ${relPath}`);
  const abs = path.resolve(cwd, relPath);
  if (Sh.insideCwd({ cwd, file: abs }) === undefined)
    return R.fail(`Path escapes cwd: ${relPath}`);
  const inspected = Sh.inspectUnlinkedPath({
    targetPath: abs,
    kind: "file",
    label: relPath,
  });
  if (R.isFailure(inspected)) return R.fail(inspected.failure);
  if (inspected.success === undefined)
    return R.fail(`File not found: ${relPath}`);
  let fd: number | undefined;
  const res = R.try({
    try: () => {
      fd = fs.openSync(abs, fs.constants.O_RDONLY | fs.constants.O_NOFOLLOW);
      const st = fs.fstatSync(fd);
      if (!st.isFile()) throw new Error(`Not a regular file: ${relPath}`);
      if (maxBytes !== undefined && st.size > maxBytes)
        throw new Error(
          `File ${relPath} exceeds max size ${String(maxBytes)} bytes`
        );
      return new Uint8Array(fs.readFileSync(fd));
    },
    catch: (e) => Sh.causeMsg(e),
  });
  if (fd !== undefined) {
    const openFd = fd;
    R.try(() => fs.closeSync(openFd));
  }
  return res;
};

export const collectWorkspaceSourceMap = (
  rootDir: string
): R.Result<ReadonlyMap<string, string>, string> => {
  const verified = Sh.verifyUnlinkedPath({
    targetPath: rootDir,
    kind: "directory",
    label: "Workspace root",
  });
  if (R.isFailure(verified)) return R.fail(verified.failure);
  const realRoot = verified.success;
  const out = new Map<string, string>();
  const queue: Array<string> = [realRoot];
  while (queue.length > 0) {
    const dir = queue.pop();
    if (dir === undefined) break;
    const entries = R.try({
      try: () => fs.readdirSync(dir, { withFileTypes: true }),
      catch: (e) => `Failed to read ${dir}: ${Sh.causeMsg(e)}`,
    });
    if (R.isFailure(entries)) return R.fail(entries.failure);
    for (const ent of entries.success) {
      if (IGNORED_DIRS.has(ent.name)) continue;
      const full = path.join(dir, ent.name);
      const rel = toPosixRel(path.relative(realRoot, full));
      if (ent.isSymbolicLink()) {
        if (SOURCE_FILE_RE.test(ent.name))
          return R.fail(`Source file must not be a symlink: ${rel}`);
        continue;
      }
      if (ent.isDirectory()) {
        queue.push(full);
        continue;
      }
      if (!ent.isFile() || !SOURCE_FILE_RE.test(ent.name)) continue;
      const bytesRes = readConfinedRawBytes({
        cwd: realRoot,
        relPath: rel,
        maxBytes: C.MAX_SEAM_SOURCE_BYTES,
      });
      if (R.isFailure(bytesRes)) return R.fail(bytesRes.failure);
      const textRes = Sh.decodeStrictUtf8({
        bytes: bytesRes.success,
        label: rel,
      });
      if (R.isFailure(textRes)) return R.fail(textRes.failure);
      out.set(rel, textRes.success);
    }
  }
  return R.succeed(out);
};

const killGroup = (pid: number | undefined): void => {
  if (pid === undefined || pid <= 0) return;
  try {
    process.kill(-pid, "SIGKILL");
  } catch {
    try {
      process.kill(pid, "SIGKILL");
    } catch {
      return;
    }
  }
};

const elapsedSince = (startNs: bigint, endNs: bigint): number => {
  const delta = endNs - startNs;
  if (delta <= 0n) return 0;
  return Number((delta + 999_999n) / 1_000_000n);
};

const appendBounded = (
  chunks: Array<Buffer>,
  state: { bytes: number },
  chunk: Buffer
): void => {
  if (state.bytes >= MAX_DIAG_BYTES) return;
  const remaining = MAX_DIAG_BYTES - state.bytes;
  const slice =
    chunk.byteLength <= remaining ? chunk : chunk.subarray(0, remaining);
  chunks.push(slice);
  state.bytes += slice.byteLength;
};

export const runSeamCommandWithCap: SeamCommandExecutor = ({
  argv,
  cwd,
  seam,
  timeoutMs,
}) =>
  E.gen(function* () {
    const startNs = yield* Clock.monotonicTimeNanos;
    const runChild = E.callback<Omit<SeamCommandExecution, "elapsedMs">>(
      (resume) => {
        const cmd = argv[0] ?? "";
        const args = A.drop(argv, 1);
        const chunks: Array<Buffer> = [];
        const capState = { bytes: 0 };
        let settled = false;
        const child = spawn(cmd, [...args], {
          cwd,
          detached: true,
          stdio: ["ignore", "pipe", "pipe"],
          env: {
            ...process.env,
            PROOFSEAM_SEAM_ID: seam.id,
            PROOFSEAM_SEAM_WALL_CLOCK_CAP_MS: String(timeoutMs),
          },
        });
        const finish = (exitCode: number | null, extra?: string) => {
          if (settled) return;
          settled = true;
          const raw = Buffer.concat(chunks);
          const decoded = new TextDecoder("utf-8", { fatal: false }).decode(
            raw
          );
          const output =
            extra === undefined
              ? T.trim(decoded)
              : T.trim(decoded === "" ? extra : `${decoded}\n${extra}`);
          resume(
            E.succeed({
              exitCode,
              timedOut: false,
              output,
            })
          );
        };
        child.stdout.on("data", (d: Buffer) =>
          appendBounded(chunks, capState, d)
        );
        child.stderr.on("data", (d: Buffer) =>
          appendBounded(chunks, capState, d)
        );
        child.on("error", (err) => {
          killGroup(child.pid);
          finish(null, `spawn failed: ${err.message}`);
        });
        child.on("close", (code, signal) => {
          if (signal !== null) {
            finish(null, `terminated by signal ${signal}`);
            return;
          }
          finish(code);
        });
        return E.sync(() => {
          if (!settled) {
            settled = true;
            killGroup(child.pid);
          }
        });
      }
    );
    const outcome = yield* E.timeoutOption(
      runChild,
      Duration.millis(timeoutMs)
    );
    const endNs = yield* Clock.monotonicTimeNanos;
    const elapsedMs = elapsedSince(startNs, endNs);
    if (O.isSome(outcome)) {
      return {
        ...outcome.value,
        elapsedMs,
      };
    }
    return {
      exitCode: null,
      timedOut: true,
      elapsedMs,
      output: `seam ${seam.id} exceeded wall-clock cap (${String(timeoutMs)}ms)`,
    };
  });
