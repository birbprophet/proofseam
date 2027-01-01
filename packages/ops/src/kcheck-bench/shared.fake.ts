import { createHash } from "node:crypto";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as Effect from "effect/Effect";

export const TIMEOUT = 60_000;

export const sha256Text = (text: string): string =>
  createHash("sha256").update(text, "utf8").digest("hex");

export const readUtf8 = (filePath: string): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(fs.readFileSync(filePath));

const withTempDir = <A, E>(
  prefix: string,
  use: (dir: string) => Effect.Effect<A, E>
): Effect.Effect<A, E> =>
  Effect.acquireUseRelease(
    Effect.sync(() =>
      fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), prefix)))
    ),
    use,
    (dir) => Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
  );

const makeExecutable = (filePath: string, content: string): void => {
  fs.writeFileSync(filePath, content, { mode: 0o755 });
  fs.chmodSync(filePath, 0o755);
};

export const kcheckBenchTestOps = {
  makeExecutable,
  withTempDir,
};
