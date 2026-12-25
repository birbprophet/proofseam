import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import * as Effect from "effect/Effect";

export const withTempProject =
  (prefix: string) =>
  <A, E, R>(use: (dir: string) => Effect.Effect<A, E, R>) =>
    Effect.scoped(
      Effect.gen(function* () {
        const dir = yield* Effect.acquireRelease(
          Effect.sync(() =>
            fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), prefix)))
          ),
          (d) =>
            Effect.sync(() => fs.rmSync(d, { recursive: true, force: true }))
        );
        return yield* use(dir);
      })
    );

export const writeLeanFile =
  (dir: string) => (rel: string, content: string) => {
    const full = path.join(dir, rel);
    fs.mkdirSync(path.dirname(full), { recursive: true });
    fs.writeFileSync(full, content);
  };
