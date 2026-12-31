import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";

import { readAnalyzeSourceNoFollow } from "./analyze.ts";

const withTemp = <A, E, R>(use: (dir: string) => Effect.Effect<A, E, R>) =>
  Effect.acquireUseRelease(
    Effect.sync(() =>
      fs.realpathSync.native(
        fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-cli-nf-"))
      )
    ),
    use,
    (dir) => Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
  );

it.live(
  "refuses symlinked and non-regular source files in CLI analyze source reads",
  () =>
    withTemp((dir) =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            kind: ["regular", "symlink", "symlinkParent", "directory"] as const,
            ext: ["ts", "rs"] as const,
          },
          prop: ({ kind, ext }) =>
            Effect.gen(function* () {
              const box = fs.mkdtempSync(path.join(dir, "case-"));
              const content =
                ext === "ts"
                  ? "export const ok = 1;\n"
                  : "pub fn ok() -> u32 { 1 }\n";
              const regular = path.join(box, `ok.${ext}`);
              fs.writeFileSync(regular, content, "utf8");
              let target = regular;
              if (kind === "symlink") {
                target = path.join(box, `link.${ext}`);
                fs.symlinkSync(regular, target);
              } else if (kind === "symlinkParent") {
                const realParent = path.join(box, "real-dir");
                const linkedParent = path.join(box, "link-dir");
                fs.mkdirSync(realParent, { recursive: true });
                fs.writeFileSync(
                  path.join(realParent, `ok.${ext}`),
                  content,
                  "utf8"
                );
                fs.symlinkSync(realParent, linkedParent);
                target = path.join(linkedParent, `ok.${ext}`);
              } else if (kind === "directory") {
                target = path.join(box, `sub.${ext}`);
                fs.mkdirSync(target, { recursive: true });
              }
              const outcome = yield* Effect.exit(
                Effect.try(() => readAnalyzeSourceNoFollow(target))
              );
              if (kind === "regular") {
                assert.isTrue(Exit.isSuccess(outcome));
                if (Exit.isSuccess(outcome))
                  assert.strictEqual(outcome.value, content);
                return;
              }
              assert.isTrue(Exit.isFailure(outcome));
              if (kind === "directory" && Exit.isFailure(outcome))
                assert.include(String(outcome.cause), "Not a regular file:");
              if (kind === "symlinkParent" && Exit.isFailure(outcome))
                assert.include(String(outcome.cause), "traverses a symlink");
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ),
  60_000
);
