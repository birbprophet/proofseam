import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as Effect from "effect/Effect";
import * as Exit from "effect/Exit";

import { exhaustive } from "../exhaustive.fake.ts";
import { lakeMeta } from "./runtime.ts";

const withTemp = <A, E, R>(use: (dir: string) => Effect.Effect<A, E, R>) =>
  Effect.acquireUseRelease(
    Effect.sync(() =>
      fs.realpathSync.native(
        fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-lp-"))
      )
    ),
    use,
    (dir) => Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
  );

it.live(
  "refuses missing, non-directory, or inaccessible explicit --lean-path entries while preserving default paths",
  () =>
    withTemp((dir) =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            entryKind: [
              "valid",
              "missing",
              "file",
              "unsearchable-parent",
              "unreadable-dir",
            ] as const,
            hasFallback: [false, true] as const,
            withProject: [false, true] as const,
          },
          prop: ({ entryKind, hasFallback, withProject }) =>
            Effect.gen(function* () {
              const box = fs.mkdtempSync(path.join(dir, "case-"));
              const project = path.join(box, "proj");
              if (withProject) {
                fs.mkdirSync(project, { recursive: true });
                fs.writeFileSync(
                  path.join(project, "lakefile.toml"),
                  'name = "demo"\n',
                  "utf8"
                );
              }
              const lr = withProject ? project : undefined;
              const defaultMeta = lakeMeta({ lr });
              assert.deepStrictEqual(defaultMeta.extra, []);

              const fallback = path.join(box, "fallback-lib");
              fs.mkdirSync(fallback, { recursive: true });
              let entry = path.join(box, "valid-lib");
              let locked: string | undefined;

              if (entryKind === "valid") {
                fs.mkdirSync(entry, { recursive: true });
              } else if (entryKind === "missing") {
                entry = path.join(box, "does-not-exist");
              } else if (entryKind === "file") {
                entry = path.join(box, "not-a-dir.olean");
                fs.writeFileSync(entry, "x", "utf8");
                fs.chmodSync(entry, 0o755);
              } else if (entryKind === "unsearchable-parent") {
                const parent = path.join(box, "sealed-parent");
                entry = path.join(parent, "child-lib");
                fs.mkdirSync(entry, { recursive: true });
                fs.chmodSync(parent, 0o000);
                locked = parent;
              } else {
                entry = path.join(box, "sealed-lib");
                fs.mkdirSync(entry, { recursive: true });
                fs.chmodSync(entry, 0o000);
                locked = entry;
              }

              const extra = hasFallback ? [entry, fallback] : [entry];
              try {
                const outcome = yield* Effect.exit(
                  Effect.try(() => lakeMeta({ lr, extra }))
                );
                if (entryKind === "valid") {
                  assert.isTrue(Exit.isSuccess(outcome));
                  if (Exit.isSuccess(outcome)) {
                    assert.deepStrictEqual(
                      outcome.value.extra,
                      hasFallback ? [entry, fallback] : [entry]
                    );
                  }
                  return;
                }
                assert.isTrue(Exit.isFailure(outcome));
                if (Exit.isFailure(outcome)) {
                  const text = String(outcome.cause);
                  if (
                    entryKind === "missing" ||
                    entryKind === "unsearchable-parent"
                  )
                    assert.include(
                      text,
                      "--lean-path entry is missing or inaccessible:"
                    );
                  else if (entryKind === "file")
                    assert.include(
                      text,
                      "--lean-path entry is not a directory:"
                    );
                  else
                    assert.include(
                      text,
                      "--lean-path entry is not an accessible directory:"
                    );
                }
              } finally {
                if (locked !== undefined) fs.chmodSync(locked, 0o755);
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      })
    ),
  60_000
);
