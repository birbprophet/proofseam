import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";

import { failFast } from "../fail-fast.ts";
import {
  accepted,
  audit,
  project,
  refused,
  TIMEOUT,
  withFixture,
} from "./olean-harness.ts";

const digestIn = (message: string) =>
  C.Sha256Digest.make(/sha256:[0-9a-f]{64}/u.exec(message)?.[0] ?? "");

const ROOTS = ["Dep", "Aeneas"] as const;
const PLACES = ["one", "two", "gone"] as const;
const SANDBOXES = ["strict", "off"] as const;

it.live(
  "loads an external root only when it is allowed, unambiguous, present, and sandboxed",
  () =>
    withFixture({
      deps: ["honest", "aeneas"],
      run: (root, cache) =>
        Effect.gen(function* () {
          const verdict = yield* exhaustive({
            axes: {
              name: ROOTS,
              declared: [true, false] as const,
              place: PLACES,
              sandbox: SANDBOXES,
            },
            prop: failFast(({ name, declared, place, sandbox }) =>
              Effect.gen(function* () {
                const label = `${name} ${String(declared)} ${place} ${sandbox}`;
                const dir = project({
                  root,
                  name,
                  files: {
                    Main: `import ${name}\ntheorem Main.ok : 1 = 1 := rfl\n`,
                  },
                });
                const first = path.join(
                  root,
                  "deps",
                  name === "Aeneas" ? "aeneas" : "honest"
                );
                const copy = `${first}-copy`;
                fs.cpSync(first, copy, { recursive: true });
                const leanPaths = {
                  one: [first],
                  two: [first, copy],
                  gone: [`${first}-gone`],
                }[place];
                const run = (sha256?: C.Sha256Digest) =>
                  audit({
                    dir,
                    cache,
                    sandboxMode: sandbox,
                    config: {
                      leanPaths,
                      ...(declared
                        ? { leanDeps: [{ root: name, sha256 }] }
                        : {}),
                    },
                  });
                const expected = () => {
                  if (place === "gone") return /does not exist/;
                  if (!declared)
                    return new RegExp(`Unaudited import: ${name}`, "u");
                  if (sandbox === "off") return /external olean reuse/;
                  return place === "two" ? /Ambiguous/ : /Unpinned/;
                };
                const message = refused({
                  result: yield* run(),
                  code:
                    sandbox === "off" && place !== "gone" && declared
                      ? "sandbox-unavailable"
                      : "unaudited-import",
                  message: expected(),
                  label,
                });
                if (!/Unpinned/u.test(message)) return;
                const receipt = yield* accepted({
                  result: yield* run(digestIn(message)),
                  label,
                });
                assert.strictEqual(
                  receipt.theoremCount,
                  name === "Aeneas" ? 2 : 3,
                  label
                );
              })
            ),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        }),
    }),
  TIMEOUT
);
