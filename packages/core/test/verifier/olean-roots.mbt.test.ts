import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Effect from "effect/Effect";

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
            prop: ({ name, declared, place, sandbox }) =>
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
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        }),
    }),
  TIMEOUT
);

it.live(
  "requires a pin for every transitive root and refuses one that project source also defines",
  () =>
    withFixture({
      deps: ["stowaway"],
      run: (root, cache) =>
        Effect.gen(function* () {
          const verdict = yield* exhaustive({
            axes: {
              pins: ["none", "first", "all"] as const,
              source: ["absent", "file", "dir"] as const,
            },
            prop: ({ pins, source }) =>
              Effect.gen(function* () {
                const label = `${pins} ${source}`;
                const own = "theorem Other.fine : 1 = 1 := rfl\n";
                const dir = project({
                  root,
                  name: `${pins}-${source}`,
                  files: {
                    Main: "import Dep\ntheorem Main.ok : 1 = 1 := rfl\n",
                    ...(source === "file" ? { Other: own } : {}),
                    ...(source === "dir" ? { "Other.Own": own } : {}),
                  },
                });
                const run = (dep?: C.Sha256Digest, other?: C.Sha256Digest) =>
                  audit({
                    dir,
                    cache,
                    config: {
                      leanPaths: [path.join(root, "deps", "stowaway")],
                      leanDeps: [
                        { root: "Dep", sha256: dep },
                        { root: "Other", sha256: other },
                      ],
                    },
                  });
                const unpinned = (
                  result: Effect.Success<ReturnType<typeof run>>,
                  name: string
                ) =>
                  refused({
                    result,
                    code: "unaudited-import",
                    message: new RegExp(
                      source === "absent"
                        ? `Unpinned external root ${name}:`
                        : "Project source shadows external root: Other",
                      "u"
                    ),
                    label,
                  });
                const first = unpinned(yield* run(), "Dep");
                if (pins === "none" || source !== "absent") return;
                const dep = digestIn(first);
                const second = unpinned(yield* run(dep), "Other");
                if (pins === "first") return;
                const receipt = yield* accepted({
                  result: yield* run(dep, digestIn(second)),
                  label,
                });
                assert.strictEqual(receipt.theoremCount, 3, label);
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        }),
    }),
  TIMEOUT
);
