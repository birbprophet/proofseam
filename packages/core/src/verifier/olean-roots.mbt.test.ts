import * as fs from "node:fs";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { exhaustive } from "../exhaustive.fake.ts";
import {
  accepted,
  audit,
  project,
  refused,
  withFixture,
} from "./olean-harness.fake.ts";

const TIMEOUT = 120_000;
const digestIn = (message: string) =>
  C.Sha256Digest.make(/sha256:[0-9a-f]{64}/u.exec(message)?.[0] ?? "");
const ROOTS = ["Dep", "Aeneas"] as const;
const PLACES = ["one", "two", "gone"] as const;
const SANDBOXES = ["strict", "off"] as const;
const DECLARED = [true, false] as const;

it.live(
  "loads an external root only when it is allowed, unambiguous, present, and sandboxed",
  () =>
    withFixture({
      deps: ["honest", "aeneas"],
      run: (root, cache) =>
        Effect.gen(function* () {
          const setup = new Map(
            Arr.map(ROOTS, (name) => {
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
              return [name, { dir, first, copy }] as const;
            })
          );
          const cases = Arr.flatMap(ROOTS, (name) =>
            Arr.flatMap(DECLARED, (declared) =>
              Arr.flatMap(PLACES, (place) =>
                Arr.map(SANDBOXES, (sandbox) => ({
                  name,
                  declared,
                  place,
                  sandbox,
                }))
              )
            )
          );
          const expected = (
            name: (typeof ROOTS)[number],
            declared: boolean,
            place: (typeof PLACES)[number],
            sandbox: (typeof SANDBOXES)[number]
          ) => {
            if (place === "gone") return /does not exist/;
            if (!declared) return new RegExp(`Unaudited import: ${name}`, "u");
            if (sandbox === "off") return /external olean reuse/;
            return place === "two" ? /Ambiguous/ : /Unpinned/;
          };
          const runs = new Map(
            yield* Effect.forEach(
              cases,
              ({ name, declared, place, sandbox }) =>
                Effect.gen(function* () {
                  const label = `${name} ${String(declared)} ${place} ${sandbox}`;
                  const entry = setup.get(name);
                  if (entry === undefined) return yield* Effect.die(label);
                  const { dir, first, copy } = entry;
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
                  const firstResult = yield* run();
                  const message = refused({
                    result: firstResult,
                    code:
                      sandbox === "off" && place !== "gone" && declared
                        ? "sandbox-unavailable"
                        : "unaudited-import",
                    message: expected(name, declared, place, sandbox),
                    label,
                  });
                  const secondResult = /Unpinned/u.test(message)
                    ? yield* run(digestIn(message))
                    : undefined;
                  return [label, { message, secondResult }] as const;
                }),
              {
                concurrency:
                  process.env["FORMAL_MUTANT_PLAN"] !== undefined ? 3 : 4,
              }
            )
          );
          const completed = new Set<string>();
          const completedUnpinned = new Set<string>();
          const verdict = yield* exhaustive({
            axes: {
              name: ROOTS,
              declared: DECLARED,
              place: PLACES,
              sandbox: SANDBOXES,
            },
            prop: ({ name, declared, place, sandbox }) =>
              Effect.gen(function* () {
                const label = `${name} ${String(declared)} ${place} ${sandbox}`;
                const entry = runs.get(label);
                assert.isDefined(entry, label);
                const expectUnpinned =
                  place === "one" && declared && sandbox === "strict";
                if (expectUnpinned) {
                  assert.match(entry.message, /Unpinned/u, label);
                  assert.isDefined(entry.secondResult, label);
                  const receipt = yield* accepted({
                    result: entry.secondResult,
                    label,
                  });
                  assert.strictEqual(
                    receipt.theoremCount,
                    name === "Aeneas" ? 2 : 3,
                    label
                  );
                  completedUnpinned.add(label);
                } else {
                  assert.isUndefined(entry.secondResult, label);
                }
                completed.add(label);
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          assert.sameMembers(
            [...completed],
            Arr.flatMap(["Dep", "Aeneas"], (name) =>
              Arr.flatMap([true, false], (declared) =>
                Arr.flatMap(["one", "two", "gone"], (place) =>
                  Arr.map(
                    ["strict", "off"],
                    (sandbox) =>
                      `${name} ${String(declared)} ${place} ${sandbox}`
                  )
                )
              )
            )
          );
          assert.sameMembers(
            [...completedUnpinned],
            ["Dep true one strict", "Aeneas true one strict"]
          );
        }),
    }),
  TIMEOUT
);
