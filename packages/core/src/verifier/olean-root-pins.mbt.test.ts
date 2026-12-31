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
const PIN_MODES = ["none", "first", "all"] as const;
const SOURCES = ["absent", "file", "dir"] as const;

it.live(
  "requires a pin for every transitive root and refuses one that project source also defines",
  () =>
    withFixture({
      deps: ["stowaway"],
      run: (root, cache) =>
        Effect.gen(function* () {
          const cases = Arr.flatMap(PIN_MODES, (pins) =>
            Arr.map(SOURCES, (source) => ({ pins, source }))
          );
          const outcomes = new Map(
            yield* Effect.forEach(
              cases,
              ({ pins, source }) =>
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
                  if (pins === "none" || source !== "absent")
                    return [label, undefined] as const;
                  const dep = digestIn(first);
                  const second = unpinned(yield* run(dep), "Other");
                  if (pins === "first") return [label, undefined] as const;
                  return [label, yield* run(dep, digestIn(second))] as const;
                }),
              {
                concurrency:
                  process.env["FORMAL_MUTANT_PLAN"] !== undefined ? 3 : 4,
              }
            )
          );
          const expectedAll = Arr.flatMap(
            ["none", "first", "all"] as const,
            (pins) =>
              Arr.map(
                ["absent", "file", "dir"] as const,
                (source) => `${pins} ${source}`
              )
          );
          const completed = new Set<string>();
          const acceptedAllAbsent: Array<string> = [];
          const verdict = yield* exhaustive({
            axes: {
              pins: PIN_MODES,
              source: SOURCES,
            },
            prop: ({ pins, source }) =>
              Effect.gen(function* () {
                const label = `${pins} ${source}`;
                assert.isTrue(outcomes.has(label), label);
                const final = outcomes.get(label);
                if (pins === "all" && source === "absent") {
                  assert.isDefined(final, label);
                  const receipt = yield* accepted({ result: final, label });
                  assert.strictEqual(receipt.theoremCount, 3, label);
                  acceptedAllAbsent.push(label);
                } else {
                  assert.isUndefined(final, label);
                }
                completed.add(label);
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          assert.sameMembers([...completed], expectedAll);
          assert.deepStrictEqual(acceptedAllAbsent, ["all absent"]);
        }),
    }),
  TIMEOUT
);
