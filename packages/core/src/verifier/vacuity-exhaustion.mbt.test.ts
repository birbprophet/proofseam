import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { exhaustive } from "../exhaustive.fake.ts";
import * as LeanServices from "./lean-services.fake.ts";

const TIMEOUT = 120_000;
const DRIVER_CACHE = V.makeLeanDriverCache();
const DOUBLINGS = [2, 10] as const;
const CASES = {
  instance: {
    premise: (depth: string) => `(_i : Fin (d${depth} (x + 1)))`,
    message: "inhabitation check unresolved",
  },
  branch: {
    premise: (depth: string) => `(_f : Fin (d${depth} (x + 1)) → Empty)`,
    message: "inhabitation check unresolved",
  },
  refutation: {
    premise: (depth: string) => `(_e : d${depth} x = 0)`,
    message: "maximum recursion depth",
  },
} as const;

const auditSource = (source: string) =>
  Effect.scoped(
    Effect.gen(function* () {
      const dir = yield* Effect.acquireRelease(
        Effect.sync(() =>
          fs.realpathSync(
            fs.mkdtempSync(path.join(os.tmpdir(), "vacuity-exhaustion-"))
          )
        ),
        (d) => Effect.sync(() => fs.rmSync(d, { recursive: true, force: true }))
      );
      fs.writeFileSync(path.join(dir, "Sample.lean"), `${source}\n`);
      return yield* Effect.result(
        V.runStrictLeanAudit({
          config: {
            projectDir: dir,
            workspaceDir: dir,
            sandboxMode: "auto",
            driverCache: DRIVER_CACHE,
          },
          request: {
            moduleName: "Sample",
            specHash: "unpinned",
            sourcePath: "Sample.lean",
          },
        }).pipe(Effect.provide(LeanServices.layer))
      );
    })
  );

const KINDS = ["instance", "branch", "refutation"] as const;

it.live(
  "refuses a theorem whose premise check runs out of resources instead of calling it unwitnessed",
  () =>
    Effect.gen(function* () {
      const pairs = Arr.flatMap(KINDS, (kind) =>
        Arr.map(DOUBLINGS, (doublings) => ({ kind, doublings }))
      );
      const outcomes = new Map<
        string,
        Effect.Success<ReturnType<typeof auditSource>>
      >(
        yield* Effect.forEach(
          pairs,
          ({ kind, doublings }) => {
            const { premise } = CASES[kind];
            const towers = Arr.makeBy(
              doublings,
              (k) =>
                `abbrev d${String(k + 1)} (x : Nat) : Nat := d${String(k)} (d${String(k)} x)`
            );
            return Effect.map(
              auditSource(
                Arr.join(
                  [
                    "abbrev d0 (x : Nat) : Nat := x + 0",
                    ...towers,
                    `theorem t (x : Nat) ${premise(String(doublings))} (h : x < 5) : x < 6 := Nat.lt_succ_of_lt h`,
                  ],
                  "\n"
                )
              ),
              (result) => [`${kind} ${String(doublings)}`, result] as const
            );
          },
          { concurrency: 3 }
        )
      );
      const verdict = yield* exhaustive({
        axes: {
          kind: KINDS,
          doublings: DOUBLINGS,
        },
        prop: ({ kind, doublings }) =>
          Effect.sync(() => {
            const { message } = CASES[kind];
            const label = `${kind} ${String(doublings)}`;
            const result = outcomes.get(label);
            assert.isDefined(result, label);
            const refusal = Result.isSuccess(result)
              ? ""
              : result.failure.message;
            if (doublings === 2 && kind !== "branch")
              assert.strictEqual(refusal, "", label);
            else
              assert.include(
                refusal,
                doublings === 2 ? "hypotheses are unsatisfiable" : message,
                label
              );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
