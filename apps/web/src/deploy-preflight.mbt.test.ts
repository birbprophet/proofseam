import { assert, describe, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Record from "effect/Record";
import * as Str from "effect/String";

import { failure, type World } from "./cloudflare-api.fake.ts";
import {
  APEX,
  clean,
  covered,
  deployPreflightOps,
  endpoints,
  faults,
  foreignRule,
  mismatches,
  mutations,
  WWW,
} from "./deploy-preflight/fixtures.fake.ts";

const { deploy, domain, inspect, redirect, remapDomain, replyWith, withRules } =
  deployPreflightOps;

describe("deploy preflight MBT oracle", () => {
  it.effect("refuses every mutation, fault, and declaration mismatch", () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const mutationRun = yield* exhaustive({
        axes: { mutation: mutations },
        prop: ({ mutation }) =>
          Effect.gen(function* () {
            const { codes } = yield* inspect(mutation.change(clean));
            assert.include(codes, mutation.code, mutation.name);
            for (const found of codes) seen.add(found);
          }),
      });
      assert.strictEqual(mutationRun.runs, mutations.length);
      const faultRun = yield* exhaustive({
        axes: { endpoint: endpoints, fault: faults },
        prop: ({ endpoint, fault }) =>
          Effect.gen(function* () {
            const { codes } = yield* inspect(clean, { [endpoint]: fault });
            assert.isTrue(
              Arr.some(
                codes,
                (code) => code === "api-error" || code === "unexpected-shape"
              ),
              `${endpoint} ${JSON.stringify(fault)}`
            );
            for (const found of codes) seen.add(found);
          }),
      });
      assert.strictEqual(faultRun.runs, endpoints.length * faults.length);
      const mismatchRun = yield* exhaustive({
        axes: { mismatch: mismatches },
        prop: ({ mismatch }) =>
          Effect.gen(function* () {
            const { codes } = yield* inspect(clean, {}, mismatch.target);
            assert.include(codes, mismatch.code);
            for (const found of codes) seen.add(found);
          }),
      });
      assert.strictEqual(mismatchRun.runs, mismatches.length);
      assert.sameMembers([...seen], Record.keys(covered));
    })
  );

  it.effect("accepts matching state and refuses each generated mutation", () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x0de9_10ad,
        runs: 200,
        gen: (t) => {
          const previews = t.pick([false, null, undefined]);
          const domains = [
            domain(WWW, { previews_enabled: previews }),
            domain(APEX, { previews_enabled: previews }),
          ];
          const world: World = {
            tags: [...clean.tags, `team:${t.int(0, 9)}`],
            versions: clean.versions,
            domains: t.int(0, 1) === 0 ? domains : Arr.reverse(domains),
            resultInfo: t.pick([
              undefined,
              null,
              {},
              { count: 2, page: 1, total_count: 2, total_pages: 1 },
            ]),
            rules: clean.rules,
          };
          return { world, mutation: t.pick(mutations) };
        },
        prop: ({ world, mutation }) =>
          Effect.gen(function* () {
            const accepted = yield* inspect(world);
            assert.deepStrictEqual(accepted.refusals, []);
            assert.strictEqual(accepted.record.length, 5);
            assert.isDefined(mutation);
            const refused = yield* inspect(mutation.change(world));
            assert.include(refused.codes, mutation.code, mutation.name);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed");
      assert.strictEqual(verdict.runs, 200);
    })
  );

  it.live(
    "agrees with the installed provider on accepted and mutated states",
    () =>
      Effect.gen(function* () {
        const acceptedRun = yield* exhaustive({
          axes: {
            order: ["declared", "reversed"],
            previews: [undefined, false, null],
          },
          prop: ({ order, previews }) =>
            Effect.gen(function* () {
              const liveDomains = [
                domain(
                  WWW,
                  previews === undefined ? {} : { previews_enabled: previews }
                ),
                domain(
                  APEX,
                  previews === undefined ? {} : { previews_enabled: previews }
                ),
              ];
              const world: World = {
                ...clean,
                domains:
                  order === "declared" ? liveDomains : Arr.reverse(liveDomains),
              };
              const { refusals } = yield* inspect(world);
              assert.deepStrictEqual(refusals, []);
              const settled = yield* deploy(world);
              assert.deepStrictEqual(settled, {
                owned: true,
                applied: true,
                writes: [],
              });
            }),
        });
        assert.strictEqual(acceptedRun.runs, 6);
        const mutationRun = yield* exhaustive({
          axes: { mutation: mutations },
          prop: ({ mutation }) =>
            Effect.gen(function* () {
              const world = mutation.change(clean);
              const { codes } = yield* inspect(world);
              const outcome = yield* deploy(world);
              const safe =
                outcome.owned && outcome.applied && outcome.writes.length === 0;
              assert.isTrue(safe || codes.length > 0, mutation.name);
            }),
        });
        assert.strictEqual(mutationRun.runs, mutations.length);
        const previewRun = yield* exhaustive({
          axes: { hostname: [WWW, APEX] },
          prop: ({ hostname }) =>
            Effect.gen(function* () {
              const world = remapDomain(hostname, { previews_enabled: true })(
                clean
              );
              const { writes } = yield* deploy(world);
              assert.isTrue(
                Arr.some(
                  writes,
                  (request) =>
                    Str.startsWith("DELETE ")(request) &&
                    Str.endsWith(`/id-${hostname}`)(request)
                )
              );
            }),
        });
        assert.strictEqual(previewRun.runs, 2);
        const shared = withRules(redirect(), foreignRule)(clean);
        const { refusals } = yield* inspect(shared);
        assert.deepStrictEqual(
          Arr.map(refusals, (found) => found.code),
          ["redirect-phase-shared"]
        );
        const replaced = yield* deploy(shared, {
          rules: replyWith(
            403,
            failure({ code: 10001, message: "Method not allowed for token" })
          ),
        });
        assert.isTrue(
          Arr.some(
            replaced.writes,
            (request) =>
              Str.startsWith("PUT ")(request) &&
              Str.endsWith("/entrypoint")(request)
          )
        );
        const disabled = yield* deploy(
          withRules(redirect({ enabled: false }))(clean)
        );
        assert.deepStrictEqual(disabled.writes, []);
      }),
    { timeout: 60_000 }
  );
});
