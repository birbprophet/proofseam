import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

import { parse } from "@babel/parser";
import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { exhaustive } from "../../core/src/exhaustive.fake.ts";
import { casesOf, it } from "../../core/src/split-suite.fake.ts";
import * as LeanServices from "../../core/src/verifier/lean-services.fake.ts";
import { DRIVER_CACHES } from "../../core/src/verifier/sandbox.ts";
import { BINDING, plantLive } from "./anti-theater-harness.fake.ts";
import * as Sh from "./cli-shared.ts";
import { withConsumer } from "./consumer-harness.fake.ts";
import { runCli } from "./index.ts";

const TIMEOUT = 180_000;

const assertMintUsesSharedDriverCache = () => {
  const file = path.join(
    path.dirname(fileURLToPath(import.meta.url)),
    "anti-theater.ts"
  );
  const ast = parse(Sh.readUtf8Strict(file), {
    sourceType: "module",
    plugins: ["typescript"],
  });
  const calls: Array<Record<string, unknown>> = [];
  Sh.walkAst({
    node: ast,
    visit: (node) => {
      if (
        node["type"] === "CallExpression" &&
        Sh.propS({ v: node["callee"], k: "type" }) === "Identifier" &&
        Sh.propS({ v: node["callee"], k: "name" }) === "mintAntiTheaterReceipt"
      )
        calls.push(node);
    },
  });
  assert.strictEqual(calls.length, 1);
  const args = calls[0]?.["arguments"];
  if (!Arr.isArray(args)) assert.fail("expected call arguments array");
  assert.strictEqual(args.length, 1);
  const [arg] = args;
  assert.strictEqual(Sh.propS({ v: arg, k: "type" }), "ObjectExpression");
  const props = Sh.isRec(arg) ? arg["properties"] : undefined;
  if (!Arr.isArray(props)) assert.fail("expected object properties array");
  const driverCacheProps = Arr.filter(
    props,
    (prop) =>
      Sh.isRec(prop) &&
      prop["type"] === "ObjectProperty" &&
      prop["computed"] !== true &&
      Sh.propS({ v: prop["key"], k: "type" }) === "Identifier" &&
      Sh.propS({ v: prop["key"], k: "name" }) === "driverCache"
  );
  assert.strictEqual(driverCacheProps.length, 1);
  const [driverCacheProp] = driverCacheProps;
  const value = Sh.isRec(driverCacheProp)
    ? driverCacheProp["value"]
    : undefined;
  assert.deepStrictEqual(Sh.memberChain(value), ["Sh", "DRIVER_CACHE"]);
};

const CONFIGS = {
  golden: BINDING,
  drifted: { ...BINDING, artifactPath: "drifted.txt" },
} as const;
const CONFIG_KEYS = ["golden", "drifted"] as const satisfies ReadonlyArray<
  keyof typeof CONFIGS
>;
const KEPT_CONFIGS = casesOf(CONFIG_KEYS);

it.live(
  "fails check when a configured anti-theater binding cannot be minted",
  () =>
    Effect.gen(function* () {
      assertMintUsesSharedDriverCache();
      const outcomes = new Map(
        yield* Effect.forEach(
          KEPT_CONFIGS,
          (kind) =>
            withConsumer((dir) =>
              Effect.gen(function* () {
                const put = plantLive(dir);
                put(
                  "proofseam.json",
                  JSON.stringify({
                    version: 1,
                    verifier: { antiTheater: [CONFIGS[kind]] },
                  })
                );
                const result = yield* runCli(["check", "--cwd", dir]);
                return [kind, result] as const;
              })
            ),
          { concurrency: 2 }
        )
      );
      const cached = DRIVER_CACHES.get(Sh.DRIVER_CACHE);
      assert.isDefined(cached);
      assert.isNotEmpty(cached.dir);
      assert.isAtLeast(cached.entries.size, 1);
      assert.strictEqual(
        fs.readdirSync(cached.dir).length,
        cached.entries.size
      );
      for (const [entryDir, bin] of cached.entries.values()) {
        assert.isTrue(fs.existsSync(entryDir), entryDir);
        assert.isTrue(fs.existsSync(bin), bin);
      }
      const checkKind = (kind: (typeof CONFIG_KEYS)[number]) =>
        Effect.sync(() => {
          const outcome = outcomes.get(kind);
          assert.isDefined(outcome, kind);
          const { check, exitCode, output } = outcome;
          const golden = kind === "golden";
          assert.strictEqual(exitCode, golden ? 0 : 2, output);
          assert.include(
            output,
            golden ? "anti-theater verdict pinned by" : "callgraph-binding"
          );
          const [tier] = check?.tiers ?? [];
          assert.deepStrictEqual(
            Arr.map(tier?.antiTheater ?? [], (e) => e.minted.target),
            golden ? ["verdict"] : []
          );
        });
      if (KEPT_CONFIGS.length === 1) {
        yield* checkKind(KEPT_CONFIGS[0]);
        return;
      }
      const verdict = yield* exhaustive({
        axes: { kind: KEPT_CONFIGS },
        prop: ({ kind }) => checkKind(kind),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }).pipe(Effect.provide(LeanServices.layer)),
  TIMEOUT
);
