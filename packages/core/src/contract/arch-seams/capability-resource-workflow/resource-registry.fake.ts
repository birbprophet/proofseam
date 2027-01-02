import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as E from "effect/Effect";

import { encodeTraceJson, evaluateArchSeamsWithSources } from "../../index.ts";
import {
  buildResourceRegistryScenario,
  RESOURCE_REGISTRY_CASES,
} from "./resource-registry-fixtures.fake.ts";

export const registerResourceRegistryTests = () => {
  it.live(
    "resource-registry seam enforces scoped read/write guards, erasure coverage, and exhaustive domain union handling",
    () =>
      E.gen(function* () {
        const result = yield* exhaustive({
          axes: { c: RESOURCE_REGISTRY_CASES },
          prop: ({ c }) =>
            E.sync(() => {
              const scenario = buildResourceRegistryScenario(c.id);
              const verdict = evaluateArchSeamsWithSources(scenario);

              if (c.expectedCode === undefined) {
                assert.isTrue(verdict.accepted, encodeTraceJson(verdict));
              } else {
                assert.isFalse(verdict.accepted, c.id);
                assert.isTrue(
                  Arr.some(
                    verdict.violations,
                    (v) => v.code === c.expectedCode
                  ),
                  `${c.id}: expected ${c.expectedCode}, got ${encodeTraceJson(verdict.violations)}`
                );
              }
            }),
        });
        assert.strictEqual(result._tag, "Passed", encodeTraceJson(result));
      })
  );
};
