import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as E from "effect/Effect";

import { encodeTraceJson, evaluateArchSeamsWithSources } from "../../index.ts";

export const registerCapabilityIsolationTests = () => {
  it.live(
    "capability-isolation seam blocks forbidden DOM, WebGL, network, filesystem imports/globals, dynamic eval, and failed runtime probes",
    () =>
      E.gen(function* () {
        const toml = `[[capability-isolation]]
name = "pure_sim"
entry = "src/sim.ts"
forbid = ["dom", "webgl", "network", "filesystem"]
allow_imports = ["effect/Array"]
require_runtime_probe = true
`;
        const cleanSim = `import * as A from "effect/Array";
import { add } from "./math.ts";
export const step = (xs: ReadonlyArray<number>) => {
  const window = 4;
  return A.map(xs, (x) => add(x, window));
};
`;
        const cleanMath = `export const add = (a: number, b: number) => a + b;\n`;

        const cases = [
          { id: "clean", expectedCode: undefined },
          { id: "fs-import", expectedCode: "forbidden-capability-import" },
          {
            id: "fs-import-no-allowlist",
            expectedCode: "forbidden-capability-import",
          },
          { id: "http-import", expectedCode: "forbidden-capability-import" },
          {
            id: "unlisted-import",
            expectedCode: "forbidden-capability-import",
          },
          { id: "dom-global", expectedCode: "forbidden-capability-global" },
          { id: "webgl-ctx", expectedCode: "forbidden-capability-global" },
          { id: "fetch-global", expectedCode: "forbidden-capability-global" },
          {
            id: "globalThis-fetch",
            expectedCode: "forbidden-capability-global",
          },
          {
            id: "transitive-fs",
            expectedCode: "forbidden-capability-import",
          },
          { id: "dynamic-import", expectedCode: "dynamic-capability-import" },
          { id: "eval-call", expectedCode: "dynamic-capability-import" },
          { id: "missing-probe", expectedCode: "runtime-probe-missing" },
          { id: "failed-probe", expectedCode: "runtime-probe-failed" },
        ] as const;

        const result = yield* exhaustive({
          axes: { c: cases },
          prop: ({ c }) =>
            E.sync(() => {
              let activeToml = toml;
              let sim = cleanSim;
              let math = cleanMath;
              let probes:
                | ReadonlyArray<{
                    readonly seamName: string;
                    readonly entry: string;
                    readonly ok: boolean;
                    readonly blockedCapabilities: ReadonlyArray<
                      "dom" | "webgl" | "network" | "filesystem"
                    >;
                    readonly error?: string;
                  }>
                | undefined = [
                {
                  seamName: "pure_sim",
                  entry: "src/sim.ts",
                  ok: true,
                  blockedCapabilities: [],
                },
              ];

              if (c.id === "fs-import")
                sim = 'import * as fs from "node:fs";\nexport const x = fs;\n';
              if (c.id === "fs-import-no-allowlist") {
                activeToml = toml.replace(
                  'allow_imports = ["effect/Array"]\n',
                  ""
                );
                sim = 'import * as fs from "node:fs";\nexport const x = fs;\n';
              }
              if (c.id === "http-import")
                sim =
                  'import * as http from "node:http";\nexport const x = http;\n';
              if (c.id === "unlisted-import")
                sim =
                  'import * as S from "effect/String";\nexport const x = S;\n';
              if (c.id === "dom-global")
                sim = "export const t = () => document.title;\n";
              if (c.id === "webgl-ctx")
                sim =
                  'export const g = (c: { getContext: (k: string) => unknown }) => c.getContext("webgl2");\n';
              if (c.id === "fetch-global")
                sim = 'export const r = () => fetch("https://example.com");\n';
              if (c.id === "globalThis-fetch")
                sim = "export const r = () => globalThis.fetch;\n";
              if (c.id === "transitive-fs")
                math =
                  'import * as fs from "node:fs";\nexport const add = (a: number, b: number) => a + b + Number(Boolean(fs));\n';
              if (c.id === "dynamic-import")
                sim = "export const load = (p: string) => import(p);\n";
              if (c.id === "eval-call")
                sim = 'export const bad = () => eval("1+1");\n';
              if (c.id === "missing-probe") probes = undefined;
              if (c.id === "failed-probe")
                probes = [
                  {
                    seamName: "pure_sim",
                    entry: "src/sim.ts",
                    ok: false,
                    blockedCapabilities: ["network"],
                    error: "PROOFSEAM_CAPABILITY_BLOCKED:network:fetch",
                  },
                ];

              const verdict = evaluateArchSeamsWithSources({
                toml: activeToml,
                sources: [
                  { path: "src/sim.ts", content: sim },
                  { path: "src/math.ts", content: math },
                ],
                runtimeProbes: probes,
              });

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
