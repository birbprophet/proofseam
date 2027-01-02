import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as E from "effect/Effect";
import * as R from "effect/Result";

import {
  ARCH_SEAM_TOML_SECTIONS,
  ARCH_SEAMS_SCHEMA_VERSION,
  archSeamsSourcePaths,
  encodeTraceJson,
  evaluateArchSeamsEnvelope,
  evaluateArchSeamsJson,
  evaluateArchSeamsWithSources,
  parseArchSeamsToml,
} from "../index.ts";

const VALID_ARCH_TOML = `[[capability-isolation]]
name = "pure_core"
entry = "src/pure.ts"
forbid = ["dom", "network"]
`;

export const registerTomlAndHardeningTests = () => {
  it.live(
    "proofseam.toml parser and envelope evaluator reject legacy settings, unknown sections, duplicates, prototype pollution, traversal, and inline+disk conflicts",
    () =>
      E.gen(function* () {
        const result = yield* exhaustive({
          axes: {
            scenario: [
              "empty",
              "syntax-error",
              "unknown-section",
              "legacy-version",
              "legacy-mode",
              "legacy-coverage",
              "duplicate-name",
              "excess-property",
              "path-traversal",
              "proto-key-json",
              "inline-plus-external",
              "duplicate-source-path",
              "valid-with-trace-diff",
            ] as const,
          },
          prop: ({ scenario }) =>
            E.sync(() => {
              if (scenario === "empty") {
                const r = parseArchSeamsToml({ source: "" });
                assert.isTrue(R.isFailure(r));
                const v = evaluateArchSeamsWithSources({
                  toml: "",
                  sources: [],
                });
                assert.isFalse(v.accepted);
                assert.strictEqual(v.violations[0]?.code, "empty-manifest");
                return;
              }
              if (scenario === "syntax-error") {
                const r = parseArchSeamsToml({
                  source: "[[capability-isolation]\n",
                });
                assert.isTrue(R.isFailure(r));
                return;
              }
              if (scenario === "unknown-section") {
                const r = parseArchSeamsToml({
                  source: "[unknown_thing]\nx = 1\n",
                });
                assert.isTrue(R.isFailure(r));
                if (R.isFailure(r))
                  assert.include(r.failure.message, "unknown section");
                return;
              }
              if (scenario === "legacy-version") {
                const r = parseArchSeamsToml({
                  source: "version = 1\n" + VALID_ARCH_TOML,
                });
                assert.isTrue(R.isFailure(r));
                if (R.isFailure(r))
                  assert.include(
                    r.failure.message,
                    "belongs in proofseam.json"
                  );
                return;
              }
              if (scenario === "legacy-mode") {
                const r = parseArchSeamsToml({
                  source: 'mode = "gate"\n' + VALID_ARCH_TOML,
                });
                assert.isTrue(R.isFailure(r));
                if (R.isFailure(r))
                  assert.include(
                    r.failure.message,
                    "belongs in proofseam.json"
                  );
                return;
              }
              if (scenario === "legacy-coverage") {
                const r = parseArchSeamsToml({
                  source: "[coverage]\n" + VALID_ARCH_TOML,
                });
                assert.isTrue(R.isFailure(r));
                if (R.isFailure(r))
                  assert.include(
                    r.failure.message,
                    "coverage belongs in proofseam.json"
                  );
                return;
              }
              if (scenario === "duplicate-name") {
                const dupToml = `${VALID_ARCH_TOML}
[[workflow-ffi]]
name = "pure_core"
[workflow-ffi.assets]
manifest = "assets/manifest.json"
`;
                const v = evaluateArchSeamsWithSources({
                  toml: dupToml,
                  sources: [],
                });
                assert.isFalse(v.accepted);
                assert.strictEqual(
                  v.violations[0]?.code,
                  "duplicate-seam-name"
                );
                return;
              }
              if (scenario === "excess-property") {
                const r = parseArchSeamsToml({
                  source: VALID_ARCH_TOML + 'extra_unlisted = "bad"\n',
                });
                assert.isTrue(R.isFailure(r));
                return;
              }
              if (scenario === "path-traversal") {
                const r = parseArchSeamsToml({
                  source: `[[capability-isolation]]
name = "escape"
entry = "../outside.ts"
forbid = ["dom"]
`,
                });
                assert.isTrue(R.isFailure(r));
                return;
              }
              if (scenario === "proto-key-json") {
                const v = evaluateArchSeamsJson(
                  `{"schemaVersion":"${ARCH_SEAMS_SCHEMA_VERSION}","toml":${JSON.stringify(VALID_ARCH_TOML)},"__proto__":{"polluted":true}}`
                );
                assert.isFalse(v.accepted);
                assert.strictEqual(v.violations[0]?.code, "invalid-input");
                return;
              }
              if (scenario === "inline-plus-external") {
                const v = evaluateArchSeamsEnvelope({
                  raw: {
                    schemaVersion: ARCH_SEAMS_SCHEMA_VERSION,
                    toml: VALID_ARCH_TOML,
                    sources: [
                      { path: "src/pure.ts", content: "export const a = 1;\n" },
                    ],
                  },
                  external: {
                    sources: [
                      { path: "src/pure.ts", content: "export const a = 1;\n" },
                    ],
                  },
                });
                assert.isFalse(v.accepted);
                assert.include(
                  v.violations[0]?.message ?? "",
                  "Cannot supply inline sources together with external disk sources"
                );
                return;
              }
              if (scenario === "duplicate-source-path") {
                const v = evaluateArchSeamsWithSources({
                  toml: VALID_ARCH_TOML,
                  sources: [
                    { path: "src/pure.ts", content: "export const a = 1;\n" },
                    { path: "src/pure.ts", content: "export const a = 2;\n" },
                  ],
                });
                assert.isFalse(v.accepted);
                assert.strictEqual(
                  v.violations[0]?.code,
                  "duplicate-source-path"
                );
                return;
              }
              const mixed = `${VALID_ARCH_TOML}
[[trace-diff]]
name = "td"
`;
              const parsedMixed = parseArchSeamsToml({
                source: mixed,
                allowTraceDiff: true,
              });
              assert.isTrue(
                R.isSuccess(parsedMixed),
                encodeTraceJson(parsedMixed)
              );
              if (R.isSuccess(parsedMixed)) {
                assert.deepEqual(archSeamsSourcePaths(parsedMixed.success), [
                  "src/pure.ts",
                ]);
              }
              assert.strictEqual(ARCH_SEAM_TOML_SECTIONS.length, 5);
            }),
        });
        assert.strictEqual(result._tag, "Passed", encodeTraceJson(result));
      })
  );
};
