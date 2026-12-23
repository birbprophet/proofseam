import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import {
  ALL_SHARDS,
  buildSelectOutput,
  isUnsafePath,
  loadSpecsTriggers,
  parseSpecsTriggers,
  selectShards,
} from "../../../../.github/scripts/select-shards.ts";

const REPO_ROOT = path.resolve(import.meta.dirname, "../../../..");
const EMPTY_TRIGGERS = new Set<string>();

const withTempRoot = <A>(fn: (root: string) => A): A => {
  const root = fs.mkdtempSync(path.join(os.tmpdir(), "select-shards-mbt-"));
  try {
    return fn(root);
  } finally {
    fs.rmSync(root, { recursive: true, force: true });
  }
};

const FAIL_CLOSED_PATHS = [
  "package.json",
  "apps/web/package.json",
  "packages/cli/package.json",
  "packages/core/package.json",
  "lean/lake-manifest.json",
  "lean/lakefile.toml",
  "lean/lean-toolchain",
  "specs.json",
  "tsconfig.json",
  "tsconfig.website.json",
  "apps/web/tsconfig.json",
  "packages/core/tsconfig.json",
  "vite.config.ts",
  "apps/web/vite.config.ts",
  "rust/Cargo.toml",
  "rust/proofseam-core/Cargo.toml",
  "rust/proofseam-kcheck/Cargo.toml",
  "rust/Cargo.lock",
  "rust-toolchain.toml",
  "bun.lock",
  "toolchain.manifest.json",
  ".node-version",
  ".github/workflows/ready.yml",
  ".github/workflows/stitch-guard.yml",
  ".github/workflows/release.yml",
  ".github/workflows/aeneas-main.yml",
  ".github/workflows/deploy-web.yml",
  ".github/workflows/nested/custom.yml",
  ".github/scripts/select-shards.ts",
  "packages/core/src/index.ts",
  "packages/core/src/mem.ts",
  ".semguard/rules/layer-isolation.dl",
  "packages/core/src/contract/receipt.ts",
  "packages/core/src/bun-runtime.ts",
  "scripts/unknown.ts",
  "anything/custom.spock",
  "anything/custom.spec.json",
] as const;

const UNSAFE_PATHS: ReadonlyArray<unknown> = [
  "",
  "/etc/passwd",
  "./package.json",
  "a\\b.ts",
  "a\nb.ts",
  "a\rb.ts",
  "packages/../specs.json",
  null,
  42,
];

const BAD_GLOB_PATHS = [
  "docs/guide*.md",
  "docs/guide?.md",
  "apps/web/[id].ts",
  "apps/web/id].ts",
  "docs/{a,b}.md",
  "docs/a}.md",
  "docs/!draft.md",
  "docs/#notes.md",
] as const;

const RAW_INVALID_SPECS_JSON = [
  '{"critical":["docs/a.md"],"critical":["docs/b.md"]}',
  '{"critical":["docs/a.md"],"crit\\u0069cal":["docs/b.md"]}',
  '{"mbt":{"formal/a.ts":{"covers":["docs/a.md"]},"formal/a.ts":{"covers":["docs/b.md"]}}}',
  '{"mbt":{"formal/a.ts":{"covers":["docs/a.md"],"covers":["docs/b.md"]}}}',
  '{"specs":{"formal/a.spock":{"synced":{"docs/a.md":"1","docs/a.md":"2"}}}}',
  '{"__proto__":{},"critical":["docs/a.md"]}',
  '{"critical":["docs/a.md"]} {}',
  '{"critical":["docs/guide*.md"]}',
  '{"critical":["../escape"]}',
] as const;

const EXACT_ROUTES = [
  ["rust/proofseam-core/src/lib.rs", ["lean", "rust", "packages", "core-mbt"]],
  ["rust/proofseam-core/src/sdf.rs", ["lean", "rust", "packages", "core-mbt"]],
  ["rust/proofseam-core/tests/basic.rs", ["lean", "rust", "packages"]],
  ["rust/proofseam-kcheck/src/main.rs", ["lean", "rust", "core-mbt"]],
  ["rust/proofseam-kcheck-core/src/lib.rs", ["lean", "rust", "core-mbt"]],
  ["rust/proofseam-kcheck/tests/suite.rs", ["rust"]],
  ["rust/proofseam-kcheck/tests/conformance.jsonl", ["lean", "rust"]],
  ["rust/other/helper.rs", ["rust"]],
  ["deny.toml", ["rust"]],
  ["lean/proofseam.lean", ["lean", "packages", "core-mbt"]],
  ["lean/proofseam/kcheck/session.lean", ["lean", "packages", "core-mbt"]],
  ["formal/seam-run.spock", ["formal"]],
  ["formal/notes.json", ["formal"]],
  ["docs/custom.spock", ["formal"]],
  ["docs/custom.spec.json", ["formal"]],
  ["apps/web/src/client.ts", []],
  ["apps/web/index.html", []],
  ["docs/overview.md", []],
  ["examples/demo.ts", []],
  ["examples/quickstart/run.ts", ["core-mbt"]],
  ["README.md", []],
  ["packages/core/scripts/lean-check.ts", ["lean"]],
  ["packages/core/test/realize/sdf-equiv.test.ts", ["lean"]],
  ["packages/cli/test/package-smoke.test.ts", ["packages"]],
  ["packages/cli/src/cli.ts", ["packages", "core-mbt"]],
  ["packages/core/src/realize/rust-guard.ts", ["packages"]],
  ["packages/core/test/realize/vectors.test.ts", ["packages"]],
  ["packages/core/src/witness/core.ts", ["packages", "core-mbt"]],
  ["packages/core/test/witness/transcript-binding-mbt.test.ts", ["core-mbt"]],
  ["packages/core/src/verifier/sandbox.ts", ["packages", "core-mbt"]],
  ["packages/core/test/verifier/driver-cache-mbt.test.ts", ["core-mbt"]],
] as const;

const unionShards = (
  a: ReadonlyArray<string>,
  b: ReadonlyArray<string>
): ReadonlyArray<string> => {
  const s = new Set([...a, ...b]);
  return Arr.filter(ALL_SHARDS, (id) => s.has(id));
};

it.effect(
  "routes every config, manifest, workflow, glob, Rust, Lean, web, and unsafe path fail-closed",
  () =>
    Effect.gen(function* () {
      const failVerdict = yield* exhaustive({
        axes: {
          file: FAIL_CLOSED_PATHS,
          trigger: [false, true] as const,
        },
        prop: ({ file, trigger }) =>
          Effect.sync(() => {
            const tr = trigger ? new Set([file]) : EMPTY_TRIGGERS;
            assert.deepStrictEqual(
              selectShards({ files: [file], triggers: tr }),
              [...ALL_SHARDS],
              file
            );
          }),
      });
      assert.strictEqual(failVerdict._tag, "Passed");

      const workflowFiles = Arr.map(
        fs.readdirSync(path.join(REPO_ROOT, ".github/workflows")),
        (name) => `.github/workflows/${name}`
      );
      assert.isTrue(workflowFiles.length > 0);
      for (const wfPath of workflowFiles) {
        assert.deepStrictEqual(
          selectShards({ files: [wfPath], triggers: EMPTY_TRIGGERS }),
          [...ALL_SHARDS],
          wfPath
        );
        assert.deepStrictEqual(
          selectShards({ files: [wfPath], triggers: new Set([wfPath]) }),
          [...ALL_SHARDS],
          wfPath
        );
      }

      const unsafeVerdict = yield* exhaustive({
        axes: {
          bad: UNSAFE_PATHS,
        },
        prop: ({ bad }) =>
          Effect.sync(() => {
            assert.isTrue(isUnsafePath(bad), String(bad));
            assert.deepStrictEqual(
              selectShards({ files: [bad], triggers: EMPTY_TRIGGERS }),
              [...ALL_SHARDS],
              String(bad)
            );
          }),
      });
      assert.strictEqual(unsafeVerdict._tag, "Passed");

      const globVerdict = yield* exhaustive({
        axes: {
          globPath: BAD_GLOB_PATHS,
          trigger: [false, true] as const,
        },
        prop: ({ globPath, trigger }) =>
          Effect.sync(() => {
            const tr = trigger ? new Set([globPath]) : EMPTY_TRIGGERS;
            assert.deepStrictEqual(
              selectShards({ files: [globPath], triggers: tr }),
              [...ALL_SHARDS],
              globPath
            );
            assert.deepStrictEqual(
              selectShards({
                files: ["docs/overview.md", globPath],
                triggers: tr,
              }),
              [...ALL_SHARDS],
              globPath
            );
            assert.throws(
              () => parseSpecsTriggers({ critical: [globPath] }),
              undefined,
              undefined,
              globPath
            );
            assert.throws(
              () => parseSpecsTriggers({ mbt: { [globPath]: { covers: [] } } }),
              undefined,
              undefined,
              globPath
            );
            assert.throws(
              () =>
                parseSpecsTriggers({
                  mbt: { "formal/a.ts": { covers: [globPath] } },
                }),
              undefined,
              undefined,
              globPath
            );
          }),
      });
      assert.strictEqual(globVerdict._tag, "Passed");

      const routeVerdict = yield* exhaustive({
        axes: {
          route: EXACT_ROUTES,
          trigger: [false, true] as const,
        },
        prop: ({ route: [file, want], trigger }) =>
          Effect.sync(() => {
            const tr = trigger ? new Set([file]) : EMPTY_TRIGGERS;
            const expected = trigger ? unionShards(want, ["formal"]) : want;
            const actual = selectShards({ files: [file], triggers: tr });
            assert.deepStrictEqual(actual, [...expected], file);
            const out = buildSelectOutput(actual);
            assert.strictEqual(out.has_shards, out.matrix.length > 0, file);
            assert.strictEqual(
              out.packages,
              Arr.contains(actual, "packages"),
              file
            );
            assert.strictEqual(out.rust, Arr.contains(actual, "rust"), file);
          }),
      });
      assert.strictEqual(routeVerdict._tag, "Passed");

      assert.deepStrictEqual(
        selectShards({ files: [], triggers: EMPTY_TRIGGERS }),
        [...ALL_SHARDS]
      );
      const triggers = loadSpecsTriggers(path.join(REPO_ROOT, "specs.json"));
      assert.isTrue(triggers.size > 0);
      for (const trig of triggers) {
        const res = selectShards({ files: [trig], triggers });
        assert.include(res, "formal", trig);
      }

      const rawJsonVerdict = yield* exhaustive({
        axes: {
          rawJson: RAW_INVALID_SPECS_JSON,
        },
        prop: ({ rawJson }) =>
          Effect.sync(() => {
            withTempRoot((root) => {
              const specFile = path.join(root, "specs.json");
              fs.writeFileSync(specFile, rawJson, "utf8");
              assert.throws(
                () => loadSpecsTriggers(specFile),
                undefined,
                undefined,
                rawJson
              );
            });
          }),
      });
      assert.strictEqual(rawJsonVerdict._tag, "Passed");

      withTempRoot((root) => {
        const validSpec = path.join(root, "specs.json");
        fs.writeFileSync(
          validSpec,
          '{"critical":["docs/a.md"],"mbt":{"formal/x.ts":{"covers":["docs/b.md"]}}}',
          "utf8"
        );
        assert.deepStrictEqual([...loadSpecsTriggers(validSpec)].sort(), [
          "docs/a.md",
          "docs/b.md",
          "formal/x.ts",
        ]);
      });

      assert.throws(() => parseSpecsTriggers([]));
      assert.throws(() => parseSpecsTriggers({ unknown: [] }));
      assert.throws(() => parseSpecsTriggers({ critical: ["a/*.ts"] }));
      assert.throws(() => parseSpecsTriggers({ critical: ["../escape"] }));
      assert.throws(() =>
        parseSpecsTriggers({ mbt: { "a.ts": { covers: "bad" } } })
      );
      const wf = fs.readFileSync(
        path.join(REPO_ROOT, ".github/workflows/ready.yml"),
        "utf8"
      );
      assert.include(wf, "specs.json");
      assert.include(wf, ".github/scripts/select-shards.ts");
      assert.include(wf, "node .github/scripts/select-shards.ts");
      assert.include(wf, "contents: read");
      assert.notInclude(wf, "statuses: write");
    })
);

it.effect(
  "satisfies union, permutation, idempotence, dominance, and output laws",
  () =>
    Effect.gen(function* () {
      const pool = Arr.map(EXACT_ROUTES, ([file]) => file);
      const defaultRoute = pool[0];
      const defaultFail = FAIL_CLOSED_PATHS[0];
      const verdict = yield* checkTape({
        seed: 0x51a_2d5e,
        runs: 64,
        gen: (t) => ({
          a: Arr.makeBy(t.int(1, 4), () => t.pick(pool) ?? defaultRoute),
          b: Arr.makeBy(t.int(1, 4), () => t.pick(pool) ?? defaultRoute),
          failFile: t.pick(FAIL_CLOSED_PATHS) ?? defaultFail,
          withFail: t.int(0, 3) === 0,
          withTrigger: t.int(0, 1) === 1,
        }),
        prop: ({ a, b, failFile, withFail, withTrigger }) =>
          Effect.sync(() => {
            const tr = withTrigger ? new Set([a[0]]) : EMPTY_TRIGGERS;
            const sa = selectShards({ files: a, triggers: tr });
            const sb = selectShards({ files: b, triggers: tr });
            const sab = selectShards({ files: [...a, ...b], triggers: tr });
            const sba = selectShards({ files: [...b, ...a], triggers: tr });
            const sdup = selectShards({
              files: [...a, ...a, ...b, ...b],
              triggers: tr,
            });
            assert.deepStrictEqual(sab, unionShards(sa, sb));
            assert.deepStrictEqual(sab, sba);
            assert.deepStrictEqual(sab, sdup);
            if (withFail) {
              assert.deepStrictEqual(
                selectShards({ files: [...a, failFile], triggers: tr }),
                [...ALL_SHARDS]
              );
            }
            const out = buildSelectOutput(sab);
            const set = new Set(sab);
            assert.strictEqual(out.has_shards, out.matrix.length > 0);
            assert.strictEqual(out.packages, set.has("packages"));
            assert.strictEqual(out.rust, set.has("rust"));
            assert.strictEqual(
              Arr.some(out.matrix, (m) => m.id === "formal"),
              set.has("formal")
            );
            assert.strictEqual(
              Arr.some(out.matrix, (m) => m.id === "core"),
              set.has("lean") || set.has("core-mbt")
            );
            assert.include(out.payload, `has_shards=${String(out.has_shards)}`);
            assert.include(out.payload, `packages=${String(out.packages)}`);
            assert.include(out.payload, `rust=${String(out.rust)}`);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    })
);
