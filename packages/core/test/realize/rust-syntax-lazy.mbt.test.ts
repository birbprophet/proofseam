import { readFileSync } from "node:fs";
import * as path from "node:path";
import { pathToFileURL } from "node:url";

import { assert, it, vi } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { resolveZeroMagicConstantPolicy } from "../../src/contract/index.ts";
import { exhaustive } from "../exhaustive.ts";

const TIMEOUT = 60_000;
const SOURCE =
  "#![no_std]\n#![forbid(unsafe_code)]\npub fn add(a: u32) -> u32 { a }\n";
const MODULES = path.resolve(import.meta.dirname, "../../node_modules");
const asset = (pkg: string, file: string): Promise<Uint8Array> =>
  Promise.resolve(readFileSync(path.join(MODULES, pkg, file)));

const load = async () => {
  vi.resetModules();
  const [syntax, crate, guard, collect, witness] = await Promise.all([
    import("../../src/realize/rust-syntax.ts"),
    import("../../src/realize/rust-crate.ts"),
    import("../../src/realize/rust-guard.ts"),
    import("../../src/realize/rust-crate-collect.ts"),
    import("../../src/witness/zero-magic-constant.ts"),
  ]);
  const uses: ReadonlyArray<() => unknown> = [
    () => syntax.classifyRustProfile(SOURCE, "lib.rs"),
    () => syntax.maskRustSource({ src: SOURCE }),
    () => crate.stripRustCfgTestItems(SOURCE),
    () => guard.inspectRustCrateScope(SOURCE),
    () => guard.validateRustSource(SOURCE),
    () => guard.extractRustFunctionNames(SOURCE),
    () =>
      collect.validateCrateRustSource({
        src: SOURCE,
        isCrateRoot: true,
        allowedExternCrates: [],
      }),
  ];
  return { syntax, uses, witness };
};

const FAILURES = {
  grammar: "tree-sitter-rust",
  runtime: "web-tree-sitter",
} as const;

it.effect(
  "refuses every parser use until one shared load succeeds and retries after a failure",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          broken: ["grammar", "runtime", "none"] as const,
          callers: [1, 3],
        },
        prop: ({ broken, callers }) =>
          Effect.gen(function* () {
            const { syntax, uses } = yield* Effect.promise(load);
            const assertRefused = () => {
              for (const use of uses) {
                const outcome = Result.try(use);
                assert.isTrue(Result.isFailure(outcome));
                if (Result.isFailure(outcome))
                  assert.instanceOf(
                    outcome.failure,
                    syntax.RustSyntaxUnavailable
                  );
              }
            };
            const prepareAll = (loader: typeof asset) =>
              Effect.all(
                Arr.makeBy(callers, () =>
                  Effect.result(syntax.prepareRustSyntax(loader))
                ),
                { concurrency: callers }
              );
            assertRefused();
            if (broken !== "none") {
              const refused = yield* prepareAll((pkg, file) =>
                pkg === FAILURES[broken]
                  ? Promise.reject(new Error(`no ${pkg}`))
                  : asset(pkg, file)
              );
              for (const outcome of refused) {
                assert.isTrue(Result.isFailure(outcome));
                if (Result.isFailure(outcome))
                  assert.strictEqual(
                    outcome.failure.message,
                    `Rust parser unavailable: no ${FAILURES[broken]}`
                  );
              }
              assertRefused();
            }
            const loaded: Array<string> = [];
            const counted: typeof asset = (pkg, file) => {
              loaded.push(pkg);
              return asset(pkg, file);
            };
            assert.isTrue(
              Arr.every(yield* prepareAll(counted), Result.isSuccess)
            );
            assert.deepStrictEqual(loaded, [
              "tree-sitter-rust",
              "web-tree-sitter",
            ]);
            yield* syntax.prepareRustSyntax(() =>
              Promise.reject(new Error("loaded twice"))
            );
            for (const use of uses) use();
            assert.deepStrictEqual(
              syntax.classifyRustProfile("fn f( {", "a.rs").length > 0,
              true
            );
            assert.include(
              syntax.maskRustSource({ src: `${SOURCE}// x\n` }),
              "pub fn add"
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "shares one WASM runtime with the witness analyzer in either order",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { first: ["realize", "witness"] as const },
        prop: ({ first }) =>
          Effect.gen(function* () {
            const { syntax, uses, witness } = yield* Effect.promise(load);
            const realize = syntax.prepareRustSyntax();
            const analyze = Effect.promise(() => witness.prepareRustAnalyzer());
            if (first === "realize") yield* realize;
            const status = yield* analyze;
            assert.isTrue(status.ready);
            if (first === "witness") yield* realize;
            for (const use of uses) use();
            assert.isTrue(
              Str.includes("pub fn add")(
                syntax.maskRustSource({ src: SOURCE }) ?? ""
              )
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const RUNTIME = pathToFileURL(
  path.join(MODULES, "web-tree-sitter/web-tree-sitter.js")
).href;
const importRuntime: (
  url: string
) => Promise<typeof import("web-tree-sitter")> = (url) => import(url);
let copies = 0;

const loadCold = (failures: number) =>
  Effect.promise(async () => {
    copies += 1;
    const runtime = await importRuntime(`${RUNTIME}?cold=${String(copies)}`);
    const { Parser } = runtime;
    const start = Parser.init.bind(Parser);
    let inits = 0;
    Parser.init = async (options) => {
      inits += 1;
      const broken = inits <= failures;
      await new Promise((resolve) => setTimeout(resolve, 20));
      if (broken) throw new Error("no runtime");
      await start(options);
    };
    assert.throws(() => new Parser());
    vi.doMock("web-tree-sitter", () => ({ ...runtime }));
    const loaded = await load();
    vi.doUnmock("web-tree-sitter");
    return { ...loaded, inits: () => inits };
  });

it.effect(
  "starts one cold WASM runtime for simultaneous realize and witness callers and retries a failed start",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          first: ["realize", "witness"] as const,
          failures: [0, 1, 2],
        },
        prop: ({ first, failures }) =>
          Effect.gen(function* () {
            const { syntax, uses, witness, inits } = yield* loadCold(failures);
            const realize = Effect.map(
              Effect.result(syntax.prepareRustSyntax()),
              Result.isSuccess
            );
            const analyze = Effect.map(
              Effect.promise(() => witness.prepareRustAnalyzer()),
              ({ ready }) => ready
            );
            const starts =
              first === "realize" ? [realize, analyze] : [analyze, realize];
            for (let round = 1; round <= failures + 1; round += 1) {
              const ready = yield* Effect.all(starts, { concurrency: 2 });
              const succeeds = round > failures;
              assert.deepStrictEqual(ready, [succeeds, succeeds]);
              assert.strictEqual(inits(), round);
            }
            for (const use of uses) use();
            assert.deepStrictEqual(
              witness.analyzeZeroMagicConstantSource({
                file: "lib.rs",
                source: SOURCE,
                policy: resolveZeroMagicConstantPolicy({
                  mathPaths: ["lib.rs"],
                }),
              }),
              []
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const loadBroken = (broken: "runtime" | "grammar") =>
  Effect.acquireUseRelease(
    Effect.sync(() => {
      vi.resetModules();
      const fail = () => Promise.reject(new Error(`no ${broken}`));
      vi.doMock("web-tree-sitter", () => ({
        Parser: class {
          static init = broken === "runtime" ? fail : () => Promise.resolve();
        },
        Language: { load: fail },
      }));
    }),
    () => Effect.promise(() => import("../../src/realize/index.ts")),
    () =>
      Effect.sync(() => {
        vi.doUnmock("web-tree-sitter");
      })
  );

it.effect(
  "turns an unavailable parser into a structured refusal at each crate entry point",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          broken: ["runtime", "grammar"] as const,
          entry: ["audit", "realize"] as const,
        },
        prop: ({ broken, entry }) =>
          Effect.gen(function* () {
            const realize = yield* loadBroken(broken);
            const message = `Rust parser unavailable: no ${broken}`;
            if (entry === "audit") {
              const audited = yield* Effect.result(
                realize.auditRustCrate({
                  cwd: import.meta.dirname,
                  crateDir: ".",
                })
              );
              assert.isTrue(Result.isFailure(audited));
              if (Result.isFailure(audited))
                assert.deepInclude(audited.failure, {
                  code: "parser",
                  message,
                });
              return;
            }
            const realized = yield* realize.runCrateRustRealization({
              workspaceRoot: import.meta.dirname,
              request: {},
            });
            assert.strictEqual(realized._tag, "Rejected");
            if (realized._tag !== "Rejected") return;
            assert.strictEqual(realized.reason, message);
            assert.deepStrictEqual(
              Arr.map(realized.diagnostics, ({ code }) => code),
              ["CRATE_TOOLCHAIN_UNAVAILABLE"]
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
