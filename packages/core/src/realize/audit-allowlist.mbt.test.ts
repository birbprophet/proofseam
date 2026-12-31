import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import {
  AllowedNoStdDep,
  decodeProofseamConfig,
} from "@proofseam/core/contract";
import {
  auditRustCrate,
  type CrateAllowlist,
  mergeCrateAllowlists,
  parseAllowedDepFlag,
  prepareRustSyntax,
  validateCrateRustSource,
} from "@proofseam/core/realize";
import { runCli } from "@proofseam/core/realize/cli";
import * as Arbitrary from "effect/Arbitrary";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { HEADER, packageToml } from "./crate-fixture.fake.ts";

await Effect.runPromise(prepareRustSyntax());

interface ReusableFixture {
  readonly root: string;
  readonly writeFile: (rel: string, content: string) => void;
  readonly removePath: (rel: string) => void;
}

const writeFixtureFiles = (
  root: string,
  files: Readonly<Record<string, string>>
): void => {
  for (const [rel, text] of Rec.toEntries(files)) {
    const file = path.join(root, rel);
    fs.mkdirSync(path.dirname(file), { recursive: true });
    fs.writeFileSync(file, text);
  }
};

const withReusableFixture = <A, E, R>(i: {
  readonly prefix: string;
  readonly baseFiles: Readonly<Record<string, string>>;
  readonly use: (fixture: ReusableFixture) => Effect.Effect<A, E, R>;
}): Effect.Effect<A, E, R> =>
  Effect.acquireUseRelease(
    Effect.sync(() => {
      const root = fs.realpathSync(
        fs.mkdtempSync(path.join(os.tmpdir(), i.prefix))
      );
      writeFixtureFiles(root, i.baseFiles);
      const written = new Map<string, string>();
      for (const [rel, text] of Rec.toEntries(i.baseFiles))
        written.set(rel, text);
      return { root, written };
    }),
    ({ root, written }) =>
      i.use({
        root,
        writeFile: (rel, content) => {
          if (written.get(rel) === content) return;
          const file = path.join(root, rel);
          fs.mkdirSync(path.dirname(file), { recursive: true });
          fs.writeFileSync(file, content);
          written.set(rel, content);
        },
        removePath: (rel) => {
          const target = path.join(root, rel);
          fs.rmSync(target, { recursive: true, force: true });
          const prefix = `${rel}/`;
          for (const key of written.keys()) {
            if (key === rel || Str.startsWith(prefix)(key)) written.delete(key);
          }
        },
      }),
    ({ root }) =>
      Effect.sync(() => fs.rmSync(root, { recursive: true, force: true }))
  );

const LIBM = { name: "libm", exactVersion: "=0.2.16" };

const FULL: CrateAllowlist = {
  allowedNoStdDeps: [LIBM],
  allowedFeatures: ["bar", "default", "libm/default"],
  allowedCrateTypes: ["cdylib"],
};

type Shape = {
  readonly lib: string;
  readonly deps: string;
  readonly shared: string;
  readonly dev: string;
  readonly use: string;
};

const BARE_LIBM = 'libm = "=0.2.16"';

const PINNED_LIBM = 'libm = { version = "=0.2.16", default-features = false }';

const SHAPE: Shape = {
  lib: '["rlib", "cdylib"]',
  deps: 'libm = { version = "=0.2.16", default-features = false }\nb = { path = "../b", features = ["bar"] }',
  shared: 'b = { path = "b" }',
  dev: "",
  use: "",
};

const files = (shape: Shape) => ({
  "Cargo.toml": `[workspace]\nmembers = ["a", "b"]\nresolver = "3"\n[workspace.dependencies]\n${shape.shared}\n`,
  "a/Cargo.toml": packageToml({
    name: "a",
    rest: `[lib]\ncrate-type = ${shape.lib}\n[dependencies]\n${shape.deps}\n[features]\ndefault = []\n${shape.dev === "" ? "" : `[dev-dependencies]\n${shape.dev}\n`}`,
  }),
  "a/src/lib.rs": `${HEADER}${shape.use}pub fn f(raw: u32) -> u32 { let r = (&raw, 1u32); *r.0 }\n`,
  "b/Cargo.toml": packageToml({ name: "b", rest: "[features]\nbar = []\n" }),
  "b/src/lib.rs": `${HEADER}pub fn g(x: u32) -> u32 { x }\n`,
});

const flag = [false, true] as const;

const firstRefusal = (i: {
  readonly dep: boolean;
  readonly defaults: boolean;
  readonly own: boolean;
  readonly path: boolean;
  readonly type: boolean;
}) => {
  if (!i.own) return ["CRATE_FEATURE_REJECTED", "default"];
  if (!i.type) return ["CRATE_INVALID_CARGO_TOML", undefined];
  if (!i.dep) return ["CRATE_DEPENDENCY_REJECTED", "libm"];
  if (!i.defaults) return ["CRATE_FEATURE_REJECTED", "libm/default"];
  return i.path ? undefined : ["CRATE_FEATURE_REJECTED", "b/bar"];
};

const SHAPES: ReadonlyArray<Partial<Shape> & { readonly pass: boolean }> = [
  { pass: true },
  { lib: '["lib"]', pass: true },
  { lib: '["lib", "cdylib"]', pass: true },
  { lib: '["cdylib"]', pass: false },
  { lib: "[]", pass: false },
  { lib: '["rlib", "dylib"]', pass: false },
  { lib: '["rlib", "cdylib", "staticlib"]', pass: false },
  { lib: '["rlib", "proc-macro"]', pass: false },
  { lib: '["bin"]', pass: false },
  { deps: 'libm = "=0.2.15"', pass: false },
  { deps: 'libm = "0.2.16"', pass: false },
  { deps: BARE_LIBM, pass: false },
  { deps: PINNED_LIBM, pass: true },
  { deps: 'libm = { version = "=0.2.16" }', pass: false },
  { deps: "libm = { workspace = true }", shared: PINNED_LIBM, pass: true },
  { deps: "libm = { workspace = true }", shared: BARE_LIBM, pass: false },
  {
    deps: "libm = { workspace = true, default-features = false }",
    shared: BARE_LIBM,
    pass: false,
  },
  {
    deps: 'libm = { version = "=0.2.16", default-features = false, features = ["bar"] }',
    pass: false,
  },
  { deps: 'b = { path = "../b", features = ["baz"] }', pass: false },
  { deps: 'b = { path = "../b", features = ["Bar"] }', pass: false },
  { deps: 'b = { path = "../b", features = "bar" }', pass: false },
  { deps: 'b = { path = "../b", features = [] }', pass: true },
  { deps: 'b = { workspace = true, features = ["bar"] }', pass: true },
  { deps: 'b = { workspace = true, features = ["baz"] }', pass: false },
  {
    deps: "b = { workspace = true }",
    shared: 'b = { path = "b", features = ["bar"] }',
    pass: true,
  },
  {
    deps: "b = { workspace = true }",
    shared: 'b = { path = "b", features = ["baz"] }',
    pass: false,
  },
  {
    deps: 'libm = { workspace = true, features = ["bar"] }',
    shared: PINNED_LIBM,
    pass: false,
  },
  { deps: "", dev: PINNED_LIBM, pass: true },
  { dev: PINNED_LIBM, pass: true },
  { deps: "", dev: BARE_LIBM, pass: false },
  { deps: "", dev: 'libm = "=0.2.15"', pass: false },
  { dev: 'proptest = "1"', pass: false },
  {
    dev: 'proptest = { version = "=1.5.0", default-features = false }',
    pass: false,
  },
  { dev: 'x = { git = "https://example.com/x" }', pass: false },
  { deps: "", dev: 'b = { path = "../b", features = ["bar"] }', pass: true },
  { deps: "", dev: 'b = { path = "../b", features = ["baz"] }', pass: false },
  { deps: "", dev: 'b = { path = "../missing" }', pass: false },
  { deps: PINNED_LIBM, use: "use{libm::sqrt};\n", pass: true },
  { deps: "", dev: PINNED_LIBM, use: "use libm::sqrt;\n", pass: false },
  { deps: "", dev: PINNED_LIBM, use: "use{libm::sqrt};\n", pass: false },
  { deps: "", dev: PINNED_LIBM, use: "use::libm::sqrt;\n", pass: false },
  {
    deps: "",
    dev: PINNED_LIBM,
    use: "mod a { mod libm {} }\nuse libm::sqrt;\n",
    pass: false,
  },
  {
    deps: "",
    dev: PINNED_LIBM,
    use: "pub fn g(x: f64) { libm::sqrt(x); }\n",
    pass: false,
  },
  {
    deps: "",
    dev: PINNED_LIBM,
    use: "pub fn g(a: u8) { a > ::libm::X; }\n",
    pass: false,
  },
  { deps: "", dev: PINNED_LIBM, use: "extern crate libm;\n", pass: false },
];

const LISTED = ["production", "dev", "both", "none"] as const;

const refuses = (code: string, listed: (typeof LISTED)[number]) =>
  validateCrateRustSource({
    src: `${HEADER}${code}\n`,
    isCrateRoot: true,
    allowedExternCrates:
      listed === "production" || listed === "both" ? ["libm"] : [],
    devOnlyCrates: listed === "dev" ? ["libm"] : [],
    excludeCfgTest: true,
  }) !== undefined;

const ROOTS = [
  "use @::sqrt;",
  "use{@::sqrt};",
  "use {{@::sqrt}};",
  "use {core::fmt, {@::sqrt}};",
  "use @ as m;",
  "pub use @::*;",
  "fn g() { @::sqrt(1.0); }",
  "fn g() { return @::sqrt(1.0); }",
  "fn g() ->@::F { loop {} }",
  "fn g<'a>(x: &'a @::F) {}",
  "fn g(x: Option<@::F>) {}",
  "fn g() { <u8 as @::F>::f(); }",
  "fn g() { m!(@::sqrt(1.0)); }",
  "#[x(@::a)]\nfn g() {}",
] as const;

const MODULES = [
  { text: "", declares: false },
  { text: "mod libm {}\n", declares: true },
  { text: "mod r#libm {}\n", declares: true },
  { text: "pub mod r#libm;\n", declares: true },
  { text: "mod /* gap */ r#libm /* gap */ {}\n", declares: true },
  { text: "mod a { mod libm {} }\n", declares: true },
  { text: "#[cfg(test)]\nmod libm {}\n", declares: false },
  { text: "const _: &str = stringify!(mod r#libm {});\n", declares: false },
  { text: "core::m! { mod libm {} }\n", declares: false },
  { text: "#[x(mod libm {})]\nfn h() {}\n", declares: false },
  { text: '#[doc = "mod libm {}"]\nfn h() {}\n', declares: false },
] as const;

const DECOYS = [
  { text: "", expands: false },
  { text: "const _: &str = stringify!(mod r#part;);\n", expands: false },
  { text: "fn d() { core::m!(mod part;); }\n", expands: false },
  { text: '#[doc = "mod r#part;"]\nfn d() {}\n', expands: false },
  {
    text: "#[doc = stringify!(mod r#part;)]\npub fn d() {}\n",
    expands: false,
  },
  {
    text: "/// text\n#[doc = concat!(stringify!(mod part;))]\npub fn d() {}\n",
    expands: false,
  },
  { text: "core::m! { mod r#part; }\n", expands: true },
  { text: "#[my_attr(mod part;)]\npub fn d() {}\n", expands: true },
  {
    text: "#[my_attr(stringify!(mod part;))]\npub fn d() {}\n",
    expands: true,
  },
  {
    text: "#[doc = stringify!(mod part;)]\n#[my::attr(mod part;)]\nfn d() {}\n",
    expands: true,
  },
  { text: "core::m!(pub mod part;);\n", expands: true },
  { text: "#[x(mod r#part;)]\nfn d() {}\n", expands: true },
] as const;

const SHELLS = [
  { shell: "fn g() { @; }", opaque: false },
  { shell: "fn g() { if !(@) {} }", opaque: false },
  { shell: "#[cfg(test)]\nmod tests { fn g() { @; } }", opaque: false },
  { shell: 'fn g() { let s = "@"; }', opaque: false },
  { shell: "fn g() {} /* @ */", opaque: false },
  { shell: "fn g() { m!(@); }", opaque: true },
  { shell: "fn g() { core::m![1, { @ }]; }", opaque: true },
  { shell: "#[x(@)]\nfn g() {}", opaque: true },
] as const;

const MENTIONS = [
  "libm",
  "crate::libm::f()",
  "self::a::libm::f()",
  "x.libm::<u8>()",
  "libm::<u8>()",
] as const;

const REFUSED_ENTRIES = [
  { allowedNoStdDeps: [{ name: "libm", exactVersion: "0.2.16" }] },
  { allowedNoStdDeps: [{ name: "Libm", exactVersion: "=0.2.16" }] },
  { allowedNoStdDeps: ["libm"] },
  { allowedFeatures: ["dep:x"] },
  { allowedFeatures: ["libm/arch"] },
  { allowedFeatures: "bar" },
  { allowedCrateTypes: ["dylib"] },
  { allowedCrateTypes: ["staticlib"] },
  { allowedCrateTypes: ["bin"] },
];

const REFUSED_FLAGS = [
  ["--allow-dep", "libm"],
  ["--allow-dep", "libm@0.2.16"],
  ["--allow-dep", "libm@=0.2"],
  ["--allow-dep", "libm@=0.2.16@=0.2.16"],
  ["--allow-dep", "libm@=0.2.15"],
  ["--allow-feature", "dep:x"],
  ["--allow-feature", "libm/arch"],
  ["--allow-crate-type", "dylib"],
] as const;

const DUP_CONFIGS = {
  unique: '{"version":1,"realize":{"crates":[{"path":"a"}]}}',
  realizeLast:
    '{"version":1,"realize":{"crates":[{"path":"a"}]},"realize":{"crates":[]}}',
  realizeFirst:
    '{"version":1,"realize":{"crates":[]},"realize":{"crates":[{"path":"a"}]}}',
  realizeEscaped:
    '{"version":1,"realize":{"crates":[{"path":"a"}]},"real\\u0069ze":{"crates":[]}}',
  cratesLast: '{"version":1,"realize":{"crates":[{"path":"a"}],"crates":[]}}',
  cratesFirst: '{"version":1,"realize":{"crates":[],"crates":[{"path":"a"}]}}',
} as const;

const pins = Arbitrary.array(
  Arbitrary.schema(
    Schema.Struct({
      name: Schema.Literals(["libm", "bitflags", "fixed"]),
      patch: Schema.Literals([0, 1]),
    })
  ),
  { maxLength: 5 }
);

it.effect(
  "refuses malformed or conflicting allowlist input before auditing",
  () =>
    Effect.gen(function* () {
      const configs = yield* exhaustive({
        axes: { entry: REFUSED_ENTRIES },
        prop: ({ entry }) =>
          Effect.sync(() => {
            const text = JSON.stringify({
              version: 1,
              realize: { crates: [{ path: "a", ...entry }] },
            });
            assert.isTrue(Result.isFailure(decodeProofseamConfig(text)), text);
          }),
      });
      assert.strictEqual(configs._tag, "Passed", JSON.stringify(configs));
      const config = JSON.stringify({
        version: 1,
        realize: { crates: [{ path: "a", ...FULL }] },
      });
      const flags = yield* withReusableFixture({
        prefix: "proofseam-fixture-",
        baseFiles: { ...files(SHAPE), "proofseam.json": config },
        use: ({ root }) =>
          exhaustive({
            axes: { args: REFUSED_FLAGS },
            prop: ({ args }) =>
              Effect.gen(function* () {
                const error = yield* Effect.flip(
                  runCli(["audit", "--cwd", root, ...args])
                );
                assert.strictEqual(error.code, "usage", error.message);
              }),
          }),
      });
      assert.strictEqual(flags._tag, "Passed", JSON.stringify(flags));
    }),
  60_000
);

it.effect(
  "refuses duplicate config keys in decodeProofseamConfig and realize audit and verify",
  () =>
    withReusableFixture({
      prefix: "proofseam-fixture-",
      baseFiles: { ...files(SHAPE), "req.json": "{}" },
      use: (fixture) =>
        Effect.gen(function* () {
          const verdict = yield* exhaustive({
            axes: {
              command: ["decode", "audit", "verify"] as const,
              name: [
                "unique",
                "realizeLast",
                "realizeFirst",
                "realizeEscaped",
                "cratesLast",
                "cratesFirst",
              ] as const,
            },
            prop: ({ command, name }) => {
              const raw = DUP_CONFIGS[name];
              if (command === "decode")
                return Effect.sync(() => {
                  const dec = decodeProofseamConfig(raw);
                  if (name === "unique")
                    assert.isTrue(Result.isSuccess(dec), name);
                  else {
                    assert.isTrue(Result.isFailure(dec), name);
                    if (Result.isFailure(dec)) {
                      assert.match(dec.failure.message, /duplicate/iu);
                      assert.include(
                        dec.failure.message,
                        Str.startsWith("realize")(name) ? "realize" : "crates"
                      );
                    }
                  }
                });
              fixture.writeFile("proofseam.json", raw);
              return Effect.gen(function* () {
                const args =
                  command === "audit"
                    ? ["audit", "--cwd", fixture.root]
                    : [
                        "verify",
                        fixture.root,
                        "--request",
                        "req.json",
                        "--cwd",
                        fixture.root,
                      ];
                if (name === "unique") {
                  if (command === "audit") {
                    const ok = yield* runCli(args);
                    assert.strictEqual(ok.exitCode, 0, ok.output);
                    assert.strictEqual(
                      ok.audit?.crates[0]?.verdict,
                      "rejected"
                    );
                  } else {
                    const ran = yield* runCli(args);
                    assert.strictEqual(ran.verify?.outcome._tag, "Rejected");
                  }
                  return;
                }
                const error = yield* Effect.flip(runCli(args));
                assert.strictEqual(error.code, "config", error.message);
                assert.match(error.message, /duplicate/iu);
                assert.include(
                  error.message,
                  Str.startsWith("realize")(name) ? "realize" : "crates"
                );
              });
            },
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        }),
    }),
  60_000
);

it.effect(
  "keeps malformed, undeclared, and unsupported manifest shapes refused under a full allowlist",
  () =>
    withReusableFixture({
      prefix: "proofseam-fixture-",
      baseFiles: files(SHAPE),
      use: (fixture) =>
        Effect.gen(function* () {
          for (const { pass, ...shape } of SHAPES) {
            for (const [rel, text] of Rec.toEntries(
              files({ ...SHAPE, ...shape })
            ))
              fixture.writeFile(rel, text);
            const verdict = yield* exhaustive({
              axes: { excludeCfgTest: flag },
              prop: ({ excludeCfgTest }) =>
                Effect.gen(function* () {
                  const report = yield* auditRustCrate({
                    cwd: fixture.root,
                    crateDir: "a",
                    trimWorkspace: true,
                    excludeCfgTest,
                    allowlist: {
                      ...FULL,
                      allowedFeatures: ["bar", "baz", "default"],
                    },
                  });
                  assert.strictEqual(
                    report.verdict,
                    pass && (excludeCfgTest || shape.dev === undefined)
                      ? "pass"
                      : "rejected",
                    JSON.stringify([shape, excludeCfgTest, report.issues])
                  );
                }),
            });
            assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          }
        }),
    }),
  60_000
);

it.effect(
  "accepts names that only look like a dev crate, except where macros could turn them into paths",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          at: SHELLS,
          mention: MENTIONS,
          bound: ["", "fn h() -> impl X + use<> {}\n"] as const,
          listed: LISTED,
        },
        prop: ({ at, mention, bound, listed }) =>
          Effect.sync(() => {
            const code = `${bound}${Str.replaceAll("@", mention)(at.shell)}`;
            assert.strictEqual(
              refuses(code, listed),
              at.opaque && listed === "dev",
              JSON.stringify([code, listed])
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  60_000
);

it.effect(
  "refuses every spelling of a path into a crate that production code does not depend on",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          root: ROOTS,
          lead: ["", "::"] as const,
          raw: ["", "r#"] as const,
          gap: ["", " ", "/* gap */"] as const,
          module: MODULES,
          listed: LISTED,
        },
        prop: ({ root, lead, raw, gap, module, listed }) =>
          Effect.sync(() => {
            const path = `${gap}${lead}${gap}${raw}libm${gap}`;
            const code = `${module.text}${Str.replaceAll("@", path)(root)}`;
            const imported = Str.includes("use")(root) && !module.declares;
            assert.strictEqual(
              refuses(code, listed),
              listed === "dev" ||
                (listed === "none" && (lead === "::" || imported)),
              JSON.stringify([code, listed])
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  60_000
);

it.effect(
  "refuses each unlisted dependency, feature, and crate type and records what was allowed",
  () =>
    withReusableFixture({
      prefix: "proofseam-fixture-",
      baseFiles: files({
        ...SHAPE,
        deps: `${BARE_LIBM}\nb = { path = "../b", features = ["bar"] }`,
      }),
      use: (fixture) =>
        Effect.gen(function* () {
          const digests = new Map<string, string>();
          const verdict = yield* exhaustive({
            axes: {
              dep: flag,
              defaults: flag,
              own: flag,
              path: flag,
              type: flag,
              via: ["flags", "config", "both"] as const,
            },
            prop: (c) => {
              const allowlist: CrateAllowlist = {
                allowedNoStdDeps: c.dep ? [LIBM] : [],
                allowedFeatures: [
                  ...(c.path ? ["bar"] : []),
                  ...(c.own ? ["default"] : []),
                  ...(c.defaults ? ["libm/default"] : []),
                ],
                allowedCrateTypes: c.type ? ["cdylib"] : [],
              };
              const flags = [
                ...(c.dep ? ["--allow-dep", "libm@=0.2.16"] : []),
                ...Arr.flatMap(allowlist.allowedFeatures, (f) => [
                  "--allow-feature",
                  f,
                ]),
                ...(c.type ? ["--allow-crate-type", "cdylib"] : []),
              ];
              const config = JSON.stringify({
                version: 1,
                mode: "gate",
                realize: {
                  crates: [
                    {
                      path: "a",
                      trimWorkspace: true,
                      ...(c.via === "flags" ? {} : allowlist),
                    },
                  ],
                },
              });
              fixture.writeFile("proofseam.json", config);
              return Effect.gen(function* () {
                const result = yield* runCli([
                  "audit",
                  "--cwd",
                  fixture.root,
                  ...(c.via === "config" ? [] : flags),
                ]);
                const report = result.audit?.crates[0];
                assert.deepStrictEqual(report?.options.allowlist, allowlist);
                const key = JSON.stringify(allowlist);
                const digest = report?.allowlistDigest ?? "";
                assert.strictEqual(digests.get(key) ?? digest, digest);
                digests.set(key, digest);
                assert.include(result.output, digest);
                const refusal = firstRefusal(c);
                assert.strictEqual(result.exitCode, refusal ? 2 : 0);
                assert.strictEqual(
                  report?.verdict,
                  refusal ? "rejected" : "pass"
                );
                const hit = Arr.findFirst(
                  report?.diagnostics ?? [],
                  (d) => d.severity === "error"
                );
                assert.deepStrictEqual(
                  hit._tag === "Some"
                    ? [hit.value.code, hit.value.symbol]
                    : undefined,
                  refusal
                );
              });
            },
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          assert.strictEqual(new Set(digests.values()).size, 32);
        }),
    }),
  60_000
);

it.effect(
  "checks a module file whenever production code declares it, with or without r#",
  () =>
    withReusableFixture({
      prefix: "proofseam-fixture-",
      baseFiles: files(SHAPE),
      use: (fixture) =>
        Effect.gen(function* () {
          const names = ["part", "r#part"] as const;
          const layouts = ["part.rs", "part/mod.rs", "part/inner.rs"] as const;
          for (const layout of layouts) {
            fixture.removePath("a/src/part.rs");
            fixture.removePath("a/src/part");
            const verdict = yield* exhaustive({
              axes: {
                production: ["", ...names] as const,
                test: ["", ...names] as const,
                safe: flag,
                decoy: DECOYS,
              },
              prop: ({ production, test, safe, decoy }) => {
                const use = `${decoy.text}${production === "" ? "" : `#[cfg(not(test))]\npub mod ${production}${layout === "part/inner.rs" ? " { pub mod inner; }" : ";"}\n`}${test === "" ? "" : `#[cfg(test)]\nmod ${test};\n`}`;
                fixture.writeFile(
                  "a/src/lib.rs",
                  `${HEADER}${use}pub fn f(raw: u32) -> u32 { let r = (&raw, 1u32); *r.0 }\n`
                );
                fixture.writeFile(
                  `a/src/${layout}`,
                  safe ? "pub fn h() {}\n" : "pub fn h() { unsafe {} }\n"
                );
                return Effect.gen(function* () {
                  const report = yield* auditRustCrate({
                    cwd: fixture.root,
                    crateDir: "a",
                    trimWorkspace: true,
                    excludeCfgTest: true,
                    allowlist: FULL,
                  });
                  const clash =
                    test !== "" && (production !== "" || decoy.expands);
                  const testOnly = production === "" && test !== "";
                  assert.strictEqual(
                    report.verdict,
                    clash || !(safe || testOnly) ? "rejected" : "pass",
                    JSON.stringify([use, layout, report.issues])
                  );
                });
              },
            });
            assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          }
        }),
    }),
  60_000
);

it.prop(
  "merges allowlists as an order-free union that never picks between two pins",
  [pins, pins],
  ([left, right]) => {
    const list = (xs: typeof left) => ({
      allowedNoStdDeps: Arr.map(xs, (x) =>
        Schema.decodeSync(AllowedNoStdDep)({
          name: x.name,
          exactVersion: `=1.0.${String(x.patch)}`,
        })
      ),
    });
    const rows = Arr.dedupe(
      Arr.map([...left, ...right], (x) => `${x.name}@=1.0.${String(x.patch)}`)
    );
    const clash =
      new Set(Arr.map([...left, ...right], (x) => x.name)).size !== rows.length;
    const expected = clash
      ? "conflict"
      : Result.getOrElse(
          Result.all(
            Arr.map(Arr.sort(rows, Order.String), parseAllowedDepFlag)
          ),
          () => "unparsed"
        );
    for (const lists of [
      [list(left), list(right)],
      [list(right), list(left)],
    ])
      assert.deepStrictEqual(
        Result.match(mergeCrateAllowlists(lists), {
          onFailure: () => "conflict" as const,
          onSuccess: (merged) => [...merged.allowedNoStdDeps],
        }),
        expected
      );
  },
  30_000
);
