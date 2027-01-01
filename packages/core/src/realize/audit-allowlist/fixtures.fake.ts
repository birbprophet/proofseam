import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import {
  type CrateAllowlist,
  validateCrateRustSource,
} from "@proofseam/core/realize";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Str from "effect/String";

import { HEADER, packageToml } from "../crate-fixture.fake.ts";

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

export const withReusableFixture = <A, E, R>(i: {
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

export const LIBM = { name: "libm", exactVersion: "=0.2.16" };

export const FULL: CrateAllowlist = {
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

export const BARE_LIBM = 'libm = "=0.2.16"';

const PINNED_LIBM = 'libm = { version = "=0.2.16", default-features = false }';

export const SHAPE: Shape = {
  lib: '["rlib", "cdylib"]',
  deps: 'libm = { version = "=0.2.16", default-features = false }\nb = { path = "../b", features = ["bar"] }',
  shared: 'b = { path = "b" }',
  dev: "",
  use: "",
};

export const files = (shape: Shape) => ({
  "Cargo.toml": `[workspace]\nmembers = ["a", "b"]\nresolver = "3"\n[workspace.dependencies]\n${shape.shared}\n`,
  "a/Cargo.toml": packageToml({
    name: "a",
    rest: `[lib]\ncrate-type = ${shape.lib}\n[dependencies]\n${shape.deps}\n[features]\ndefault = []\n${shape.dev === "" ? "" : `[dev-dependencies]\n${shape.dev}\n`}`,
  }),
  "a/src/lib.rs": `${HEADER}${shape.use}pub fn f(raw: u32) -> u32 { let r = (&raw, 1u32); *r.0 }\n`,
  "b/Cargo.toml": packageToml({ name: "b", rest: "[features]\nbar = []\n" }),
  "b/src/lib.rs": `${HEADER}pub fn g(x: u32) -> u32 { x }\n`,
});

export const flag = [false, true] as const;

export const firstRefusal = (i: {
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

export const SHAPES: ReadonlyArray<
  Partial<Shape> & { readonly pass: boolean }
> = [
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

export const LISTED = ["production", "dev", "both", "none"] as const;

const refuses = (code: string, listed: (typeof LISTED)[number]) =>
  validateCrateRustSource({
    src: `${HEADER}${code}\n`,
    isCrateRoot: true,
    allowedExternCrates:
      listed === "production" || listed === "both" ? ["libm"] : [],
    devOnlyCrates: listed === "dev" ? ["libm"] : [],
    excludeCfgTest: true,
  }) !== undefined;

export const ROOTS = [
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

export const MODULES = [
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

export const DECOYS = [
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

export const SHELLS = [
  { shell: "fn g() { @; }", opaque: false },
  { shell: "fn g() { if !(@) {} }", opaque: false },
  { shell: "#[cfg(test)]\nmod tests { fn g() { @; } }", opaque: false },
  { shell: 'fn g() { let s = "@"; }', opaque: false },
  { shell: "fn g() {} /* @ */", opaque: false },
  { shell: "fn g() { m!(@); }", opaque: true },
  { shell: "fn g() { core::m![1, { @ }]; }", opaque: true },
  { shell: "#[x(@)]\nfn g() {}", opaque: true },
] as const;

export const MENTIONS = [
  "libm",
  "crate::libm::f()",
  "self::a::libm::f()",
  "x.libm::<u8>()",
  "libm::<u8>()",
] as const;

export const REFUSED_ENTRIES = [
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

export const REFUSED_FLAGS = [
  ["--allow-dep", "libm"],
  ["--allow-dep", "libm@0.2.16"],
  ["--allow-dep", "libm@=0.2"],
  ["--allow-dep", "libm@=0.2.16@=0.2.16"],
  ["--allow-dep", "libm@=0.2.15"],
  ["--allow-feature", "dep:x"],
  ["--allow-feature", "libm/arch"],
  ["--allow-crate-type", "dylib"],
] as const;

export const DUP_CONFIGS = {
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

export const auditAllowlistOps = { refuses };
