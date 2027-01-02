import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import * as C from "../../contract/zero-magic-constant.ts";
import { exhaustive } from "../../exhaustive.fake.ts";
import { partitionControls } from "../../split-suite.fake.ts";
import * as W from "../zero-magic-constant.ts";
import { assertValidVerdict, RS_FILE } from "../zero-magic-harness.fake.ts";

const LIFECYCLE_SUITE =
  "@proofseam/core Zero-Magic-Constant Rust analyzer lifecycle MBT";
const GATE_SUITE = "@proofseam/core Zero-Magic-Constant Formula Gate MBT";

const DELEGATED = [
  `${GATE_SUITE} refuses inline require and dynamic import values without a binding`,
  `${GATE_SUITE} follows createRequire loaders and statically keyed promise settlement`,
  `${GATE_SUITE} inspects executable children of external loads`,
  `${GATE_SUITE} refuses imported constants under any name without governed provenance`,
  `${GATE_SUITE} refuses renamed, re-exported, and name-colliding Rust imports in value and const generic positions`,
  `${GATE_SUITE} refuses a governed value once its alias chain reaches the hop limit`,
  `${GATE_SUITE} keeps glob, generic, and call-only trust from vouching for external Rust values`,
  `${GATE_SUITE} refuses computed access to the node:module loader namespace`,
  `${GATE_SUITE} scopes blocks lexically and refuses exhausted, macro-made, and prelude-named Rust values`,
  `${GATE_SUITE} honors visible names, inner block imports, and macro path origins in Rust`,
  `${GATE_SUITE} bounds resolver work per lookup across globs and members`,
  `${GATE_SUITE} tracks node:module members through unrecognized properties`,
  `${GATE_SUITE} resolves crate paths and prelude names through every enclosing Rust scope`,
  `${GATE_SUITE} refuses names read after the resolver has spent its work for the file`,
  `${GATE_SUITE} refuses opaque array and nested destructuring of node:module`,
  `${GATE_SUITE} refuses opaque destructuring of loader namespaces at any depth`,
  `${GATE_SUITE} lets only glob-reachable modules rename a crate in a use path`,
  `${GATE_SUITE} searches glob-reachable modules completely, linearly, and up to the hop limit`,
  `${GATE_SUITE} charges every request and supplier pairing and adds up hops across globs`,
  `${LIFECYCLE_SUITE} refuses Rust while unavailable and recovers on demand`,
  `${GATE_SUITE} imports without WASM and refuses Rust before either language`,
  `${GATE_SUITE} resolves Rust names through module scopes, re-exports, and associated items`,
] as const;

const controls = partitionControls(DELEGATED);
type EffectArgs = Parameters<typeof controls.effect>;

const prefixed = (prefix: string) => ({
  effect: (...[name, ...rest]: EffectArgs): void => {
    controls.effect(`${prefix} ${name}`, ...rest);
  },
});

export const lifecycleIt = prefixed(LIFECYCLE_SUITE);
export const it = prefixed(GATE_SUITE);

export const TIMEOUT = 60_000;
const defaultPolicy = (
  mathPaths: readonly [string, ...Array<string>] = [
    "src/math/**",
    "programs/**/math/*.rs",
  ],
  extra: Partial<C.ZeroMagicConstantPolicy> = {}
): C.ZeroMagicConstantPolicy => ({
  mathPaths,
  ...extra,
});

export const singlePolicy = (
  files: ReadonlyArray<C.ZeroMagicConstantSource>
): C.ZeroMagicConstantPolicy => {
  const rust = Arr.some(files, (f) => Str.startsWith("programs/")(f.path));
  return defaultPolicy([rust ? "programs/**/math/*.rs" : "src/math/**"]);
};

const runGate = (
  files: ReadonlyArray<C.ZeroMagicConstantSource>,
  policy: C.ZeroMagicConstantPolicy = singlePolicy(files)
): C.ZeroMagicConstantVerdict =>
  W.evaluateZeroMagicConstantGate({
    schemaVersion: C.ZERO_MAGIC_CONSTANT_SCHEMA_VERSION,
    policy,
    files,
  });

const lines = (count: number, line: (k: string) => string) =>
  Arr.join(
    Arr.makeBy(count, (k) => line(String(k))),
    "\n"
  );

export const GOVERNED = [
  "@acme/governed",
  "crate::config",
  "src/config",
] as const;

export const codesOf = (
  verdict: C.ZeroMagicConstantVerdict
): ReadonlyArray<C.ZeroMagicConstantViolationCode> =>
  Arr.dedupe(Arr.map(verdict.violations, (v) => v.code));

export const TS_FILE = "src/math/case.ts";

interface Expectation {
  readonly file: typeof TS_FILE | typeof RS_FILE;
  readonly source: string;
  readonly code: C.ZeroMagicConstantViolationCode | "accepted";
}

const expecting =
  (file: Expectation["file"], code: Expectation["code"]) =>
  (source: string): Expectation => ({ file, code, source });

export const prepareRust = Effect.promise(() => W.prepareRustAnalyzer());

const checkExpectations = (
  cases: ReadonlyArray<Expectation>,
  extra: Partial<C.ZeroMagicConstantPolicy> = {
    governedConfigModules: GOVERNED,
  }
) =>
  Effect.gen(function* () {
    if (Arr.some(cases, ({ file }) => file === RS_FILE)) yield* prepareRust;
    const tsPolicy = { ...defaultPolicy(["src/math/**"]), ...extra };
    const rsPolicy = { ...defaultPolicy(["programs/**/math/*.rs"]), ...extra };
    const verdict = yield* exhaustive({
      axes: { item: cases, pad: [0, 2] as const },
      prop: ({ item, pad }) =>
        Effect.sync(() => {
          const { file, source, code } = item;
          const res = runGate(
            [
              {
                path: file,
                source: pad === 0 ? `${source}\n` : `\n\n${source}\n`,
              },
            ],
            file === RS_FILE ? rsPolicy : tsPolicy
          );
          assertValidVerdict(res);
          const actual = codesOf(res);
          const expected = code === "accepted" ? [] : [code];
          assert.deepStrictEqual(
            actual,
            expected,
            actual.length === expected.length && actual[0] === expected[0]
              ? undefined
              : `${source}: ${JSON.stringify(res.violations)}`
          );
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });

export const zmcOps = {
  checkExpectations,
  defaultPolicy,
  expecting,
  lines,
  runGate,
};
