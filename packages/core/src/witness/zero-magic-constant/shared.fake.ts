import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import * as W from "../zero-magic-constant.ts";
import { assertValidVerdict, RS_FILE } from "../zero-magic-harness.fake.ts";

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
    const verdict = yield* exhaustive({
      axes: { item: cases, pad: [0, 2] as const },
      prop: ({ item, pad }) =>
        Effect.sync(() => {
          const { file, source, code } = item;
          const res = runGate(
            [{ path: file, source: `${Str.repeat(pad)("\n")}${source}\n` }],
            { ...singlePolicy([{ path: file, source }]), ...extra }
          );
          assertValidVerdict(res);
          assert.deepStrictEqual(
            codesOf(res),
            code === "accepted" ? [] : [code],
            `${source}: ${JSON.stringify(res.violations)}`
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
