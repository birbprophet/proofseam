import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import {
  assertValidVerdict,
  checkImport,
  RS_FILE,
} from "../zero-magic-harness.fake.ts";
import { prepareRust, TIMEOUT, zmcOps } from "./shared.fake.ts";

const { lines, runGate } = zmcOps;

export const registerFuzzAndBudgetTests = () => {
  it.effect(
    "fuzzes randomized TS and Rust arithmetic formulas against a sound reference oracle",
    () =>
      Effect.gen(function* () {
        yield* prepareRust;
        const trivialSet = new Set(["0", "1", "2", "-1"]);
        const nums = [
          "0",
          "1",
          "2",
          "-1",
          "3",
          "6",
          "10",
          "30",
          "100",
          "10000",
          "10_000",
          "0x2710",
          "1e6",
          "0.05",
          "-5",
        ] as const;
        const ops = ["+", "-", "*"] as const;
        const runs = 300;
        let sawAccepted = 0;
        const checkedLanguages = new Set<string>();
        const completedCells = new Set<string>();
        const expectedByMode = new Map<string, number>();
        const completedByMode = new Map<string, number>();
        let expectedSkippedHexFloat = 0;
        let completedSkippedHexFloat = 0;
        let sawRejected = 0;

        const verdict = yield* checkTape({
          seed: 0x289_0001,
          runs,
          gen: (t) => ({
            lang: t.pick(["ts", "rust"] as const) ?? "ts",
            mode:
              t.pick(["literal", "fold", "alias", "governed"] as const) ??
              "literal",
            n1: t.pick(nums) ?? "1",
            n2: t.pick(nums) ?? "2",
            op: t.pick(ops) ?? "*",
          }),
          prop: ({ lang, mode, n1, n2, op }) =>
            Effect.sync(() => {
              const modeKey = `${lang}:${mode}`;
              const hasFloat =
                Str.includes(".")(n1) ||
                Str.includes("e")(n1) ||
                Str.includes(".")(n2) ||
                Str.includes("e")(n2);
              const expectedSkip =
                lang === "rust" &&
                hasFloat &&
                ((mode !== "governed" && Str.startsWith("0x")(n1)) ||
                  (mode === "fold" && Str.startsWith("0x")(n2)));
              if (expectedSkip) {
                expectedSkippedHexFloat += 1;
              } else {
                expectedByMode.set(
                  modeKey,
                  (expectedByMode.get(modeKey) ?? 0) + 1
                );
              }
              const isTriv = (s: string) => trivialSet.has(s);
              let source = "";
              let expectedPass = false;
              if (lang === "ts") {
                if (mode === "governed") {
                  source = `export const f = (x: number, config: { k: number }) => x ${op} config.k;\n`;
                  expectedPass = true;
                } else if (mode === "literal") {
                  source = `export const f = (x: number) => x ${op} (${n1});\n`;
                  expectedPass = isTriv(n1);
                } else if (mode === "fold") {
                  source = `export const f = (x: number) => x ${op} (${n1} ${op} ${n2});\n`;
                  expectedPass = false;
                } else {
                  source = `const K = ${n1};\nexport const f = (x: number) => x ${op} K;\n`;
                  expectedPass = isTriv(n1);
                }
                const res = runGate([{ path: "src/math/fuzz.ts", source }]);
                assertValidVerdict(res);
                assert.strictEqual(res.accepted, expectedPass, source);
                checkedLanguages.add(lang);
                completedCells.add(`${modeKey}:${String(expectedPass)}`);
                completedByMode.set(
                  modeKey,
                  (completedByMode.get(modeKey) ?? 0) + 1
                );
                if (expectedPass) sawAccepted += 1;
                else sawRejected += 1;
              } else {
                const isFloat =
                  Str.includes(".")(n1) ||
                  Str.includes("e")(n1) ||
                  Str.includes(".")(n2) ||
                  Str.includes("e")(n2);
                const ty = isFloat ? "f64" : "i64";
                const cast = (s: string) =>
                  isFloat &&
                  !Str.includes(".")(s) &&
                  !Str.includes("e")(s) &&
                  !Str.startsWith("0x")(s)
                    ? `${s}.0`
                    : s;
                const a1 = cast(n1);
                const a2 = cast(n2);
                const rsTriv = (s: string) =>
                  s === "0" ||
                  s === "1" ||
                  s === "2" ||
                  s === "-1" ||
                  s === "0.0" ||
                  s === "1.0" ||
                  s === "2.0" ||
                  s === "-1.0";
                const skipHexFloat =
                  isFloat &&
                  ((mode !== "governed" && Str.startsWith("0x")(a1)) ||
                    (mode === "fold" && Str.startsWith("0x")(a2)));
                if (skipHexFloat) {
                  completedSkippedHexFloat += 1;
                } else {
                  if (mode === "governed") {
                    source = `pub fn f(x: ${ty}, config: &Cfg) -> ${ty} { x ${op} config.k }\n`;
                    expectedPass = true;
                  } else if (mode === "literal") {
                    source = `pub fn f(x: ${ty}) -> ${ty} { x ${op} (${a1}) }\n`;
                    expectedPass = rsTriv(a1);
                  } else if (mode === "fold") {
                    source = `pub fn f(x: ${ty}) -> ${ty} { x ${op} (${a1} ${op} ${a2}) }\n`;
                    expectedPass = false;
                  } else {
                    source = `const K: ${ty} = ${a1};\npub fn f(x: ${ty}) -> ${ty} { x ${op} K }\n`;
                    expectedPass = rsTriv(a1);
                  }
                  const res = runGate([
                    { path: "programs/vault/math/fuzz.rs", source },
                  ]);
                  assertValidVerdict(res);
                  assert.strictEqual(res.accepted, expectedPass, source);
                  checkedLanguages.add(lang);
                  completedCells.add(`${modeKey}:${String(expectedPass)}`);
                  completedByMode.set(
                    modeKey,
                    (completedByMode.get(modeKey) ?? 0) + 1
                  );
                  if (expectedPass) sawAccepted += 1;
                  else sawRejected += 1;
                }
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.sameMembers([...checkedLanguages], ["ts", "rust"]);
        assert.sameMembers(
          [...completedCells],
          [
            "ts:governed:true",
            "ts:literal:true",
            "ts:literal:false",
            "ts:fold:false",
            "ts:alias:true",
            "ts:alias:false",
            "rust:governed:true",
            "rust:literal:true",
            "rust:literal:false",
            "rust:fold:false",
            "rust:alias:true",
            "rust:alias:false",
          ]
        );
        for (const modeKey of [
          "ts:governed",
          "ts:literal",
          "ts:fold",
          "ts:alias",
          "rust:governed",
          "rust:literal",
          "rust:fold",
          "rust:alias",
        ]) {
          const expected = expectedByMode.get(modeKey) ?? 0;
          assert.isAtLeast(expected, 15, modeKey);
          assert.strictEqual(
            completedByMode.get(modeKey) ?? 0,
            expected,
            modeKey
          );
        }
        assert.strictEqual(completedSkippedHexFloat, expectedSkippedHexFloat);
        assert.strictEqual(
          sawAccepted + sawRejected + completedSkippedHexFloat,
          runs
        );
        assert.isAtLeast(sawAccepted + sawRejected, 280);
        assert.isAbove(sawAccepted, 20);
        assert.isAbove(sawRejected, 100);
      }),
    TIMEOUT
  );

  it.effect(
    "imports without WASM and refuses Rust before either language",
    () =>
      Effect.gen(function* () {
        const verdict = yield* exhaustive({
          axes: {
            first: ["rs"] as const,
            second: ["rs", "ts"] as const,
          },
          prop: ({ first, second }) => checkImport([first, second]),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    TIMEOUT
  );

  it.effect(
    "bounds resolver work per lookup across globs and members",
    () =>
      Effect.gen(function* () {
        yield* prepareRust;
        const stepsPer = { glob: 3, member: 1 } as const;
        const sourceOf = (kind: "glob" | "member", count: number) =>
          kind === "glob"
            ? `${lines(count, (k) => `use anchor_lang::m${k}::*;`)}\nfn f(a: u64) -> u64 { a * FEE }`
            : `enum E { A }\nuse E::*;\n${lines(count, (k) => `impl S${k} { fn g() {} }`)}\nfn f(a: u64) -> u64 { a * identity!(fee) }`;
        const perLookup = yield* exhaustive({
          axes: {
            kind: ["glob", "member"] as const,
            count: [7_000, 21_000, 1, 50, 6_000, 11_000] as const,
          },
          prop: ({ kind, count }) =>
            Effect.sync(() => {
              const source = sourceOf(kind, count);
              const res = runGate([{ path: RS_FILE, source }]);
              assertValidVerdict(res);
              assert.strictEqual(
                res.accepted,
                count * stepsPer[kind] <= 20_000,
                `${kind} ${String(count)}`
              );
            }),
        });
        assert.strictEqual(perLookup._tag, "Passed", perLookup._tag);
      }),
    TIMEOUT
  );

  it.effect(
    "refuses names read after the resolver has spent its work for the file",
    () =>
      Effect.gen(function* () {
        yield* prepareRust;
        const uses = lines(50_000, (k) => `use crate::m${k}::*;`);
        const afterwards = yield* exhaustive({
          axes: { names: [200, 1] as const, macro: [false, true] as const },
          prop: ({ names, macro }) =>
            Effect.sync(() => {
              const reads = lines(names, (k) => `g(FEE${k});`);
              const read = macro ? "id!(b * ONE)" : "b * ONE";
              const head = `${uses}\nconst ONE: u64 = 1;\nfn f(b: u64) -> u64 { g(${read});\n`;
              const res = runGate([
                { path: RS_FILE, source: `${head}${reads}\n${read} }\n` },
              ]);
              assertValidVerdict(res);
              const refused = (name: string) =>
                Arr.map(
                  Arr.filter(res.violations, (v) => v.expression === name),
                  (v) => (v.span?.start ?? 0) > head.length
                );
              const expected = names === 1 ? [] : [true];
              assert.deepStrictEqual(refused("ONE"), expected);
              assert.deepStrictEqual(refused("b"), expected);
            }),
        });
        assert.strictEqual(
          afterwards._tag,
          "Passed",
          JSON.stringify(afterwards)
        );
      }),
    TIMEOUT
  );
};
