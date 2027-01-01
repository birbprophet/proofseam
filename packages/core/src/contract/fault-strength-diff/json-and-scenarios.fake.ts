import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Str from "effect/String";

import { checkTapeRuns } from "../../tape-replay.fake.ts";
import * as C from "../fault-strength-diff.ts";
import {
  codesOf,
  evaluateBoth,
  faultDiffOps,
  genWorld,
  toManifest,
} from "./fixtures.fake.ts";
import { STRUCTURAL_SCENARIOS } from "./scenarios-structural.fake.ts";
import { WEAKENING_SCENARIOS } from "./scenarios-weakening.fake.ts";

const { makeInput } = faultDiffOps;
const SCENARIOS = [...WEAKENING_SCENARIOS, ...STRUCTURAL_SCENARIOS];

const MALFORMED_JSON: ReadonlyArray<(valid: string) => string> = [
  () => "",
  () => "not json",
  (j) => `${j} trailing`,
  (j) =>
    Str.replace(
      '"schemaVersion":',
      '"schemaVersion":"fault-strength-diff/1","schemaVersion":'
    )(j),
  (j) => Str.replace("fault-strength-diff/1", "fault-strength-diff/999")(j),
  (j) => `{"extra":1,${Str.slice(1)(j)}`,
  (j) => `{"__proto__":{"polluted":true},${Str.slice(1)(j)}`,
  (j) => `{"constructor":{"polluted":true},${Str.slice(1)(j)}`,
  (j) => `{"prototype":{"polluted":true},${Str.slice(1)(j)}`,
  Str.replace('"replace":', '"killedBy":" \\t","replace":'),
  Str.replace('"replace":', '"killedBy":7,"replace":'),
];

export const registerJsonAndScenarios = (): void => {
  it.effect(
    "refuses malformed JSON, duplicate keys, excess properties, and prototype pollution",
    () =>
      checkTapeRuns({
        seed: 0x0285_1004,
        runs: MALFORMED_JSON.length * 2,
        concurrency: 1,
        gen: (t, run) => ({
          w: genWorld(t),
          corrupt: Arr.getUnsafe(MALFORMED_JSON, run % MALFORMED_JSON.length),
        }),
        prop: ({ w, corrupt }) =>
          Effect.sync(() => {
            const m = toManifest(w);
            const raw = JSON.stringify(makeInput(m, m));
            const v = C.evaluateFaultStrengthDiffJson(corrupt(raw));
            assert.isFalse(v.accepted);
            assert.deepStrictEqual(codesOf(v), ["invalid-input"]);
            for (const key of ["__proto__", "constructor", "prototype"]) {
              const nested = Str.replace(
                '"mbt":{',
                `"mbt":{"${key}":{"breaks":[]},`
              )(raw);
              const pv = C.evaluateFaultStrengthDiffJson(nested);
              assert.isFalse(pv.accepted);
              assert.deepStrictEqual(codesOf(pv), ["invalid-input"]);
              assert.isTrue(
                Str.includes("Disallowed prototype key")(
                  pv.findings[0]?.message ?? ""
                )
              );
            }
          }),
      }),
    30_000
  );

  it.effect(
    "fails closed on every weakening, removal, collapse, duplicate, and malformed fault scenario",
    () =>
      checkTapeRuns({
        seed: 0x0285_1002,
        runs: SCENARIOS.length * 4,
        concurrency: 1,
        gen: (t, run) => ({
          w: genWorld(t),
          scenario: Arr.getUnsafe(SCENARIOS, run % SCENARIOS.length),
        }),
        prop: ({ w, scenario }) =>
          Effect.sync(() => {
            const { input, expectedCodes, expectNegativeDelta } =
              scenario.build(w);
            const v = evaluateBoth(input);
            assert.isFalse(v.accepted, scenario.name);
            assert.deepStrictEqual(
              codesOf(v),
              Arr.sort([...expectedCodes], Order.String),
              scenario.name
            );
            if (expectNegativeDelta === true)
              assert.isTrue(
                Arr.every(v.findings, (f) => f.strengthDelta < 0),
                JSON.stringify({
                  scenario: scenario.name,
                  findings: v.findings,
                })
              );
          }),
      }),
    30_000
  );
};
