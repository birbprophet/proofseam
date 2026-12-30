import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import {
  isForbiddenCrateAxiom,
  parseCrateAuditOutput,
  renderCrateAuditScript,
  STRICT_LEAN_FLAGS,
} from "@proofseam/core/realize";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import { exhaustive } from "../exhaustive.fake.ts";

const STANDARD_AXIOMS = ["propext", "Classical.choice", "Quot.sound"] as const;
const FORBIDDEN_AXIOMS = [
  "sorryAx",
  "Helper.sorryAx",
  "Aeneas.Sub.sorryAx",
  "custom_sorryAx",
  "Lean.ofReduceBool",
  "Lean.ofReduceNat",
  "Lean.trustCompiler",
  "Demo._native.decide",
  "_native",
] as const;

const FAULTS = [
  "ok",
  "exitNonZero",
  "timedOut",
  "stderr",
  "warning",
  "nulByte",
  "truncated",
  "missingAx",
  "extraLine",
  "repeatedAx",
  "wrongOrder",
  "wrongTheorem",
  "badAxiomToken",
  "dupAxiom",
  "emptyAxiom",
  "forbiddenAx",
  "unexpectedAx",
  "emptyPp",
  "badNorm",
] as const;
type Fault = (typeof FAULTS)[number];

const buildResult = (fault: Fault, nonce: string, thm: string, ax: string) => {
  const l0 = `THM:${nonce}:${thm}`;
  const l1 = `AX:${nonce}:${ax}`;
  const l2 = `PP:${nonce}:Nat`;
  const l3 = `NORM:${nonce}:C(Nat,[])`;
  const l4 = `DONE:${nonce}`;
  const lines = [l0, l1, l2, l3, l4] as const;
  const base = { code: 0, stdout: `${Arr.join(lines, "\n")}\n`, stderr: "" };
  const join = (xs: ReadonlyArray<string>) => `${Arr.join(xs, "\n")}\n`;
  switch (fault) {
    case "ok":
      return base;
    case "exitNonZero":
      return { ...base, code: 1 };
    case "timedOut":
      return { ...base, timedOut: true };
    case "stderr":
      return { ...base, stderr: "warning: unused variable\n" };
    case "warning":
      return {
        ...base,
        stdout: join([l0, l1, `PP:${nonce}:warning: unused variable`, l3, l4]),
      };
    case "nulByte":
      return { ...base, stdout: `${base.stdout}\0` };
    case "truncated":
      return { ...base, stdout: Arr.join(lines, "\n") };
    case "missingAx":
      return { ...base, stdout: join([l0, l2, l3, l4]) };
    case "extraLine":
      return { ...base, stdout: `${base.stdout}NOISE\n` };
    case "repeatedAx":
      return { ...base, stdout: join([l0, l1, l1, l2, l3, l4]) };
    case "wrongOrder":
      return { ...base, stdout: join([l1, l0, l2, l3, l4]) };
    case "wrongTheorem":
      return {
        ...base,
        stdout: join([`THM:${nonce}:Other.thm`, l1, l2, l3, l4]),
      };
    case "badAxiomToken":
      return {
        ...base,
        stdout: join([l0, `AX:${nonce}:propext bad`, l2, l3, l4]),
      };
    case "dupAxiom":
      return {
        ...base,
        stdout: join([l0, `AX:${nonce}:propext,propext`, l2, l3, l4]),
      };
    case "emptyAxiom":
      return {
        ...base,
        stdout: join([l0, `AX:${nonce}:propext,`, l2, l3, l4]),
      };
    case "forbiddenAx":
      return {
        ...base,
        stdout: join([l0, `AX:${nonce}:propext,Pkg.sorryAx`, l2, l3, l4]),
      };
    case "unexpectedAx":
      return {
        ...base,
        stdout: join([l0, `AX:${nonce}:propext,Demo.customAx`, l2, l3, l4]),
      };
    case "emptyPp":
      return { ...base, stdout: join([l0, l1, `PP:${nonce}:   `, l3, l4]) };
    case "badNorm":
      return { ...base, stdout: join([l0, l1, l2, `NORM:${nonce}:?`, l4]) };
  }
};

it.effect(
  "parseCrateAuditOutput fails closed on every missing, repeated, extra, warning, forbidden, or malformed axiom report",
  () =>
    Effect.gen(function* () {
      assert.deepStrictEqual(
        [...STRICT_LEAN_FLAGS],
        ["-DwarningAsError=true", "-DautoImplicit=false"]
      );
      const seen = new Set<Fault>();
      const verdict = yield* checkTape({
        seed: 0x6640_0004,
        runs: 240,
        gen: (t) => ({
          fault: t.pick(FAULTS) ?? "ok",
          nonce: `n${String(t.int(1, 999_999))}`,
          useAxioms: t.int(0, 1) === 1,
        }),
        prop: ({ fault, nonce, useAxioms }) =>
          Effect.sync(() => {
            seen.add(fault);
            const ax = useAxioms ? "propext,Quot.sound" : "";
            const got = parseCrateAuditOutput({
              nonce,
              theoremName: "Demo.equiv",
              allowedAxioms: STANDARD_AXIOMS,
              result: buildResult(fault, nonce, "Demo.equiv", ax),
            });
            assert.strictEqual(
              got._tag === "Ok",
              fault === "ok",
              `${fault}: ${JSON.stringify(got)}`
            );
            if (fault === "ok" && got._tag === "Ok") {
              assert.deepStrictEqual(
                [...got.value.axioms],
                useAxioms ? ["propext", "Quot.sound"] : []
              );
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], [...FAULTS]);
    })
);

it.effect(
  "isForbiddenCrateAxiom and renderCrateAuditScript refuse every sorryAx suffix and compiler-trusting axiom even if allowed",
  () =>
    Effect.gen(function* () {
      const stdSet = new Set<string>(STANDARD_AXIOMS);
      const verdict = yield* exhaustive({
        axes: {
          axiom: [...STANDARD_AXIOMS, ...FORBIDDEN_AXIOMS],
        },
        prop: ({ axiom }) =>
          Effect.sync(() => {
            const forbidden = !stdSet.has(axiom);
            assert.strictEqual(isForbiddenCrateAxiom(axiom), forbidden, axiom);
            if (forbidden) {
              const res = parseCrateAuditOutput({
                nonce: "abc123",
                theoremName: "Demo.equiv",
                allowedAxioms: [...STANDARD_AXIOMS, axiom],
                result: buildResult("ok", "abc123", "Demo.equiv", axiom),
              });
              assert.strictEqual(res._tag, "Err", axiom);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      const script = renderCrateAuditScript({
        nonce: "abc123",
        aeneasModuleName: "Demo",
        generatedModules: ["Demo"],
        crateNorm: "demo",
        proofModuleName: "Proof",
        theoremName: "Demo.equiv",
        allowedAxioms: STANDARD_AXIOMS,
      });
      assert.include(script, 's.endsWith "sorryAx"');
      assert.include(script, "Lean.ofReduceBool");
      assert.include(script, "Lean.trustCompiler");
    })
);
