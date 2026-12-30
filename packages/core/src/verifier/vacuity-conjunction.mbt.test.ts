import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import {
  drawTapeRuns,
  replayTapeRuns,
  type Tape,
} from "../tape-replay.fake.ts";
import { probeTheorems } from "./driver-probe.fake.ts";

const compound = (t: Tape) => {
  const n = t.int(0, 12);
  const kind = t.int(0, 2);
  const last = kind === 2 ? n + 1 : n;
  let statement =
    kind === 0
      ? "True"
      : `(∀ x : Nat, x = ${String(n)} → x = ${String(last)} → True)`;
  let proof = kind === 0 ? "trivial" : "(fun _ _ _ => trivial)";
  let branch = "";
  const depth = t.int(1, 7);
  for (let i = 0; i < depth; i += 1) {
    const op = t.pick(["∧", "∨", "↔", "∃"]) ?? "∧";
    if (op === "∃") {
      branch = `E${branch}`;
      statement = `(∃ _ : Nat, ${statement})`;
      proof = `⟨0, ${proof}⟩`;
      continue;
    }
    const left = t.int(0, 1) === 1;
    branch = `${left ? "L" : "R"}${branch}`;
    const a = left ? proof : "trivial";
    const b = left ? "trivial" : proof;
    statement = left
      ? `(${statement} ${op} True)`
      : `(True ${op} ${statement})`;
    if (op === "∧") proof = `⟨${a}, ${b}⟩`;
    else if (op === "↔") proof = `⟨fun _ => ${b}, fun _ => ${a}⟩`;
    else proof = left ? `(Or.inl ${proof})` : `(Or.inr ${proof})`;
  }
  const equalities = n === last ? "2:unwitnessed" : "2:vacuous";
  const expected = kind === 0 ? "0:unconditioned" : equalities;
  return { n, statement, proof, expected, branch };
};

it.live(
  "classifies nested conclusions by the satisfiability of their local equalities",
  () =>
    Effect.gen(function* () {
      const drawn = drawTapeRuns({ seed: 0x161, runs: 96, gen: compound });
      const source = Arr.join(
        Arr.map(
          drawn,
          ({ value }, i) =>
            `theorem nested${String(i)} : ${value.statement} := ${value.proof}\ndef narrowed${String(i)} (x : Nat) : Prop := ${String(value.n)} < x → x + 1 > x\ntheorem named${String(i)} (x : Nat) (hx : x = ${String(value.n)}) : x = ${String(value.n)} ∧ narrowed${String(i)} x := ⟨hx, fun _ => Nat.lt_succ_self x⟩`
        ),
        "\n"
      );
      const output = yield* probeTheorems("vacuity")(source);
      const rows = Str.split("\n")(output);
      yield* replayTapeRuns({
        drawn,
        gen: compound,
        prop: ({ statement, expected, branch }, i) =>
          Effect.sync(() => {
            assert.include(
              rows,
              `n:VAC:nested${String(i)}:${expected}`,
              statement
            );
            assert.include(
              rows,
              `n:VAC:named${String(i)}:1:unwitnessed`,
              statement
            );
            if (expected === "2:vacuous")
              assert.include(
                rows,
                `n:PART:nested${String(i)}:${branch}`,
                statement
              );
          }),
      });
    }),
  120_000
);
