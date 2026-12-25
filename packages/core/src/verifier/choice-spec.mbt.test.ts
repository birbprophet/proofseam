import { assert, it } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { runDriverBatch } from "./driver-batch.fake.ts";

const TIMEOUT = 120_000;
const PICK = "noncomputable def pick : Nat := Classical.choice ⟨0⟩\n";
const FACT = "theorem Main.ok : 1 = 1 := rfl\n";
const SPECS = `${PICK}def Safe (n : Nat) : Prop := pick = n
def Alias := Nat → Prop
noncomputable def Aliased : Alias := fun n => n = pick
def Carrier : Type := { n : Nat // n = pick }
noncomputable section
def climb : Nat → Nat | 0 => pick | n + 1 => climb n + 1
def halve (n : Nat) : Nat := if h : n = 0 then pick else halve (n / 2)
termination_by n
decreasing_by omega
def outer (n : Nat) : Nat := go n where go : Nat → Nat | 0 => pick | n + 1 => go n
mutual
def even : Nat → Nat | 0 => pick | n + 1 => odd n
def odd : Nat → Nat | 0 => 1 | n + 1 => even n
end
end
def bump (n : Nat) : Nat := n + 1
@[simp] theorem bump_eq (n : Nat) : bump n = n + 1 := rfl
@[simp] theorem safe_iff (n : Nat) : Safe n ↔ pick = n := Iff.rfl
`;
const SPEC_NAMES = [
  "Aliased",
  "Carrier",
  "Safe",
  "climb",
  "even",
  "halve",
  "odd",
  "outer",
  "pick",
] as const;
const HOSTILE = {
  hypothesis: `${PICK}def ghost (n : Nat) (_h : n = pick) : Nat := n\n`,
  inline: `${PICK}@[inline] def ghost (n : Nat) (_h : n = pick) : Nat := n\n`,
  abbreviation: `${PICK}abbrev ghost (n : Nat) (_h : n = pick) : Nat := n\n`,
  recursive: `${PICK}def ghost (h : 1 = pick) : Nat → Nat | 0 => 1 | n + 1 => ghost h n + 1\n`,
  indirect: `${PICK}def Safe (n : Nat) : Prop := pick = n\ndef ghost (n : Nat) (_h : Safe n) : Nat := n\n`,
  undetermined: `${PICK}def Alias := Nat → Prop\ndef ghost : Alias := fun n => n = pick\n`,
  moduleSystem: `module\npublic ${PICK}def ghost (n : Nat) (_h : n = pick) : Nat := n\n`,
} as const;
const HOSTILE_KEYS = [
  "hypothesis",
  "inline",
  "abbreviation",
  "recursive",
  "indirect",
  "undetermined",
  "moduleSystem",
] as const satisfies ReadonlyArray<keyof typeof HOSTILE>;

it.live(
  "allows Classical.choice in uncompiled specifications and in no executable definition",
  () =>
    Effect.gen(function* () {
      const [specs, moduleSpec, ...outcomes] = yield* runDriverBatch(
        Arr.map(
          [
            SPECS,
            `module\npublic ${PICK}`,
            ...Arr.map(HOSTILE_KEYS, (key) => HOSTILE[key]),
          ],
          (text) => ({ text: `${text}${FACT}`, audit: true })
        )
      );
      assert.isTrue(
        moduleSpec !== undefined && Result.isSuccess(moduleSpec),
        JSON.stringify(moduleSpec)
      );
      const rows = yield* Effect.fromResult(
        specs ?? Result.fail("missing specification outcome")
      );
      const choice = new Map(
        Arr.map(
          Arr.fromIterable(
            Str.matchAll(rows, /^n:DEFMETA:([^:]+):.*:([01])$/gmu)
          ),
          ([, name = "", flag]) => [name, flag === "1"] as const
        )
      );
      for (const name of SPEC_NAMES) assert.isTrue(choice.get(name), name);
      assert.isFalse(choice.get("bump"));
      const verdict = yield* exhaustive({
        axes: { index: Arr.range(0, HOSTILE_KEYS.length - 1) },
        prop: ({ index }) =>
          Effect.sync(() => {
            const outcome = outcomes[index];
            const key = HOSTILE_KEYS[index];
            assert.isTrue(
              outcome !== undefined && Result.isFailure(outcome),
              key
            );
            if (outcome === undefined || Result.isSuccess(outcome)) return;
            assert.match(
              outcome.failure,
              /definition-choice \S+: \S*ghost\S* depends on Classical\.choice$/u,
              key
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
