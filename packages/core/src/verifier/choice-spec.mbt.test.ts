import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../exhaustive.fake.ts";
import { casesOf, it } from "../split-suite.fake.ts";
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
const ALL_CASES = ["specs", "moduleSpec", ...HOSTILE_KEYS] as const;
const KEPT_CASES = casesOf(ALL_CASES);

it.live(
  "allows Classical.choice in uncompiled specifications and in no executable definition",
  () =>
    Effect.gen(function* () {
      const textFor = (name: (typeof ALL_CASES)[number]): string => {
        if (name === "specs") return SPECS;
        if (name === "moduleSpec") return `module\npublic ${PICK}`;
        return HOSTILE[name];
      };
      const raw = yield* runDriverBatch(
        Arr.map(KEPT_CASES, (name) => ({
          text: `${textFor(name)}${FACT}`,
          audit: true,
        }))
      );
      const byCase = new Map(
        Arr.map(KEPT_CASES, (name, i) => [name, raw[i]] as const)
      );
      if (byCase.has("moduleSpec")) {
        const moduleSpec = byCase.get("moduleSpec");
        assert.isTrue(
          moduleSpec !== undefined && Result.isSuccess(moduleSpec),
          JSON.stringify(moduleSpec)
        );
      }
      if (byCase.has("specs")) {
        const rows = yield* Effect.fromResult(
          byCase.get("specs") ?? Result.fail("missing specification outcome")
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
      }
      const keptHostile = Arr.filter(HOSTILE_KEYS, (k) => byCase.has(k));
      if (!Arr.isReadonlyArrayNonEmpty(keptHostile)) return;
      const checkHostile = (key: (typeof HOSTILE_KEYS)[number] | undefined) =>
        Effect.sync(() => {
          const outcome = key === undefined ? undefined : byCase.get(key);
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
        });
      if (keptHostile.length === 1) {
        yield* checkHostile(keptHostile[0]);
        return;
      }
      const verdict = yield* exhaustive({
        axes: { index: Arr.range(0, keptHostile.length - 1) },
        prop: ({ index }) => checkHostile(keptHostile[index]),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
