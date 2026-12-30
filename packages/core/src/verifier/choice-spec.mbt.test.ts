import * as path from "node:path";

import { assert } from "@effect/vitest";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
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
const SELECTED = casesOf(ALL_CASES);
type Case = (typeof ALL_CASES)[number];
const PARTS = {
  "choice-spec.mbt.test.ts": [
    "specs",
    "moduleSpec",
    "hypothesis",
    "inline",
    "abbreviation",
    "recursive",
    "undetermined",
    "moduleSystem",
  ],
  "choice-spec-2.mbt.test.ts": ["specs"],
  "choice-spec-3.mbt.test.ts": ["specs"],
  "choice-spec-4.mbt.test.ts": ["indirect"],
  "choice-spec-5.mbt.test.ts": ["specs"],
} as const satisfies Record<string, Arr.NonEmptyReadonlyArray<Case>>;
const hostileKeys = (keys: ReadonlyArray<Case>) =>
  Arr.filter(keys, (key) => key !== "specs" && key !== "moduleSpec");

it.live(
  "allows Classical.choice in uncompiled specifications and in no executable definition",
  ({ task }) =>
    Effect.gen(function* () {
      const part = path.basename(task.file.filepath);
      const expected = new Map<string, ReadonlyArray<Case>>(
        Rec.toEntries(PARTS)
      ).get(part);
      assert.isDefined(expected, part);
      assert.isNotEmpty(expected, part);
      const cases =
        part === "choice-spec.mbt.test.ts"
          ? Arr.filter(SELECTED, (key) => key !== "indirect")
          : SELECTED;
      assert.deepStrictEqual(cases, expected, part);
      const hostile = Arr.flatMap(Rec.values(PARTS), hostileKeys);
      assert.sameMembers(hostile, Rec.keys(HOSTILE));
      const textFor = (name: (typeof ALL_CASES)[number]): string => {
        if (name === "specs") return SPECS;
        if (name === "moduleSpec") return `module\npublic ${PICK}`;
        return HOSTILE[name];
      };
      const raw = yield* runDriverBatch(
        Arr.map(cases, (name) => ({
          text: `${textFor(name)}${FACT}`,
          audit: true,
        }))
      );
      assert.strictEqual(raw.length, expected.length, part);
      const byCase = new Map(
        Arr.map(cases, (name, i) => [name, raw[i]] as const)
      );
      if (byCase.has("moduleSpec")) {
        const moduleSpec = byCase.get("moduleSpec");
        assert.isTrue(
          moduleSpec !== undefined && Result.isSuccess(moduleSpec),
          JSON.stringify(moduleSpec)
        );
      }
      if (byCase.has("specs")) {
        const specs = byCase.get("specs");
        assert(
          specs !== undefined && Result.isSuccess(specs),
          JSON.stringify(specs)
        );
        const rows = specs.success;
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
      assert.deepStrictEqual(keptHostile, hostileKeys(expected), part);
      const checkHostile = (key: (typeof HOSTILE_KEYS)[number] | undefined) =>
        Effect.sync(() => {
          const outcome = key === undefined ? undefined : byCase.get(key);
          assert(outcome !== undefined && Result.isFailure(outcome), key);
          assert.match(
            outcome.failure,
            /definition-choice \S+: \S*ghost\S* depends on Classical\.choice$/u,
            key
          );
        });
      if (keptHostile.length === 0) {
        assert.deepStrictEqual(cases, ["specs"], part);
      } else if (keptHostile.length === 1) {
        yield* checkHostile(keptHostile[0]);
      } else {
        const verdict = yield* exhaustive({
          axes: { index: Arr.range(0, keptHostile.length - 1) },
          prop: ({ index }) => checkHostile(keptHostile[index]),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }
    }),
  TIMEOUT
);
