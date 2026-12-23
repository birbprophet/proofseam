import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as V from "@proofseam/core/verifier";
import * as VG from "@proofseam/core/verifier/vacuity-gate";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";

import { mintAntiTheaterReceipt } from "../../src/verifier/anti-theater-mint.ts";
import {
  accepted,
  audit,
  project,
  refused,
  withFixture,
} from "./olean-harness.ts";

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
  "allows Classical.choice only in definitions without compiled code and never as an emitter target",
  () =>
    withFixture({
      deps: [],
      run: (root, cache) =>
        Effect.gen(function* () {
          const dir = project({ root, name: "specs", files: { Main: SPECS } });
          const request = {
            moduleName: "Main",
            specHash: "unpinned",
            sourcePath: "Main.lean",
          } as const;
          const config = {
            projectDir: dir,
            workspaceDir: dir,
            driverCache: cache,
          };
          const report = yield* V.runStrictLeanAudit({ config, request });
          const spec = Arr.map(
            Arr.filter(
              report.elaboratedDefs ?? [],
              (d) => d.isChoiceSpec && !d.isAuxiliary
            ),
            (d) => d.name
          );
          assert.includeMembers(spec, [
            "Aliased",
            "Carrier",
            "Safe",
            "climb",
            "even",
            "halve",
            "odd",
            "outer",
            "pick",
          ]);
          assert.notInclude(spec, "bump");
          assert.strictEqual(V.authoredTheoremCount(report), 2);
          const verdict = yield* exhaustive({
            axes: { target: ["pick", "climb", "bump"] as const },
            prop: ({ target }) =>
              Effect.sync(() => {
                const error = V.choiceTargetError({
                  audit: report,
                  moduleName: "Main",
                  targets: ["bump", target],
                });
                assert.strictEqual(
                  error?.code,
                  target === "bump" ? undefined : "definition-choice",
                  target
                );
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          const gated = yield* Effect.result(
            VG.verifyModuleWithAssayGate({
              config,
              request,
              assayTargets: ["pick"],
            })
          );
          assert.isTrue(Result.isFailure(gated));
          if (Result.isFailure(gated)) {
            assert.strictEqual(gated.failure.code, "definition-choice");
            assert.include(gated.failure.message, "emitter target");
          }
          const minted = yield* Effect.result(
            mintAntiTheaterReceipt({
              projectDir: dir,
              moduleName: "Main",
              specHash: C.Sha256Digest.make(report.receipt.specHash),
              target: "pick",
              theorem: "bump_eq",
              entry: "bump",
              seed: 1,
              artifactPath: path.join(dir, "Main.lean"),
            })
          );
          assert.isTrue(Result.isFailure(minted));
          if (Result.isFailure(minted))
            assert.include(minted.failure.message, "emitter target");
        }).pipe(Effect.provide(NodeServices.layer)),
    }),
  TIMEOUT
);

it.live(
  "refuses every executable definition that reaches Classical.choice after a permitted specification",
  () =>
    withFixture({
      deps: [],
      run: (root, cache) =>
        Effect.gen(function* () {
          const verdict = yield* exhaustive({
            axes: { hostile: HOSTILE_KEYS },
            prop: ({ hostile }) =>
              Effect.gen(function* () {
                const dir = project({
                  root,
                  name: hostile,
                  files: { Main: `${HOSTILE[hostile]}${FACT}` },
                });
                refused({
                  result: yield* audit({ dir, cache }),
                  code: "definition-choice",
                  message: /ghost(?:\S*) depends on Classical\.choice/,
                  label: hostile,
                });
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          const honest = project({
            root,
            name: "module-spec",
            files: { Main: `module\npublic ${PICK}${FACT}` },
          });
          yield* accepted({
            result: yield* audit({ dir: honest, cache }),
            label: "module spec",
          });
        }),
    }),
  TIMEOUT
);
