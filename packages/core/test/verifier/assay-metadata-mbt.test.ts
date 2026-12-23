import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";

import {
  DRIVER_CACHE,
  withTempProject,
  writeLeanFile,
} from "./assay-harness.ts";

it.live(
  "discovers emitters by metadata and keeps authored instances in compiledDefs",
  () =>
    withTempProject({
      prefix: "assay-meta-mbt-",
      use: (dir) =>
        Effect.gen(function* () {
          const params: Array<{
            readonly step: number;
            readonly extraIdx: number;
          }> = [];
          const tapeVerdict = yield* checkTape({
            seed: 0xa55a_1102,
            runs: 8,
            gen: (t) => ({
              step: t.int(1, 20),
              extraIdx: t.int(1, 50),
            }),
            prop: (p) =>
              Effect.sync(() => {
                params.push(p);
              }),
          });
          assert.strictEqual(
            tapeVerdict._tag,
            "Passed",
            JSON.stringify(tapeVerdict)
          );
          const picked = params[0] ?? { step: 1, extraIdx: 1 };
          const extraName = `extraTarget_${String(picked.extraIdx)}`;
          const src = `inductive Mode where
  | fast
  | safe
  deriving BEq, DecidableEq

def instCustomEmitter (x : Nat) : Nat := x + ${picked.step}

instance : ToString Mode where
  toString
    | .fast => "fast"
    | .safe => "safe"

def isFastMode (m : Mode) : Prop := m = .fast

abbrev ModeAlias := Mode

private def secretHelper (x : Nat) : Nat := x + ${picked.step + 1}

theorem instCustomEmitter_spec (x : Nat) : instCustomEmitter x = x + ${picked.step} := rfl

theorem instToStringMode_spec (m : Mode) :
    toString m = match m with | .fast => "fast" | .safe => "safe" := by
  cases m <;> rfl
`;
          writeLeanFile({ dir, rel: "MetaMod.lean", content: src });
          const audit = yield* V.runStrictLeanAudit({
            config: {
              projectDir: dir,
              workspaceDir: dir,
              sandboxMode: "strict",
              driverCache: DRIVER_CACHE,
            },
            request: {
              moduleName: "MetaMod",
              specHash: "unpinned",
              sourcePath: "MetaMod.lean",
            },
          }).pipe(Effect.provide(NodeServices.layer));
          const emitters = V.selectModuleEmitterTargets({
            audit,
            moduleName: "MetaMod",
          });
          assert.deepStrictEqual(emitters, [
            "instCustomEmitter",
            "instToStringMode",
          ]);
          const compiledByName = new Map(
            Arr.map(audit.compiledDefs, (d) => [d.name, d] as const)
          );
          for (const emitter of emitters) {
            assert.isTrue(
              compiledByName.has(emitter),
              `eligible emitter ${emitter} missing from compiledDefs`
            );
          }
          assert.strictEqual(
            compiledByName.get("instCustomEmitter")?.kind,
            "def"
          );
          assert.strictEqual(
            compiledByName.get("instToStringMode")?.kind,
            "instance"
          );
          assert.isFalse(compiledByName.has("instBEqMode"));
          assert.isFalse(compiledByName.has("instDecidableEqMode"));
          const combined = V.resolveAssayTargets({
            audit,
            moduleName: "MetaMod",
            assayTargets: ["instCustomEmitter", extraName],
            checkEmitters: true,
          });
          assert.deepStrictEqual(combined, [
            "instCustomEmitter",
            extraName,
            "instToStringMode",
          ]);
        }),
    }),
  120_000
);
