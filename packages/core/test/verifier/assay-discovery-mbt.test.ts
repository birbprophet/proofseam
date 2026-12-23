import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { withTempProject, writeLeanFile } from "./assay-harness.ts";

const DRIVER_CACHE = V.makeLeanDriverCache();

it.live(
  "discovers emitters by metadata and keeps authored instances in compiledDefs",
  () =>
    withTempProject("assay-meta-mbt-")((dir) =>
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
        writeLeanFile(dir)("MetaMod.lean", src);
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
      })
    ),
  120_000
);

it.effect(
  "rejects any warning, hole, zero-kill, count mismatch, or non-zero exit in Assay output parsing",
  () =>
    Effect.gen(function* () {
      assert.isFalse(V.assayGatePassed([]));
      const warnKinds = [
        "unused variable `x`",
        "declaration uses deprecated constant",
        "linter.unusedVariables: unused",
        "no broken version was killed",
        "custom elaborator diagnostic",
      ] as const;
      const verdict = yield* checkTape({
        seed: 0xa55a_2002,
        runs: 200,
        gen: (t) => {
          const clean = t.int(0, 1) === 1;
          return {
            killed: clean ? t.int(1, 12) : t.int(0, 12),
            holes: clean ? 0 : t.int(0, 3),
            untested: clean ? 0 : t.int(0, 3),
            equivalent: t.int(0, 3),
            timedOut: clean ? 0 : t.int(0, 2),
            stillborn: t.int(0, 2),
            hasWarn: t.int(0, 1) === 1,
            warnText: t.pick(warnKinds) ?? warnKinds[0],
            extraTotal: clean ? 0 : t.int(0, 2),
          };
        },
        prop: (c) =>
          Effect.sync(() => {
            const sum =
              c.killed +
              c.holes +
              c.untested +
              c.equivalent +
              c.timedOut +
              c.stillborn;
            const total = sum + c.extraTotal;
            const lines: Array<string> = [];
            if (c.hasWarn)
              lines.push(`AssayProbe_0.lean:5:0: warning: ${c.warnText}`);
            if (c.holes > 0)
              lines.push("AssayProbe_0.lean:6:0: error: hole: branch swap");
            lines.push(
              `${String(total)} mutants: ${String(c.killed)} killed, ${String(c.holes)} holes, ${String(c.untested)} untested, ${String(c.equivalent)} equivalent, ${String(c.timedOut)} timed out, ${String(c.stillborn)} stillborn`
            );
            const report = V.parseAssayOutput({
              target: "emit",
              output: Arr.join(lines, "\n"),
            });
            const shouldBeSound =
              c.extraTotal === 0 &&
              total > 0 &&
              c.killed > 0 &&
              c.holes === 0 &&
              c.untested === 0 &&
              c.timedOut === 0 &&
              !c.hasWarn;
            assert.strictEqual(report.verdict === "sound", shouldBeSound);
            assert.strictEqual(V.assayGatePassed([report]), shouldBeSound);
            if (c.hasWarn) {
              assert.isAbove(report.warnings.length, 0);
              assert.isTrue(
                Arr.some(report.warnings, (w) => Str.includes(c.warnText)(w))
              );
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);
