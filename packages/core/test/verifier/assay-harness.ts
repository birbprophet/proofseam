import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as V from "@proofseam/core/verifier";
import * as Effect from "effect/Effect";

export const DRIVER_CACHE = V.makeLeanDriverCache();

export const withTempProject = <A, E, R>({
  prefix,
  use,
}: {
  readonly prefix: string;
  readonly use: (dir: string) => Effect.Effect<A, E, R>;
}) =>
  Effect.scoped(
    Effect.gen(function* () {
      const dir = yield* Effect.acquireRelease(
        Effect.sync(() =>
          fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), prefix)))
        ),
        (d) => Effect.sync(() => fs.rmSync(d, { recursive: true, force: true }))
      );
      return yield* use(dir);
    })
  );

export const writeLeanFile = ({
  dir,
  rel,
  content,
}: {
  readonly dir: string;
  readonly rel: string;
  readonly content: string;
}) => {
  const full = path.join(dir, rel);
  fs.mkdirSync(path.dirname(full), { recursive: true });
  fs.writeFileSync(full, content);
};

export const withSoundEmitter = <A, E, R>(
  use: (input: {
    readonly dir: string;
    readonly config: V.Lean4VerifierConfig;
    readonly picked: {
      readonly step: number;
      readonly alt: number;
      readonly samples: number;
    };
  }) => Effect.Effect<A, E, R>
) =>
  withTempProject({
    prefix: "assay-real-mbt-",
    use: (dir) =>
      Effect.gen(function* () {
        const cases: Array<{
          readonly step: number;
          readonly alt: number;
          readonly samples: number;
        }> = [];
        const tapeVerdict = yield* checkTape({
          seed: 0xa55a_1103,
          runs: 8,
          gen: (t) => ({
            step: t.int(1, 9),
            alt: t.int(2, 12),
            samples: t.int(30, 50),
          }),
          prop: (c) =>
            Effect.sync(() => {
              cases.push(c);
            }),
        });
        assert.strictEqual(
          tapeVerdict._tag,
          "Passed",
          JSON.stringify(tapeVerdict)
        );
        const picked = cases[0] ?? { step: 1, alt: 2, samples: 40 };
        const config = {
          projectDir: dir,
          workspaceDir: dir,
          sandboxMode: "strict" as const,
          driverCache: DRIVER_CACHE,
        };
        writeLeanFile({
          dir,
          rel: "Base.lean",
          content: `def baseStep (x : Nat) : Nat := x + ${picked.step}\n`,
        });
        writeLeanFile({
          dir,
          rel: "SoundEmitter.lean",
          content: `import Base

def emitScore (b : Bool) (x : Nat) : Nat :=
  if b then baseStep x else x + ${picked.alt}

theorem emitScore_spec (b : Bool) (x : Nat) :
    emitScore b x = if b then x + ${picked.step} else x + ${picked.alt} := by
  cases b <;> rfl
`,
        });
        return yield* use({ dir, config, picked });
      }),
  });
