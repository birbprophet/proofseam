import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as V from "@proofseam/core/verifier";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Schema from "effect/Schema";

import { exhaustive } from "../exhaustive.fake.ts";
import { parseBuildOutput, scanClosure } from "./lean-audit.ts";
import { toErr } from "./types.ts";

const TIMEOUT = 60_000;
const attempt = <A>(f: () => A) => Result.try({ try: f, catch: toErr("") });
const HEADS = ["Main", "helper", "_private", "α", "x'"] as const;
const PARTS = ["Main", "0", "200423540", "_hygCtx", "go!", "β₁'"] as const;
const FAULTS = [
  "none",
  "none",
  "leading",
  "dangling",
  "unnumbered",
  "worded",
  "primed",
  "embedded",
  "comma",
  "colon",
  "newline",
  "space",
  "quote",
  "guillemet",
] as const;
type Fault = (typeof FAULTS)[number];

interface Sample {
  readonly head: string;
  readonly body: ReadonlyArray<string>;
  readonly scope: ReadonlyArray<string>;
  readonly tail: ReadonlyArray<string>;
  readonly fault: Fault;
  readonly scoped: boolean;
  readonly escaped: boolean;
}
const render = ({
  head,
  body,
  scope,
  tail,
  fault,
  scoped,
  escaped,
}: Sample) => {
  const dots = (xs: ReadonlyArray<string>) => Arr.join(xs, ".");
  const mark = [escaped ? "«_@»" : "_@", ...scope];
  const plain = scoped
    ? [head, ...body, ...mark, "_hyg", "3", ...tail]
    : [head, ...body, ...tail];
  const text = {
    none: plain,
    leading: [...mark, "_hyg", "3", head],
    dangling: [head, ...mark],
    unnumbered: [head, ...mark, "_hyg"],
    worded: [head, ...mark, "_hyg", "3x"],
    primed: [head, ...mark, "_hyg", "3'"],
    embedded: [`${head}@`, ...body, ...mark, "_hyg", "3"],
    comma: [...plain, "a,,b"],
    colon: [...plain, "a:b"],
    newline: [...plain, "a\nb"],
    space: [...plain, "a b"],
    quote: [...plain, 'a"b'],
    guillemet: [...plain, "«a»"],
  } satisfies Record<Fault, ReadonlyArray<string>>;
  return dots(text[fault]);
};

const parsed = (names: ReadonlyArray<string>) =>
  attempt(() =>
    parseBuildOutput({
      out: `n:MODLOC:Main:3::${Arr.join(names, ",")}\nn:DRV:${V.KERNEL_VERSION}:3\n`,
      nonce: "n",
      expectedMods: 1,
    })
  );

it.effect(
  "accepts compiler hygiene names in driver rows and still refuses every spoofed delimiter",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      let expectedAccepted = 0;
      let expectedRefused = 0;
      let completedAccepted = 0;
      let completedRefused = 0;
      const verdict = yield* checkTape({
        seed: 0x217_001,
        runs: 1_500,
        gen: (t): Sample => {
          const parts = (max: number) =>
            Arr.makeBy(t.int(0, max), () => t.pick(PARTS) ?? "0");
          return {
            head: t.pick(HEADS) ?? "Main",
            body: parts(2),
            scope: ["Main", ...parts(3)],
            tail: parts(2),
            fault: t.pick(FAULTS) ?? "none",
            scoped: t.int(0, 1) === 1,
            escaped: t.int(0, 1) === 1,
          };
        },
        prop: (sample) =>
          Effect.sync(() => {
            if (sample.fault === "none") expectedAccepted += 1;
            else expectedRefused += 1;
            const name = render(sample);
            const label = JSON.stringify(name);
            const result = parsed(["first", name, "last"]);
            assert.strictEqual(
              Result.isSuccess(result),
              sample.fault === "none",
              label
            );
            if (Result.isSuccess(result)) {
              assert.deepStrictEqual(
                [...result.success.auxSet],
                Arr.dedupe(["first", name, "last"]),
                label
              );
              completedAccepted += 1;
            } else {
              assert.strictEqual(result.failure.code, "spoofing", label);
              completedRefused += 1;
            }
            seen.add(`${sample.fault} ${String(sample.scoped)}`);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(expectedAccepted, 1);
      assert.isAtLeast(expectedRefused, 1);
      assert.strictEqual(completedAccepted, expectedAccepted);
      assert.strictEqual(completedRefused, expectedRefused);
      assert.strictEqual(completedAccepted + completedRefused, 1_500);
      for (const fault of FAULTS)
        for (const scoped of [true, false])
          assert.isTrue(seen.has(`${fault} ${String(scoped)}`), fault);
    }),
  TIMEOUT
);

it.effect(
  "keeps hygiene names out of caller-supplied axiom lists",
  () =>
    Effect.scoped(
      Effect.gen(function* () {
        const dir = yield* Effect.acquireRelease(
          Effect.sync(() =>
            fs.realpathSync(
              fs.mkdtempSync(path.join(os.tmpdir(), "name-grammar-"))
            )
          ),
          (d) =>
            Effect.sync(() => fs.rmSync(d, { recursive: true, force: true }))
        );
        fs.writeFileSync(path.join(dir, "Main.lean"), "\n");
        const completedAccepted = new Set<string>();
        const completedRefused = new Set<string>();
        const verdict = yield* exhaustive({
          axes: {
            axiom: [
              "Main.gift",
              "Main.gift._@.Main.1._hygCtx._hyg.3",
              "Main.gift,sorryAx",
              "Main@gift",
            ] as const,
          },
          prop: ({ axiom }) =>
            Effect.sync(() => {
              const result = attempt(() =>
                scanClosure({
                  c: { workspaceDir: dir, expectedAxioms: [axiom] },
                  dir,
                  req: {
                    moduleName: "Main",
                    specHash: "unpinned",
                    sourcePath: "Main.lean",
                  },
                })
              );
              assert.strictEqual(
                Result.isSuccess(result),
                axiom === "Main.gift",
                axiom
              );
              if (Result.isFailure(result)) {
                assert.isTrue(Schema.is(V.VerifierError)(result.failure));
                assert.include(result.failure.message, "Invalid axiom", axiom);
                completedRefused.add(axiom);
              } else {
                completedAccepted.add(axiom);
              }
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.sameMembers([...completedAccepted], ["Main.gift"]);
        assert.sameMembers(
          [...completedRefused],
          [
            "Main.gift._@.Main.1._hygCtx._hyg.3",
            "Main.gift,sorryAx",
            "Main@gift",
          ]
        );
      })
    ),
  TIMEOUT
);
