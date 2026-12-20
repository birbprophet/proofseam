import * as fs from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { assert, it } from "@effect/vitest";
import * as W from "@proofseam/witness";
import { runCli } from "@proofseam/witness/cli";
import * as E from "effect/Effect";

import { F } from "./helpers.ts";

const finding = F.finding;
const check = (report: W.WitnessReport, block: boolean) => {
  assert.strictEqual(report.blocking, block);
  assert.strictEqual(W.effectiveBlocking(report), block);
  assert.include(W.renderPrReport(report), block ? "(BLOCK)" : "(PASS)");
};

const f3 = "def f (x : Nat) : Nat := x + 3\n";
const posBase = `${f3}theorem positive (x : Nat) : f x ≥ 3 := by unfold f; omega\n`;
const posHeadGe = `${f3}theorem positive (x : Nat) : f x ≥ 2 := by unfold f; omega\n`;
const posHeadLe = `${f3}theorem positive (x : Nat) : 2 ≤ f x := by unfold f; omega\n`;
const posHeadLeRen = `${f3}theorem positive_new (x : Nat) : 2 ≤ f x := by unfold f; omega\n`;
const proseMatrix: ReadonlyArray<
  readonly [string | undefined, string | undefined, boolean]
> = [
  [undefined, undefined, false],
  ["positive", undefined, false],
  ["Weaken positive intentionally", "Allow 2 <= f x for positive", false],
  ["Did positive weaken?", "Should positive still require >= 3?", false],
  ["Do not weaken positive", "No change to positive", false],
  ["docs", "typo fix", true],
];

for (const [label, headSource, expectedRen] of [
  ["ge", posHeadGe, undefined],
  ["le", posHeadLe, undefined],
  ["le-renamed", posHeadLeRen, "positive_new"],
] as const) {
  it.live(
    `blocks equivalent weakening notation (${label}) across PR prose variations`,
    () =>
      E.forEach(
        proseMatrix,
        ([prTitle, prBody, expectUnmentioned]) =>
          E.gen(function* () {
            const r = yield* W.diffLeanSpecs({
              baseSource: posBase,
              headSource,
              prTitle,
              prBody,
            });
            check(r, true);
            assert.strictEqual(r.verdict, "SILENT_WEAKENING", label);
            const p = finding(r, "positive");
            assert.strictEqual(p?.direction, "weaker", label);
            assert.strictEqual(p?.renamedTo, expectedRen, label);
            assert.deepStrictEqual(
              r.unmentionedSymbols,
              expectUnmentioned ? ["positive"] : []
            );
          }),
        { concurrency: 2 }
      )
  );
}

it.live(
  "blocks equivalent weakening in CLI --gate across affirmative, questioning, and negative prose",
  () =>
    E.gen(function* () {
      const dir = yield* E.acquireRelease(
        E.sync(() => fs.mkdtempSync(join(tmpdir(), "witness-prose-"))),
        (d) => E.sync(() => fs.rmSync(d, { recursive: true, force: true }))
      );
      const bp = join(dir, "base.lean");
      const hp = join(dir, "head.lean");
      fs.writeFileSync(bp, posBase);
      fs.writeFileSync(hp, posHeadLe);
      const proseCases = [
        ["Weaken positive intentionally", "Explicit disclosure for positive"],
        ["Did positive change?", "Why is 2 <= f x weaker?"],
        ["Do not weaken positive", "Keep positive unchanged"],
      ] as const;
      yield* E.forEach(
        proseCases,
        ([title, body]) =>
          E.gen(function* () {
            const cli = yield* runCli([
              bp,
              hp,
              "--gate",
              "--pr-title",
              title,
              "--pr-body",
              body,
            ]);
            assert.strictEqual(cli.exitCode, 2);
            assert.strictEqual(cli.report?.verdict, "SILENT_WEAKENING");
            assert.isTrue(cli.report?.blocking);
            assert.include(cli.output, "(BLOCK)");
          }),
        { concurrency: 2 }
      );
    }).pipe(E.scoped)
);
