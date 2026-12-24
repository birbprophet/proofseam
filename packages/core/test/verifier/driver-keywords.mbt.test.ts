import { spawnSync } from "node:child_process";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { isLeanWord, scanLean } from "../../scripts/driver-catch-guard/scan.ts";

const TIMEOUT = 60_000;
const LEAN = path.resolve(import.meta.dirname, "../../../../lean");
const DUMP = `import Lean
open Lean
run_cmd do
  for token in (Parser.getTokenTable (← getEnv)).values do
    IO.println token.trimAscii.toString
`;
const SUPPORTED = Str.split(
  "Type _ abbrev attribute break catch continue def deriving do elab else end f! for fun if import in inductive instance let local m! match matches mut mutual open partial private repeat return s! scoped structure then throwError try unless unsafe where while with",
  " "
);

it.live(
  "every reserved word of the pinned Lean is either audited or refused",
  () =>
    Effect.gen(function* () {
      const run = spawnSync("lean", ["--stdin"], {
        cwd: LEAN,
        input: DUMP,
        encoding: "utf8",
        timeout: 50_000,
      });
      assert.strictEqual(run.status, 0, run.stdout + run.stderr);
      const words = Arr.dedupe(
        Arr.filter(Str.split("\n")(run.stdout), isLeanWord)
      );
      assert.isAbove(words.length, 150);
      assert.includeMembers(words, ["by", "have", "macro", "suffices"]);
      assert.includeMembers(words, SUPPORTED);
      const verdict = yield* exhaustive({
        axes: { word: words },
        prop: ({ word }) =>
          Effect.sync(() => {
            const scanned = scanLean(`def x := f ${word} y\n`);
            const isUnsupported =
              Result.isSuccess(scanned) &&
              Arr.some(
                scanned.success,
                ({ reason }) => reason === `unsupported syntax ${word}`
              );
            assert.strictEqual(
              isUnsupported,
              !Arr.contains(SUPPORTED, word),
              word
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const STEMS = ["tactic", "by", "_x", "«by»", "Lean.by", "é"] as const;
const CONTINUED = ["", "2", "_2", "2x", "'", "₂", "!", "?", "2?", "é2", ".x2"];
const BROKEN = ["%", "[", "-", " x", "(", ".2"];

it.effect(
  "takes for a word exactly what the scanner reads as one name, digits included",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: { stem: STEMS, ending: [...CONTINUED, ...BROKEN] },
        prop: ({ stem, ending }) =>
          Effect.sync(() => {
            const text = `${stem}${ending}`;
            const isWhole =
              Arr.contains(CONTINUED, ending) &&
              (stem !== "«by»" || ending === "" || ending === ".x2");
            assert.strictEqual(isLeanWord(text), isWhole, text);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
