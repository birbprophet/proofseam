import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Str from "effect/String";

import { wrapInspectErr } from "../../src/verifier/lean-audit.ts";

const TIMEOUT = 60_000;
const NONCE = "0123456789abcdef";
const CLOSURE = ["Kit.Base", "Kit.Shape", "Main"] as const;
const DETAILS = [
  ["lean build", "forbidden option maxHeartbeats 0", "forbidden-syntax"],
  ["lean build", "forbidden token opaque", "opaque-declaration"],
  ["lean build", "unaudited import Lean", "unaudited-import"],
  ["lean build", "TCB LOC 9000 exceeds budget", "budget-exceeded"],
  [
    "lean build",
    "Main.lean:3:2: error: (deterministic) timeout at `whnf`",
    "timeout",
  ],
  [
    "lean build",
    `Main.lean:1:0: error: unknown constant\n${NONCE}:MODLOC:quoted`,
    "process-failed",
  ],
  [
    "audit",
    "olean-extension Kit.Shape: Lean.Meta.simpExtension",
    "olean-extension",
  ],
  [
    "audit",
    "definition-choice Main: Main.x depends on Classical.choice",
    "definition-choice",
  ],
  ["audit", "missing Main", "process-failed"],
  [
    "statement-inspect",
    "budget-exceeded statement transitive closure exceeds 5000 constants",
    "budget-exceeded",
  ],
  [
    "statement-inspect",
    "unresolved-dependency missing constant Main.f",
    "unresolved-dependency",
  ],
  ["statement-inspect", "stack overflow", "process-failed"],
] as const;
const row = (kind: string, m: string, width: number) =>
  ({
    START: `${NONCE}:START:4.0.0`,
    MOD: `${NONCE}:MOD:${m}`,
    OLEAN: `${NONCE}:OLEAN:${m}:Init`,
    ROW: `${NONCE}:ROW:${m}:def:1:0:'${m}.f':'${m}.f'::::${Str.repeat(width)("A(B0,B1)")}`,
    PREM: `${NONCE}:PREM:${m}.t:h:${Str.repeat(width)("n < 3 ")}`,
    FORBID: `${NONCE}:FORBID:${m}.f:${m}.f`,
    SEAM: `${NONCE}:SEAM:${m}.t:${m}.f`,
    THM: `${NONCE}:THM:{"name":"${m}.t"}`,
    DEF: `${NONCE}:DEF:{"name":"${m}.f"}`,
    VAC: `${NONCE}:VAC:${m}.t:0:unconditioned::groundRfl:0:0`,
    DEFMETA: `${NONCE}:DEFMETA:${m}.f:1:0:0:0:0:0`,
  })[kind] ?? "";
const NOISE = [
  "START",
  "MOD",
  "OLEAN",
  "ROW",
  "VAC",
  "DEFMETA",
  "PREM",
  "FORBID",
  "SEAM",
  "THM",
  "DEF",
] as const;

it.effect(
  "refusals keep the whole diagnostic and its code but never the driver protocol",
  () =>
    Effect.gen(function* () {
      const seen = new Set<string>();
      const verdict = yield* checkTape({
        seed: 0x264_003,
        runs: 600,
        gen: (t) => ({
          detail: t.int(0, DETAILS.length - 1),
          built: t.int(0, CLOSURE.length),
          width: t.int(0, 900),
          noise: Arr.makeBy(t.int(0, 6), () => t.pick(NOISE) ?? "MOD"),
          uncaught: t.int(0, 3) > 0,
        }),
        prop: ({ detail, built, width, noise, uncaught }) =>
          Effect.sync(() => {
            const [lbl, text, expected] = DETAILS[detail] ?? DETAILS[0];
            const done = CLOSURE.slice(0, built);
            const protocol =
              lbl === "lean build"
                ? Arr.map(
                    done,
                    (m) =>
                      `${NONCE}:MODLOC:${m}:3:theorem:${Str.repeat(width)("Kit.aux,")}Kit.end\n`
                  )
                : Arr.map(noise, (k) => `${row(k, "Main", width)}\n`);
            const error = wrapInspectErr({
              mod: "Main",
              lbl,
              ms: 1,
              closure: CLOSURE,
            })(
              `${Arr.join(protocol, "")}\n${uncaught ? "uncaught exception: " : ""}${text}`
            );
            const next = CLOSURE[built];
            const where =
              lbl === "lean build" && next !== undefined ? ` in ${next}` : "";
            const bare =
              lbl !== "lean build" && uncaught && expected !== "process-failed";
            assert.strictEqual(
              error.message,
              bare ? text : `${lbl} failed${where}: ${text}`
            );
            assert.strictEqual(
              error.code,
              uncaught ? expected : "process-failed"
            );
            seen.add(`${String(detail)} ${String(built)}`);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.strictEqual(seen.size, DETAILS.length * (CLOSURE.length + 1));
      for (const raw of [
        `${NONCE}:MODLOC:Kit.Base:3::`,
        `${NONCE}:MODLOC:Kit.Base:3::\n`,
      ])
        assert.strictEqual(
          wrapInspectErr({
            mod: "Main",
            lbl: "lean build",
            ms: 1,
            closure: CLOSURE,
          })(raw).message,
          "lean build failed in Kit.Shape: no diagnostic output"
        );
    }),
  TIMEOUT
);
