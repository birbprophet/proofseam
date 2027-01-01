import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert } from "@effect/vitest";
import { checkTape, exploreModel } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Option from "effect/Option";
import * as R from "effect/Record";
import * as Str from "effect/String";

import { exhaustive } from "../../exhaustive.fake.ts";
import { runAnalyze } from "../dx.ts";
import {
  claimsEnd,
  coerces,
  hostileOps,
  LATE,
} from "./hostile-fixtures.fake.ts";
import {
  type Field,
  FIELDS,
  interpreterOps,
  type Move,
  showMove,
  type World,
} from "./interpreter.fake.ts";
import { type Cell, COERCIBLES, LOOSE_CHECKS } from "./logic-mixed.fake.ts";
import {
  CIRCULAR,
  IMPORTS,
  it,
  last,
  prop,
  scan,
  sharedOps,
  VACUOUS,
} from "./shared.fake.ts";

const { chain } = sharedOps;

const { applyMove } = interpreterOps;

const { falsified, fill } = hostileOps;

it.effect(
  "gates analyze runs on exactly the obligations whose alias chain is circular",
  () =>
    Effect.gen(function* () {
      const dir = fs.realpathSync(
        fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-obligation-"))
      );
      const file = path.join(dir, "suite.test.ts");
      const verdict = yield* checkTape({
        seed: 0x0246_0007,
        runs: 12,
        gen: (t) => ({ circular: t.int(0, 1) === 0, depth: t.int(1, 5) }),
        prop: ({ circular, depth }) =>
          Effect.gen(function* () {
            const from = circular ? "target" : "f(target)";
            const body = `${chain(depth, from)}assert(${last(depth)} === target);`;
            fs.writeFileSync(file, `${IMPORTS}${prop(body)}`);
            const run = yield* runAnalyze({ cwd: dir, operation: "check" });
            assert.strictEqual(run.exitCode, circular ? 2 : 0, run.output);
            assert.strictEqual(Str.includes(CIRCULAR)(run.output), circular);
          }),
      }).pipe(
        Effect.ensuring(
          Effect.sync(() => fs.rmSync(dir, { recursive: true, force: true }))
        )
      );
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  30_000
);

it.effect(
  "never flags a state-model property that bounded exploration violates",
  () =>
    Effect.gen(function* () {
      const seen = { flagged: 0, violated: 0 };
      const verdict = yield* checkTape({
        seed: 0x0246_0004,
        runs: 300,
        gen: (t) => {
          const field = (): Field => t.pick(FIELDS) ?? "x";
          const move = (): Move => {
            const k = t.int(0, 5);
            let from: Move["from"] = { k: "action" };
            if (k <= 1) from = { k: "state", f: field() };
            else if (k <= 3) from = { k: "out", f: field() };
            else if (k === 4) from = { k: "num", n: t.int(0, 1) };
            else if (t.int(0, 1) === 0) from = { k: "opaque" };
            return {
              to: field(),
              from,
              when: t.int(0, 2) === 0 ? t.int(1, 2) : null,
            };
          };
          return {
            init: { x: t.int(0, 1), y: t.int(0, 1), z: t.int(0, 1) },
            moves: Arr.makeBy(t.int(1, 4), move),
            left: field(),
            right: field(),
          };
        },
        prop: ({ init, moves, left, right }) =>
          Effect.sync(() => {
            const source = `${IMPORTS}Verify.model({ spec: {
init: () => ({ x: ${init.x}, y: ${init.y}, z: ${init.z} }),
clone: (dst, src) => { dst.x = src.x; dst.y = src.y; dst.z = src.z; },
actions: (state, out) => { out.push(1, 2); },
step: (state, action, out) => { ${Arr.join(Arr.map(moves, showMove), " ")} return true; },
key: (state) => JSON.stringify(state),
properties: [{ name: "same", check: (state) => state.${left} === state.${right} }],
} });`;
            const flagged = scan(source).length > 0;
            const explored = exploreModel<World, number>({
              spec: {
                init: () => ({ ...init }),
                clone: (dst, src) => {
                  dst.x = src.x;
                  dst.y = src.y;
                  dst.z = src.z;
                },
                actions: (_, out) => {
                  out.push(1, 2);
                },
                step: (state, action, out) => {
                  for (const m of moves) applyMove(m, state, action, out);
                  return true;
                },
                key: (s) => `${s.x}:${s.y}:${s.z}`,
                properties: [
                  { name: "same", check: (s) => s[left] === s[right] },
                ],
              },
            });
            const violated = explored._tag === "Violated";
            assert.isFalse(flagged && violated, source);
            if (left === right) assert.isTrue(flagged, source);
            if (flagged && left !== right) seen.flagged += 1;
            if (violated) seen.violated += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(seen.flagged, 5);
      assert.isAtLeast(seen.violated, 50);
    }),
  30_000
);

it.effect(
  "never claims an equality that running a random program with a hostile caller falsifies",
  () =>
    Effect.gen(function* () {
      const seen = { claimed: 0, falsified: 0 };
      const verdict = yield* checkTape({
        seed: 0x0246_000c,
        runs: 700,
        gen: (t) => ({
          body: Arr.join(
            Arr.makeBy(t.int(1, 5), () => fill(t, "#s", 2)),
            "\n"
          ),
          captured: t.int(0, 2) === 0,
          after: fill(t, "#s", 1),
        }),
        prop: ({ body, captured, after }) =>
          Effect.sync(() => {
            const program = `let m = { r: target }; let p = {}, q = { a: 1 }, w = [];
${body}\n${captured ? `const k = m.r; ${after}` : "const k = target;"}`;
            const { source, claimed } = claimsEnd(program);
            const wrong = falsified(program, claimed ? 16 : 2);
            assert.isFalse(claimed && wrong, source);
            if (claimed) seen.claimed += 1;
            if (wrong) seen.falsified += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(Math.min(seen.claimed, seen.falsified), 60);
    }),
  30_000
);

it.effect(
  "drops an alias claim that a coercion can change however late the captured object is created",
  () =>
    Effect.gen(function* () {
      const seen = { changed: 0, kept: 0 };
      const verdict = yield* exhaustive({
        axes: {
          made: R.keys(COERCIBLES),
          late: R.keys(LATE),
          check: R.keys(LOOSE_CHECKS),
          swap: [false, true],
        },
        prop: ({ made, late, check, swap }) =>
          Effect.sync(() => {
            const m: Cell = { r: 1 };
            const make: (cell: Cell) => unknown = COERCIBLES[made];
            const o = make(m);
            const holds = LOOSE_CHECKS[check];
            const right = Arr.findFirst(["1", "none"], (x) =>
              swap ? holds(x, o) : holds(o, x)
            );
            if (Option.isNone(right)) return;
            const shown = JSON.stringify(right.value);
            const [a, b] = swap ? [shown, "o"] : ["o", shown];
            const source = `${IMPORTS}${prop(`${Str.replace("HOOK", made)(LATE[late])}
const a = ${a}; const b = ${b}; ${check}\nassert(m.r === target);`)}`;
            const end = Str.split("\n")(source).length - 1;
            const found = Arr.map(
              Arr.filter(scan(source), ({ line }) => line === end),
              ({ code }) => code
            );
            const changed = m.r !== 1;
            if (changed) assert.notInclude(found, CIRCULAR, source);
            if (changed) assert.notInclude(found, VACUOUS, source);
            if (!coerces(make))
              assert.deepStrictEqual(found, [CIRCULAR], source);
            seen[changed ? "changed" : "kept"] += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(Math.min(seen.changed, seen.kept), 40);
    }),
  30_000
);

it.effect(
  "claims a straight-line Boolean program over shared operands only when every input makes it true",
  () =>
    Effect.gen(function* () {
      const names = ["a", "b", "c"] as const;
      const rows = Arr.makeBy(4, (row) => row);
      const seen = { claimed: 0, falsifiable: 0 };
      const verdict = yield* checkTape({
        seed: 0x0246_0009,
        runs: 300,
        gen: (t) => ({
          body: Arr.flatMap(
            Arr.makeBy(t.int(1, 8), () => t.int(0, 2)),
            (into) => {
              const right = t.int(0, 2);
              const op = t.pick(["&&", "||", "!"] as const) ?? "&&";
              const first = { into, left: into, right, op };
              const second = { into: right, left: right, right: into, op };
              return Arr.flatten(
                Arr.replicate([first, second], t.pick([1, 2, 9]) ?? 1)
              );
            }
          ),
          shared: t.int(0, 1) === 0,
          result: t.int(0, 2),
        }),
        prop: ({ body, shared, result }) =>
          Effect.sync(() => {
            const lines = Arr.map(body, ({ into, left, right, op }) =>
              op === "!"
                ? `${names[into]} = !${names[left]};`
                : `${names[into]} = ${names[left]} ${op} ${names[right]};`
            );
            const outcomes = Arr.map(rows, (row) => {
              const first = (row & 1) === 1;
              const vars = [first, (row & 2) === 2, shared ? !first : true];
              for (const { into, left, right, op } of body) {
                const [x = false, y = false] = [vars[left], vars[right]];
                if (op === "!") vars[into] = !x;
                else vars[into] = op === "&&" ? x && y : x || y;
              }
              return vars[result] === true;
            });
            const constant = Arr.every(outcomes, (held) => held);
            const source = `${IMPORTS}${prop(
              `const m = { r: target }; const u = ext(1) < 1;
let a = u; let b = ext(2) < 1; let c = ${shared ? "!u" : "m.r === target"};
${Arr.join(lines, "\n")}\nassert(${names[result]});`
            )}`;
            const claimed = scan(source).length > 0;
            assert.isFalse(claimed && !constant, source);
            if (claimed) seen.claimed += 1;
            if (!constant) seen.falsifiable += 1;
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAtLeast(Math.min(seen.claimed, seen.falsifiable), 30);
    }),
  30_000
);
