import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Num from "effect/Number";

import {
  argumentsUnder,
  argumentsUnderBatch,
  hasOutcome,
  outcomeUnder,
  outcomeUnderBatch,
} from "./shell-oracle.fake.ts";
import { commandEnforced } from "./shell-scan.ts";
import {
  COLLECTED_GATE,
  commands,
  GATE,
  GATES,
  getTapeCases,
  headKeys,
  HEADS,
  NAMES,
  PLAIN,
  PLAIN_OUTCOME_REQUESTS,
  type Shell,
  SHELLS,
  shellScanOps,
  tailKeys,
  TAILS,
  TAPE_RUNS,
  TAPE_SEED,
  type Wrapper,
  WRAPPERS,
} from "./shell-scan/fixtures.fake.ts";

const { failsUnder } = shellScanOps;

it.effect(
  "the command floor accepts every plain use of a gate and refuses every neutralized one",
  () =>
    Effect.gen(function* () {
      yield* outcomeUnderBatch(PLAIN_OUTCOME_REQUESTS);
      const verdict = yield* exhaustive({
        axes: { name: NAMES, gate: GATES },
        prop: ({ name, gate }) =>
          Effect.sync(() => {
            const run = WRAPPERS[name](gate);
            const plain = PLAIN.has(name);
            assert.strictEqual(
              commandEnforced({ run, required: gate, shell: undefined }),
              plain,
              name
            );
            if (plain) assert.isTrue(failsUnder(run, undefined), name);
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isTrue(
        commandEnforced({
          run: `${WRAPPERS.echoed(GATE)}\n${GATE}`,
          required: GATE,
          shell: undefined,
        })
      );
      assert.isFalse(
        commandEnforced({
          run: `${GATE}\n${GATE} || true`,
          required: GATE,
          shell: undefined,
        })
      );
      assert.isFalse(
        commandEnforced({
          run: `${GATE} || true\n${GATE}`,
          required: GATE,
          shell: undefined,
        })
      );
      assert.isFalse(
        commandEnforced({
          run: `{\n${GATE}\n} || true\n${GATE}`,
          required: GATE,
          shell: undefined,
        })
      );
      for (const run of [
        `exit 0\nelse\n${GATE}`,
        `${GATE}\nfi`,
        `if [ -n "$ON" ]; then\n${GATE}`,
        `${GATE} "`,
        `${GATE})`,
        `(\n${GATE}\n) &`,
        `false && ${GATE}`,
        `! true && ${GATE}`,
        `exit 1 && ${GATE}`,
        `set +e\n(\nset -e\n:\n)\n${GATE}\n:`,
      ])
        assert.isFalse(
          commandEnforced({ run, required: GATE, shell: undefined }),
          run
        );
      const collected = COLLECTED_GATE;
      assert.isTrue(failsUnder(collected, undefined));
      assert.isTrue(
        commandEnforced({ run: collected, required: GATE, shell: undefined })
      );
      const holds = (run: string, required: string) =>
        commandEnforced({ run, required, shell: undefined });
      for (const [run, required] of [
        ["tool run --only unit", "--only unit"],
        ["./bin/tool run", "tool run"],
        ["sudo -E tool run", "tool run"],
        ["timeout 5 tool run", "tool run"],
        ["env -i A=1 tool run", "tool run"],
        ["command -p -- tool run", "tool run"],
        ["tool run --verbose", "tool run"],
        ["A=1 tool run", "A=1 tool run"],
        ["cd a && tool run", "&& tool run"],
        ["tool run more", "tool run "],
      ] as const)
        assert.isTrue(holds(run, required), run);
      for (const [run, required] of [
        ["set -- --only unit", "--only unit"],
        ["echo --only unit", "--only unit"],
        ["test --only unit", "--only unit"],
        ["eval --only unit", "--only unit"],
        ["tool x--only unit", "--only unit"],
        ["tool --only unit2", "--only unit"],
        ["other tool run", "tool run"],
        ["mytool run", "tool run"],
        ["tool run2", "tool run"],
        ["tool run:none", "tool run"],
        ["sudo -p tool run", "tool run"],
        ["env -u tool run", "tool run"],
        ["exec -a tool run", "tool run"],
        [">log set -- --only unit", "--only unit"],
        ["set>log -- --only unit", "--only unit"],
        ["tool << --only unit\n--only", "--only unit"],
        ["tool <<- --only unit\n--only", "--only unit"],
        ['tool run "a b"', 'tool run "a'],
        ["tool run\\ x", "tool run\\"],
        ["$X/tool run", "tool run"],
      ] as const)
        assert.isFalse(holds(run, required), run);
      const whole = (run: string) =>
        commandEnforced({ run, required: undefined, shell: undefined });
      for (const run of [GATE, `echo a >> "$OUT"`, `echo a\n${GATE}`])
        assert.isTrue(whole(run), run);
      for (const run of [
        "",
        "echo a",
        `${GATE} || true`,
        `echo ${GATE} > /dev/null`,
        `set -- ${GATE}`,
        `command -v ${GATE}`,
        `"$ON" ${GATE}`,
        "cd /",
        `\\echo ${GATE}`,
        `"echo" ${GATE}`,
      ])
        assert.isFalse(whole(run), run);
      const piped = `${GATE} | cat`;
      for (const shell of SHELLS)
        assert.strictEqual(
          commandEnforced({ run: piped, required: GATE, shell }),
          shell === "bash"
        );
    }),
  { timeout: 30_000 }
);

it.effect(
  "the command floor calls a gate enforced only when bash really fails with it",
  () =>
    Effect.gen(function* () {
      const uncached: Array<{ readonly run: string; readonly shell: Shell }> =
        [];
      for (const { run, shell, gate } of getTapeCases()) {
        if (
          !hasOutcome({ run, shell }) &&
          commandEnforced({ run, required: gate, shell })
        ) {
          uncached.push({ run, shell });
          if (uncached.length > 350) break;
        }
      }
      if (Num.between(uncached.length, { minimum: 16, maximum: 350 }))
        yield* outcomeUnderBatch(uncached);
      const seen = new Set<Wrapper>();
      const verdicts = new Set<string>();
      const verdict = yield* checkTape({
        seed: TAPE_SEED,
        runs: TAPE_RUNS,
        gen: (t) => ({
          layers: Arr.makeBy(t.int(1, 4), () => t.pick(NAMES) ?? "same"),
          shell: t.pick(SHELLS),
          gate: t.pick(GATES) ?? GATE,
        }),
        prop: ({ layers, shell, gate }) =>
          Effect.sync(() => {
            const run = Arr.reduce(layers, gate as string, (s, name) =>
              WRAPPERS[name](s)
            );
            for (const name of layers) seen.add(name);
            const enforced = commandEnforced({ run, required: gate, shell });
            verdicts.add(String(enforced));
            if (enforced)
              assert.isTrue(
                outcomeUnder({ run, shell }).fails,
                JSON.stringify({ layers, shell, run })
              );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.sameMembers([...seen], [...NAMES]);
      assert.sameMembers([...verdicts], ["true", "false"]);
    }),
  { timeout: 60_000 }
);

it.effect(
  "required text counts only as whole words that bash hands to the command",
  () =>
    Effect.acquireUseRelease(
      Effect.sync(() =>
        fs.mkdtempSync(path.join(os.tmpdir(), "proofseam-words-"))
      ),
      (cwd) =>
        Effect.gen(function* () {
          yield* argumentsUnderBatch({ cwd, runs: commands });
          const accepted = new Set<string>();
          const verdict = yield* exhaustive({
            axes: { head: headKeys, tail: tailKeys },
            prop: ({ head, tail }) =>
              Effect.sync(() => {
                const run = `${HEADS[head]}--only unit${TAILS[tail]}`;
                const words = argumentsUnder({ cwd, run });
                const at = words.indexOf("--only");
                const passed = at >= 0 && words[at + 1] === "unit";
                const counts = commandEnforced({
                  run,
                  required: "--only unit",
                  shell: undefined,
                });
                const label = JSON.stringify({ run, words });
                if (counts) {
                  accepted.add(head).add(tail);
                  assert.isTrue(passed, label);
                } else if (tail !== "emptyQuotes" && tail !== "pipe")
                  assert.isFalse(passed, label);
              }),
          });
          assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
          for (const tail of tailKeys) {
            const command = `tool run${TAILS[tail]}`;
            assert.strictEqual(
              commandEnforced({
                run: command,
                required: "tool run",
                shell: undefined,
              }),
              argumentsUnder({ cwd, run: command })[0] === "run" &&
                tail !== "emptyQuotes",
              command
            );
          }
          for (const name of [
            "word",
            "redirected",
            "leadingRedirect",
            "comment",
          ])
            assert.isTrue(accepted.has(name), name);
        }),
      (cwd) =>
        Effect.sync(() => fs.rmSync(cwd, { recursive: true, force: true }))
    ),
  { timeout: 30_000 }
);
