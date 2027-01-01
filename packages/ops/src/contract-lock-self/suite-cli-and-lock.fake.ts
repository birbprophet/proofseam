import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { parseLockArgs } from "../workflow-lock.ts";
import { observeLock, relock } from "../workflow-observer.ts";
import { INVARIANTS, mutationOf, type Name, NAMES } from "./edits.fake.ts";
import {
  brokenBy,
  contractLockSelfOps,
  MANIFEST,
  REAL,
  TIMEOUT,
} from "./shared.fake.ts";

const { lock, mutate } = contractLockSelfOps;

const SHAPES = new Set([
  "droppedCheck",
  "droppedScript",
  "droppedTask",
  "renamedJob",
  "repeatedCheck",
  "repeatedStep",
]);
const isRule = (id: string) => Str.startsWith("ready-")(id);

it.effect(
  "reads lock arguments exactly or refuses them",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x232_0008,
        runs: 300,
        gen: (t) =>
          Arr.makeBy(
            t.int(0, 5),
            () =>
              t.pick(["--write", "--replace", "--force", "job:a", "job:b"]) ??
              "job:a"
          ),
        prop: (args) =>
          Effect.sync(() => {
            const parsed = parseLockArgs(args);
            const text = Arr.join(args, " ");
            const valid =
              /^(?:--write(?: job:[ab])*(?: --replace(?: job:[ab])+)?)?$/u.test(
                text
              );
            assert.strictEqual(Result.isSuccess(parsed), valid, text);
            if (Result.isSuccess(parsed)) {
              const cut = args.indexOf("--replace");
              const ids = (part: ReadonlyArray<string>) =>
                Arr.filter(part, Str.startsWith("job:"));
              assert.deepStrictEqual(
                parsed.success,
                text === ""
                  ? undefined
                  : {
                      add: ids(cut < 0 ? args : Arr.take(args, cut)),
                      replace: ids(cut < 0 ? [] : Arr.drop(args, cut)),
                    },
                text
              );
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const ADDITIONS = {
  "check:guard/extra": "addedCheck",
  "script:extra": "addedScript",
  "task:extra": "addedTask",
} as const satisfies Record<string, Name>;

it.effect(
  "locks new checks, scripts, and tasks, and refuses ids it cannot find",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          id: Rec.keys(ADDITIONS),
          present: [true, false],
        },
        prop: ({ id, present }) =>
          Effect.sync(() => {
            const raw = present ? mutate(REAL, ADDITIONS[id]) : REAL;
            assert.isDefined(raw);
            const next = relock({
              raw,
              manifest: MANIFEST,
              add: [id],
              replace: [],
            });
            assert.strictEqual(Result.isSuccess(next), present, id);
            if (Result.isSuccess(next)) {
              assert.isTrue(lock(raw, next.success, MANIFEST).accepted, id);
              assert.isFalse(lock(REAL, next.success).accepted, id);
              const dropped = lock(raw, MANIFEST, next.success);
              assert.include(brokenBy(dropped), "invariant-lock-deleted", id);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      for (const id of [
        "unknown",
        "job:",
        "job:absent",
        "job:static/extra",
        "script:dogfood/extra",
        "step:static",
        "check:absent/check",
        "script:toString",
        "task:toString",
      ])
        assert.isTrue(
          Result.isFailure(
            relock({ raw: REAL, manifest: MANIFEST, add: [id], replace: [] })
          ),
          id
        );
      for (const raw of [
        { ...REAL, workflow: "" },
        { ...REAL, workflow: "[]" },
        { ...REAL, checks: "{" },
        { ...REAL, checks: "[]" },
        { ...REAL, scripts: '{"scripts":{},"scripts":{}}' },
        { ...REAL, scripts: "1" },
        ...Arr.map(
          [
            "const = 1;",
            "",
            "export default {};",
            "export default wrap({ run: { tasks: {} } });",
            "export default defineConfig({});",
            "export default defineConfig({ run: {} });",
            "export default defineConfig({ run: { tasks: load() } });",
            "export default defineConfig({ run: { tasks: { a: load() } } });",
            "export default defineConfig({ run: { tasks: { a: { command: b } } } });",
            "export default defineConfig({ run: { tasks: { ...all } } });",
            "export default defineConfig({ run: { tasks: { [a]: {} } } });",
            "export default defineConfig({ run: { tasks: { a() {} } } });",
            "export default defineConfig({ run: { tasks: { a: {}, a: {} } } });",
            "export default defineConfig({ run: { tasks: {} }, run: {} });",
            "export default defineConfig({ run: { tasks: {} }, ...rest });",
          ],
          (tasks) => ({ ...REAL, tasks })
        ),
      ])
        assert.isTrue(
          Result.isFailure(observeLock({ raw, manifest: MANIFEST }))
        );
    }),
  TIMEOUT
);

it.effect(
  "locks the checked-in CI contract and names every way of weakening it",
  () =>
    Effect.gen(function* () {
      const real = lock(REAL);
      assert.deepStrictEqual([...real.violations], []);
      assert.deepStrictEqual([...real.checkedInvariants], INVARIANTS);
      assert.isTrue(lock(REAL, MANIFEST, MANIFEST).accepted);
      const verdict = yield* exhaustive({
        axes: { name: NAMES },
        prop: ({ name }) =>
          Effect.sync(() => {
            const raw = mutate(REAL, name);
            assert.isDefined(raw, name);
            const { breaks } = mutationOf(name);
            const got = brokenBy(lock(raw));
            for (const id of breaks) assert.include(got, id, name);
            const harmless = breaks.length === 0;
            assert.strictEqual(lock(raw).accepted, harmless, name);
            if (name !== "renamedJob")
              assert.sameMembers([...got], [...breaks], name);
            const changed = Arr.filter(breaks, (id) =>
              Arr.contains(INVARIANTS, id)
            );
            const kept = relock({
              raw,
              manifest: MANIFEST,
              add: [],
              replace: [],
            });
            assert.strictEqual(
              Result.isSuccess(kept),
              changed.length === 0,
              name
            );
            if (Result.isSuccess(kept))
              assert.deepStrictEqual(kept.success, MANIFEST, name);
            const relocked = relock({
              raw,
              manifest: MANIFEST,
              add: [],
              replace: changed,
            });
            assert.strictEqual(
              Result.isSuccess(relocked),
              !SHAPES.has(name) && !Arr.some(breaks, isRule),
              name
            );
            for (const id of changed)
              assert.isTrue(
                Result.isFailure(
                  relock({
                    raw,
                    manifest: MANIFEST,
                    add: [id],
                    replace: Arr.filter(INVARIANTS, (other) => other !== id),
                  })
                ),
                `${name} ${id}`
              );
            if (Result.isSuccess(relocked)) {
              const replaced = lock(raw, relocked.success, MANIFEST);
              assert.strictEqual(replaced.accepted, harmless, name);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

const JOB = `  extra:
    name: extra
    runs-on: ubuntu-latest
    permissions:
      contents: read
    steps:
      - uses: actions/checkout@${Str.repeat(40)("a")}
        with:
          ref: \${{ github.event.pull_request.head.sha || github.sha }}
      - run: vp run extra
`;
const READS = {
  none: "",
  unused:
    "          EXTRA_RESULT: ${{ needs.extra.result }}\n        run: echo done\n",
  other:
    '          EXTRA_RESULT: ${{ needs.static.result }}\n        run: test "$EXTRA_RESULT" = success\n',
  full: '          EXTRA_RESULT: ${{ needs.extra.result }}\n        run: test "$EXTRA_RESULT" = success\n',
} as const;

it.effect(
  "locks a new job only when the ready job needs it and reads its result, and never against the old lock",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          needed: [true, false],
          reads: ["none", "unused", "other", "full"] as const,
        },
        prop: ({ needed, reads }) =>
          Effect.sync(() => {
            const edit = (find: string, replace: string) => (yaml: string) => {
              const parts = Str.split(find)(yaml);
              assert.strictEqual(parts.length, 2, find);
              return Arr.join(parts, replace);
            };
            const step =
              reads === "none"
                ? ""
                : `      - name: Confirm extra\n        env:\n${READS[reads]}`;
            const confirm =
              "      - name: Confirm all required checks passed\n";
            const needs =
              "needs: [select, static, packages, rust-check, rust, rust-cli, shards]";
            const workflow = edit(
              confirm,
              `${step}${confirm}`
            )(
              edit(
                needs,
                needed
                  ? "needs: [select, static, packages, rust-check, rust, rust-cli, shards, extra]"
                  : needs
              )(edit("  ready:\n", `${JOB}  ready:\n`)(REAL.workflow))
            );
            const raw = { ...REAL, workflow };
            const label = JSON.stringify({ needed, reads });
            const request = { raw, manifest: MANIFEST, add: ["job:extra"] };
            assert.isTrue(
              Result.isFailure(relock({ ...request, replace: [] })),
              label
            );
            const next = relock({ ...request, replace: ["job:ready"] });
            assert.strictEqual(
              Result.isSuccess(next),
              needed && reads === "full",
              label
            );
            assert.isFalse(lock(raw, MANIFEST, MANIFEST).accepted, label);
            if (Result.isSuccess(next)) {
              assert.isTrue(lock(raw, next.success).accepted, label);
              assert.isFalse(lock(raw, next.success, MANIFEST).accepted, label);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
