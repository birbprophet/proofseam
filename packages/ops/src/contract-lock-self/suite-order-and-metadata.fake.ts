import { assert, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import { relock } from "../workflow-observer.ts";
import { INVARIANTS, mutationOf, type Name, NAMES } from "./edits.fake.ts";
import {
  brokenBy,
  contractLockSelfOps,
  MANIFEST,
  REAL,
  remake,
  settled,
  TIMEOUT,
} from "./shared.fake.ts";

const { lock, mutate } = contractLockSelfOps;

const STEP_START = "\n      - ";
const jobSteps = (id: string) => {
  const [before, rest] = Str.split(`\n  ${id}:\n`)(REAL.workflow);
  assert.isDefined(rest);
  const end = /\n {2}[a-z-]+:\n/u.exec(rest)?.index ?? rest.length;
  const [head, ...steps] = Str.split(STEP_START)(
    Str.trimEnd(Str.slice(0, end)(rest))
  );
  const tail = Str.slice(end)(rest);
  return {
    steps,
    render: (next: ReadonlyArray<string>) =>
      `${before}\n  ${id}:\n${Arr.join([head, ...next], STEP_START)}${tail === "" ? "\n" : tail}`,
  };
};
const PAIRS = [
  ["rust", "Start installing", "Finish installing"],
  ["rust", "Finish installing", "Check Rust"],
  ["shards", "Start installing", "Finish installing"],
  ["shards", "Finish installing", "Prebuild Assay"],
  ["shards", "Prebuild Assay", "Dogfood"],
  ["shards", "Prebuild Assay", "Check formal models"],
  ["shards", "Prebuild Assay", "Check core MBT"],
  ["shards", "Prebuild Lean workspace", "Check Lean"],
] as const;

const METADATA = {
  oracleDigest: C.sha256Digest("other"),
  sourcePath: "other.yml",
  minAssertions: 2,
  description: "Other.",
  category: "security",
} as const satisfies Partial<C.LockedInvariantEntry>;

it.effect(
  "refuses to rewrite any field of an existing entry unless it is replaced",
  () =>
    Effect.gen(function* () {
      const verdict = yield* exhaustive({
        axes: {
          id: [
            "check:guard/semguard",
            "job:static",
            "ready-step-order",
            "script:dogfood",
            "step:shards/Dogfood",
            "task:rust:test",
          ],
          field: Rec.keys(METADATA),
          replace: ["none", "other", "own"] as const,
        },
        prop: ({ id, field, replace }) =>
          Effect.sync(() => {
            const manifest = remake({
              invariants: Arr.map(MANIFEST.invariants, (i) =>
                i.id === id ? { ...i, [field]: METADATA[field] } : i
              ),
            });
            const label = JSON.stringify({ id, field, replace });
            assert.notDeepEqual(manifest, MANIFEST, label);
            const next = relock({
              raw: REAL,
              manifest,
              add: [id],
              replace: {
                none: [],
                other: Arr.filter(INVARIANTS, (other) => other !== id),
                own: [id],
              }[replace],
            });
            if (replace === "own") {
              assert.deepStrictEqual(settled(next), MANIFEST, label);
              return;
            }
            assert.isTrue(Result.isFailure(next), label);
            if (Result.isFailure(next))
              assert.include(
                next.failure,
                `already locks another version of ${id}.`,
                label
              );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);

it.effect(
  "refuses every moved step, and never locks one that runs before what it depends on",
  () =>
    Effect.gen(function* () {
      const moves = Arr.flatMap(
        ["select", "static", "packages", "rust", "shards"] as const,
        (job) => {
          const count = jobSteps(job).steps.length;
          return Arr.flatMap(
            Arr.makeBy(count, (from) => from),
            (from) => Arr.makeBy(count, (to) => ({ job, from, to }))
          );
        }
      );
      let unlockable = 0;
      const verdict = yield* exhaustive({
        axes: { move: moves },
        prop: ({ move: { job, from, to } }) =>
          Effect.sync(() => {
            const { steps, render } = jobSteps(job);
            const moved = steps[from];
            assert.isDefined(moved);
            const rest = Arr.filter(steps, (_, i) => i !== from);
            const next = [...Arr.take(rest, to), moved, ...Arr.drop(rest, to)];
            const raw = { ...REAL, workflow: render(next) };
            const label = JSON.stringify({ job, from, to });
            const same = Arr.join(next, "") === Arr.join(steps, "");
            assert.strictEqual(same, from === to, label);
            assert.strictEqual(raw.workflow === REAL.workflow, same, label);
            const at = (name: string) =>
              Arr.map(next, Str.startsWith(`name: ${name}`)).indexOf(true);
            const ordered = Arr.every(
              PAIRS,
              ([id, before, after]) => id !== job || at(before) < at(after)
            );
            const checkoutFirst = Str.startsWith("uses: actions/checkout@")(
              next[0] ?? ""
            );
            const broken = brokenBy(lock(raw));
            assert.sameMembers(
              [...broken],
              [
                ...(same ? [] : [`job:${job}`]),
                ...(ordered ? [] : ["ready-step-order"]),
                ...(checkoutFirst ? [] : ["ready-tests-head"]),
              ],
              label
            );
            const request = { raw, manifest: MANIFEST, add: [] };
            assert.strictEqual(
              Result.isSuccess(relock({ ...request, replace: [] })),
              same,
              label
            );
            const relocked = relock({ ...request, replace: [`job:${job}`] });
            assert.strictEqual(
              Result.isSuccess(relocked),
              ordered && checkoutFirst,
              label
            );
            if (Result.isFailure(relocked)) {
              unlockable += 1;
            } else {
              assert.strictEqual(
                lock(raw, relocked.success, MANIFEST).accepted,
                same,
                label
              );
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      assert.isAbove(unlockable, 0);
      const repeated = yield* exhaustive({
        axes: {
          pair: PAIRS,
          copy: ["early", "late", "missing", "ordered"] as const,
        },
        prop: ({ pair: [job, before, after], copy }) =>
          Effect.sync(() => {
            const { steps, render } = jobSteps(job);
            const pick = (name: string) =>
              Arr.filter(steps, Str.startsWith(`name: ${name}`));
            const next = {
              early: [
                ...Arr.take(steps, 1),
                ...pick(after),
                ...Arr.drop(steps, 1),
              ],
              late: [...steps, ...pick(before)],
              ordered: Arr.flatMap(steps, (step) =>
                Str.startsWith(`name: ${before}`)(step) ? [step, step] : [step]
              ),
              missing: Arr.filter(
                steps,
                (step) => !Str.startsWith(`name: ${before}`)(step)
              ),
            }[copy];
            const raw = { ...REAL, workflow: render(next) };
            const label = JSON.stringify({ job, before, after, copy });
            const got = brokenBy(lock(raw));
            assert.strictEqual(
              Arr.contains(got, "ready-step-order"),
              copy !== "ordered",
              label
            );
            assert.strictEqual(
              Arr.contains(got, "ready-unique-steps"),
              copy !== "missing",
              label
            );
            for (const replace of [[], INVARIANTS])
              assert.isTrue(
                Result.isFailure(
                  relock({ raw, manifest: MANIFEST, add: [], replace })
                ),
                label
              );
          }),
      });
      assert.strictEqual(repeated._tag, "Passed", JSON.stringify(repeated));
      const { steps, render } = jobSteps("static");
      const unnamed = (command: string) => ({
        ...REAL,
        workflow: render([...steps, `run: ${command}`]),
      });
      const relocked = settled(
        relock({
          raw: unnamed("test -f ok"),
          manifest: MANIFEST,
          add: [],
          replace: ["job:static"],
        })
      );
      assert.isTrue(lock(unnamed("test -f ok"), relocked).accepted);
      assert.deepStrictEqual(
        [...brokenBy(lock(unnamed("echo done"), relocked))],
        ["job:static"]
      );
      const rustSteps = jobSteps("rust");
      const isFinish = Str.startsWith("name: Finish installing");
      const isStart = Str.startsWith("name: Start installing");
      const skipped = {
        ...REAL,
        workflow: rustSteps.render(
          Arr.flatMap(rustSteps.steps, (step) => {
            if (isFinish(step)) return [];
            return isStart(step)
              ? [...Arr.filter(rustSteps.steps, isFinish), step]
              : [step];
          })
        ),
      };
      assert.sameMembers(
        [...brokenBy(lock(skipped))],
        ["job:rust", "ready-step-order"]
      );
    }),
  TIMEOUT
);

it.effect(
  "refuses every combination that contains a weakening, even when it is locked again",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x232_0006,
        runs: 100,
        gen: (t) => Arr.makeBy(t.int(0, 4), () => t.pick(NAMES) ?? "timeout"),
        prop: (picked) =>
          Effect.sync(() => {
            let raw = REAL;
            const applied: Array<Name> = [];
            for (const name of Arr.dedupe(picked)) {
              const next = mutate(raw, name);
              if (next === undefined) continue;
              raw = next;
              applied.push(name);
            }
            const harmless = Arr.every(
              applied,
              (name) => mutationOf(name).breaks.length === 0
            );
            const label = Arr.join(applied, ", ");
            assert.strictEqual(lock(raw).accepted, harmless, label);
            for (const replace of [[], INVARIANTS]) {
              const relocked = relock({
                raw,
                manifest: MANIFEST,
                add: [],
                replace,
              });
              if (Result.isSuccess(relocked))
                assert.strictEqual(
                  lock(raw, relocked.success, MANIFEST).accepted,
                  harmless,
                  label
                );
              else assert.isFalse(harmless, label);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    }),
  TIMEOUT
);
