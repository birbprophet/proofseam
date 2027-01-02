import { assert } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import {
  codesOf,
  CONDITION,
  editOf,
  FILES,
  type Files,
  FLOOR_RULE,
  floorLock,
  GATE_JOB,
  IGNORED,
  INNER,
  LOCAL_NAMES,
  localFiles,
  LOCATION,
  MISMATCH,
  NAMES,
  NEUTRAL,
  pinnedRule,
  PLAIN,
  REUSED,
  settled,
  SETUP,
  workflowPinsOps,
} from "./fixtures.fake.ts";

const { applied, apply, evaluate, manifestOf, sourceOf, without } =
  workflowPinsOps;

export const runUnpinnedLockFloor = () =>
  Effect.gen(function* () {
    const FLOOR = floorLock();
    assert.deepStrictEqual([...evaluate(PLAIN, FLOOR).violations], []);
    const verdict = yield* exhaustive({
      axes: { name: NAMES },
      prop: ({ name }) =>
        Effect.sync(() => {
          const got = evaluate(applied(PLAIN, name), FLOOR);
          assert.sameMembers(codesOf(got), [...editOf(name).floor], name);
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    for (const ordered of [
      { requiredGateSteps: [] },
      {
        requiredGateSteps: [],
        requiredStepOrder: [
          {
            job: "gate",
            sequence: [{ runIncludes: "make test" }, { stepName: "Report" }],
          },
        ] as const,
      },
    ]) {
      const manifest = manifestOf({ ...FLOOR_RULE, ...ordered });
      const got = evaluate(applied(PLAIN, "swallowed"), manifest);
      assert.sameMembers(
        codesOf(got),
        "requiredStepOrder" in ordered ? [...NEUTRAL] : []
      );
    }
    assert.sameMembers(codesOf(evaluate(FILES, FLOOR)), [
      "unpinned-local-action",
    ]);
    const explicit = applied(PLAIN, "stepIgnored");
    const harmless = {
      ...explicit,
      workflow: Str.replace(
        "continue-on-error: true",
        "continue-on-error: false"
      )(explicit.workflow),
    };
    assert.isTrue(evaluate(harmless, FLOOR).accepted);
  });

export const runPinnedLockRefusesChanges = (seed: number) =>
  Effect.gen(function* () {
    const PINNED_RULE = pinnedRule();
    const PINNED = manifestOf(PINNED_RULE);
    assert.deepStrictEqual([...evaluate(FILES, PINNED).violations], []);
    assert.deepStrictEqual(
      Arr.map(PINNED_RULE.pins?.localActions ?? [], (l) => l.path),
      [INNER, SETUP, REUSED]
    );
    const single = yield* exhaustive({
      axes: { name: [...NAMES, ...LOCAL_NAMES] },
      prop: ({ name }) =>
        Effect.sync(() => {
          const got = codesOf(evaluate(applied(FILES, name), PINNED));
          assert.sameMembers(got, [...editOf(name).pinned], name);
        }),
    });
    assert.strictEqual(single._tag, "Passed", JSON.stringify(single));
    const several = yield* checkTape({
      seed,
      runs: 300,
      gen: (t) =>
        Arr.makeBy(
          t.int(0, 4),
          () => t.pick([...NAMES, ...LOCAL_NAMES]) ?? "swallowed"
        ),
      prop: (names) =>
        Effect.sync(() => {
          const files = Arr.reduce(
            names,
            FILES as Files,
            (current, name) => apply(current, name) ?? current
          );
          const same = Arr.every(
            Rec.keys(FILES),
            (key) => files[key] === FILES[key]
          );
          const label = Arr.join(names, ", ");
          assert.strictEqual(evaluate(files, PINNED).accepted, same, label);
        }),
    });
    assert.strictEqual(several._tag, "Passed", JSON.stringify(several));
    for (const missing of Rec.keys(LOCATION)) {
      const kept = Rec.filter(
        localFiles(FILES),
        (_, file) => file !== LOCATION[missing]
      );
      assert.isFalse(
        evaluate(FILES, PINNED, { localFiles: kept }).accepted,
        missing
      );
    }
    for (const change of [
      ["timeout", GATE_JOB, `${GATE_JOB}    timeout-minutes: 3\n`],
      ["name", "name: ci\n", "name: other\n"],
    ] as const) {
      const workflow = Str.replace(change[1], change[2])(FILES.workflow);
      assert.notStrictEqual(workflow, FILES.workflow);
      assert.isTrue(
        evaluate({ ...FILES, workflow }, PINNED).accepted,
        change[0]
      );
    }
  });

export const runConditionsAndContinueOnError = () =>
  Effect.gen(function* () {
    const cases = [
      "stepIgnored",
      "stepIgnoredByExpression",
      "jobIgnored",
      "stepConditional",
      "jobConditional",
      "stepNever",
      "stepNeverByExpression",
      "jobNeverByExpression",
      "jobNever",
      "neededJobNever",
    ] as const;
    const allows = [true, false] as const;
    const completedLocked = new Set<string>();
    const completedRefused = new Set<string>();
    const verdict = yield* exhaustive({
      axes: { name: cases, allow: allows },
      prop: ({ name, allow }) =>
        Effect.sync(() => {
          const key = `${name}:${String(allow)}`;
          const files = applied(FILES, name);
          const locked = C.lockWorkflow(sourceOf(files, allow));
          const ignores = Str.includes("Ignored")(name);
          const never = Str.includes("Never")(name);
          assert.strictEqual(
            Result.isSuccess(locked),
            never ? false : allow || !ignores,
            name
          );
          if (Result.isSuccess(locked)) {
            const rule = locked.success;
            assert.isTrue(evaluate(files, manifestOf(rule)).accepted, name);
            assert.isFalse(evaluate(FILES, manifestOf(rule)).accepted, name);
            const hidden = without(rule, (pins) => ({
              ...pins,
              jobs: Arr.map(pins.jobs, ({ job, digest }) => ({
                job,
                digest,
              })),
              steps: Arr.map(pins.steps, ({ job, stepName = "", digest }) => ({
                job,
                stepName,
                digest,
              })),
            }));
            assert.sameMembers(
              codesOf(evaluate(files, manifestOf(hidden))),
              ignores ? [...IGNORED] : [...CONDITION],
              name
            );
            completedLocked.add(key);
          } else {
            completedRefused.add(key);
          }
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    const expectedLocked = Arr.flatMap(cases, (name) =>
      Arr.flatMap(allows, (allow) => {
        const ignores = Str.includes("Ignored")(name);
        const never = Str.includes("Never")(name);
        return (never ? false : allow || !ignores)
          ? [`${name}:${String(allow)}`]
          : [];
      })
    );
    const expectedRefused = Arr.flatMap(cases, (name) =>
      Arr.flatMap(allows, (allow) => {
        const ignores = Str.includes("Ignored")(name);
        const never = Str.includes("Never")(name);
        return (never ? false : allow || !ignores)
          ? []
          : [`${name}:${String(allow)}`];
      })
    );
    assert.sameMembers([...completedLocked], expectedLocked);
    assert.sameMembers([...completedRefused], expectedRefused);
    const files = applied(FILES, "stepConditional");
    const alone = manifestOf(
      without(settled(C.lockWorkflow(sourceOf(files))), (pins) => ({
        ...pins,
        jobs: [],
      }))
    );
    assert.isTrue(evaluate(files, alone).accepted);
    const extended = {
      ...files,
      workflow: Str.replace(
        "run: make test",
        "run: make test extra"
      )(files.workflow),
    };
    assert.sameMembers(codesOf(evaluate(extended, alone)), [
      MISMATCH,
      ...CONDITION,
    ]);
  });
