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
  editOf,
  FILES,
  FLOOR_RULE,
  floorLock,
  NAMES,
  observedOf,
  other,
  PATH,
  pinnedRule,
  PLAIN,
  settled,
  workflowPinsOps,
} from "./fixtures.fake.ts";

const { applied, evaluate, invariant, manifestOf, sourceOf, without } =
  workflowPinsOps;

export const runInvariantStandsInForCondition = () =>
  Effect.gen(function* () {
    const covers = {
      stepConditional: "step:gate/Test",
      jobConditional: "job:gate",
      stepNever: "step:gate/Test",
      jobNever: "job:gate",
      stepIgnored: "step:gate/Test",
    } as const;
    const verdict = yield* exhaustive({
      axes: {
        name: Rec.keys(covers),
        cover: [
          "own",
          "other",
          "otherSource",
          "otherCategory",
          "failing",
        ] as const,
      },
      prop: ({ name, cover }) =>
        Effect.sync(() => {
          const files = applied(PLAIN, name);
          const entry = {
            own: invariant(covers[name]),
            failing: invariant(covers[name]),
            other: invariant("step:gate/Report"),
            otherSource: invariant(covers[name], {
              sourcePath: "package.json",
            }),
            otherCategory: invariant(covers[name], { category: "security" }),
          }[cover];
          const manifest = manifestOf(FLOOR_RULE, [entry]);
          const got = evaluate(files, manifest, {
            observedInvariants: Arr.map(observedOf([entry]), (o) => ({
              ...o,
              passed: cover !== "failing",
            })),
          });
          const label = JSON.stringify({ name, cover, got });
          const stands = cover === "own" && Str.endsWith("Conditional")(name);
          assert.strictEqual(got.accepted, stands, label);
          const base = manifestOf(FLOOR_RULE);
          const widened = C.diffContractLockManifests({
            base,
            head: manifest,
          });
          assert.strictEqual(
            widened.accepted,
            cover === "otherSource" || cover === "otherCategory",
            label
          );
          assert.isTrue(
            C.diffContractLockManifests({ base: manifest, head: manifest })
              .accepted
          );
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });

type Change = (pins: C.WorkflowPins) => C.WorkflowPins;
const LOOSER = {
  triggers: (p) => ({ ...p, triggersDigest: other }),
  context: (p) => ({ ...p, contextDigest: other }),
  jobDropped: (p) => ({ ...p, jobs: Arr.drop(p.jobs, 1) }),
  jobDigest: (p) => ({
    ...p,
    jobs: Arr.map(p.jobs, (j) => ({ ...j, digest: other })),
  }),
  jobCondition: (p) => ({
    ...p,
    jobs: Arr.map(p.jobs, (j) => ({ ...j, if: "github.actor == 'x'" })),
  }),
  jobIgnored: (p) => ({
    ...p,
    jobs: Arr.map(p.jobs, (j) => ({ ...j, continueOnError: true })),
  }),
  stepAllowed: (p) => ({
    ...p,
    steps: [
      { job: "gate", stepName: "Report", digest: other, continueOnError: true },
      ...p.steps,
    ],
  }),
  stepDropped: (p) => ({ ...p, steps: [] }),
  localDropped: (p) => ({ ...p, localActions: Arr.drop(p.localActions, 1) }),
  localDigest: (p) => ({
    ...p,
    localActions: Arr.map(p.localActions, (l) => ({ ...l, digest: other })),
  }),
} satisfies Record<string, Change>;
const TIGHTER = {
  same: (p) => p,
  otherJob: (p) => ({
    ...p,
    jobs: [...p.jobs, { job: "zeta", digest: other, if: "always()" }],
  }),
  strictStep: (p) => ({
    ...p,
    steps: [{ job: "gate", stepName: "Again", digest: other }, ...p.steps],
  }),
  moreLocal: (p) => ({
    ...p,
    localActions: [...p.localActions, { path: "zeta", digest: other }],
  }),
} satisfies Record<string, Change>;

export const runBaseLockRefusesWidenedPins = () =>
  Effect.gen(function* () {
    const FLOOR = floorLock();
    const files = applied(FILES, "stepConditional");
    const rule = settled(C.lockWorkflow(sourceOf(files)));
    const base = manifestOf(rule);
    const changes = { ...LOOSER, ...TIGHTER };
    const completedLooser = new Set<string>();
    const completedTighter = new Set<string>();
    const verdict = yield* exhaustive({
      axes: { name: Rec.keys(changes) },
      prop: ({ name }) =>
        Effect.sync(() => {
          const change: Change = changes[name];
          const head = manifestOf(without(rule, change));
          const diff = C.diffContractLockManifests({ base, head });
          const tighter = Arr.some(Rec.keys(TIGHTER), (kept) => kept === name);
          assert.strictEqual(diff.accepted, tighter, name);
          if (!tighter) {
            assert.deepStrictEqual(codesOf(diff), ["workflow-lock-weakened"]);
            completedLooser.add(name);
          } else {
            completedTighter.add(name);
          }
          assert.strictEqual(
            head.manifestDigest === base.manifestDigest,
            name === "same",
            name
          );
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    assert.sameMembers([...completedLooser], Rec.keys(LOOSER));
    assert.sameMembers([...completedTighter], Rec.keys(TIGHTER));
    const { pins: _, ...unpinned } = rule;
    assert.isFalse(
      C.diffContractLockManifests({ base, head: manifestOf(unpinned) }).accepted
    );
    const first = yield* exhaustive({
      axes: { name: NAMES },
      prop: ({ name }) =>
        Effect.sync(() => {
          const next = applied(PLAIN, name);
          const pinned = C.pinWorkflow({
            source: sourceOf(next, true),
            rule: FLOOR_RULE,
          });
          const got = evaluate(next, manifestOf(settled(pinned)), {
            baseManifest: FLOOR,
          });
          assert.strictEqual(
            got.accepted,
            editOf(name).floor.length === 0,
            name
          );
        }),
    });
    assert.strictEqual(first._tag, "Passed", JSON.stringify(first));
    const adopted = evaluate(
      FILES,
      manifestOf(
        settled(C.pinWorkflow({ source: sourceOf(FILES), rule: FLOOR_RULE }))
      ),
      { baseManifest: FLOOR }
    );
    assert.deepStrictEqual([...adopted.violations], []);
  });

export const runPinsSortedUniqueAndSelectStep = () =>
  Effect.gen(function* () {
    const PINNED_RULE = pinnedRule();
    const { pins } = PINNED_RULE;
    assert.isDefined(pins);
    const pin = { job: "gate", stepName: "Test", digest: other };
    const refused = {
      jobs: { ...pins, jobs: Arr.reverse(pins.jobs) },
      steps: { ...pins, steps: [pin, pin] },
      local: { ...pins, localActions: Arr.reverse(pins.localActions) },
      selector: { ...pins, steps: [{ job: "gate", digest: other }] },
    } satisfies Record<string, C.WorkflowPins>;
    const verdict = yield* exhaustive({
      axes: { name: Rec.keys(refused) },
      prop: ({ name }) =>
        Effect.sync(() => {
          const made = C.makeContractLockManifest({
            workflows: [{ ...PINNED_RULE, pins: refused[name] }],
          });
          assert.isTrue(Result.isFailure(made), name);
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });

export const runLockedSourceMustExistOnDisk = (seed: number) =>
  Effect.gen(function* () {
    const verdict = yield* checkTape({
      seed,
      runs: 200,
      gen: (t) => ({
        present: Arr.filter(["a.ts", "b.ts", PATH], () => t.int(0, 2) > 0),
        locked: t.pick(["a.ts", "b.ts"] as const) ?? "a.ts",
        stray: t.pick([undefined, "a.ts", "b.ts"] as const),
        named: t.int(0, 1) === 1,
      }),
      prop: ({ present, locked, stray, named }) =>
        Effect.sync(() => {
          const entry = invariant("inv", { sourcePath: locked });
          const manifest = settled(
            C.makeContractLockManifest({ invariants: [entry] })
          );
          const got = C.evaluateContractLock({
            manifest,
            sourcePaths: present,
            observedInvariants: [
              ...Arr.map(observedOf([entry]), (o) => ({
                ...o,
                ...(named ? { sourcePath: locked } : {}),
              })),
              ...(stray === undefined
                ? []
                : [
                    {
                      id: "stray",
                      oracleDigest: other,
                      sourcePath: stray,
                      passed: true,
                    },
                  ]),
            ],
          });
          const exists = Arr.every(
            [locked, ...(stray === undefined ? [] : [stray])],
            (file) => Arr.contains(present, file)
          );
          assert.strictEqual(got.accepted, exists);
          assert.deepStrictEqual(
            codesOf(got),
            exists ? [] : ["locked-source-missing"]
          );
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
  });
