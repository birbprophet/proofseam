import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

const SHA = "11d5960a326750d5838078e36cf38b85af677262";
const PATH = ".github/workflows/ci.yml";
const SETUP = ".github/actions/setup";
const INNER = ".github/actions/inner";
const REUSED = ".github/workflows/reused.yml";

const LOCAL_STEP = `      - uses: ./${SETUP}\n`;
const REUSED_JOB = `  reused:\n    uses: ./${REUSED}\n`;
const FILES = {
  workflow: `name: ci
on:
  pull_request: {}
  push:
    branches: [main]
permissions: { contents: read }
env:
  LEVEL: "1"
jobs:
${REUSED_JOB}  prepare:
    runs-on: ubuntu-latest
    steps:
      - run: make prepare
  gate:
    needs: [prepare]
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@${SHA}
${LOCAL_STEP}      - name: Test
        run: make test
      - name: Report
        run: make report
`,
  action: `name: setup
runs:
  using: composite
  steps:
    - uses: ./${INNER}/
    - uses: actions/cache@${SHA}
    - run: ./install.sh
      shell: bash
`,
  script: "make install\n",
  inner: `name: inner
runs:
  using: composite
  steps:
    - run: make inner
      shell: bash
`,
  reused: `on: workflow_call
jobs:
  scan:
    runs-on: ubuntu-latest
    steps:
      - run: make scan
`,
} as const;
type Files = Readonly<Record<keyof typeof FILES, string>>;
const LOCATION = {
  action: `${SETUP}/action.yml`,
  script: `${SETUP}/install.sh`,
  inner: `${INNER}/action.yaml`,
  reused: REUSED,
} as const;

type Code = C.ContractLockViolationCode;
interface Edit {
  readonly file: keyof Files;
  readonly find: string;
  readonly replace: string;
  readonly floor: ReadonlyArray<Code>;
  readonly pinned: ReadonlyArray<Code>;
}
const edit = (
  file: keyof Files,
  find: string,
  replace: string,
  floor: ReadonlyArray<Code>,
  pinned: ReadonlyArray<Code> = ["workflow-pin-mismatch"]
): Edit => ({ file, find, replace, floor, pinned });
const step = (extra: string) => `        run: make test\n        ${extra}\n`;
const TEST = "        run: make test\n";
const GATE_JOB = "    needs: [prepare]\n";
const PREPARE_JOB = "  prepare:\n";
const run = (command: string) => `        run: ${command}\n`;
const CONDITION: ReadonlyArray<Code> = ["unpinned-condition"];
const IGNORED: ReadonlyArray<Code> = ["unpinned-continue-on-error"];
const NEUTRAL: ReadonlyArray<Code> = ["neutralized-gate-command"];
const NEUTRAL_PINNED: ReadonlyArray<Code> = [
  "workflow-pin-mismatch",
  ...NEUTRAL,
];
const TRIGGERS: ReadonlyArray<Code> = ["unpinned-triggers"];
const MISMATCH: Code = "workflow-pin-mismatch";

const EDITS = {
  stepIgnored: edit(
    "workflow",
    TEST,
    step("continue-on-error: true"),
    IGNORED,
    [MISMATCH, ...IGNORED]
  ),
  stepIgnoredByExpression: edit(
    "workflow",
    TEST,
    step("continue-on-error: ${{ github.event_name == 'push' }}"),
    IGNORED,
    [MISMATCH, ...IGNORED]
  ),
  jobIgnored: edit(
    "workflow",
    GATE_JOB,
    `${GATE_JOB}    continue-on-error: true\n`,
    IGNORED,
    [MISMATCH, ...IGNORED]
  ),
  stepNever: edit("workflow", TEST, step("if: false"), CONDITION, [
    MISMATCH,
    ...CONDITION,
  ]),
  stepNeverByExpression: edit(
    "workflow",
    TEST,
    step("if: ${{ 1 == 2 }}"),
    CONDITION,
    [MISMATCH, ...CONDITION]
  ),
  jobNeverByExpression: edit(
    "workflow",
    GATE_JOB,
    `${GATE_JOB}    if: github.ref == 'x' && 'a' == 'b'\n`,
    CONDITION,
    [MISMATCH, ...CONDITION]
  ),
  stepConditional: edit(
    "workflow",
    TEST,
    step("if: github.actor == 'nobody'"),
    CONDITION,
    [MISMATCH, ...CONDITION]
  ),
  jobNever: edit(
    "workflow",
    GATE_JOB,
    `${GATE_JOB}    if: \${{ false }}\n`,
    CONDITION,
    [MISMATCH, ...CONDITION]
  ),
  jobConditional: edit(
    "workflow",
    GATE_JOB,
    `${GATE_JOB}    if: github.ref == 'refs/heads/none'\n`,
    CONDITION,
    [MISMATCH, ...CONDITION]
  ),
  neededJobNever: edit(
    "workflow",
    PREPARE_JOB,
    `${PREPARE_JOB}    if: false\n`,
    CONDITION,
    [MISMATCH, ...CONDITION]
  ),
  manualOnly: edit(
    "workflow",
    "  pull_request: {}\n  push:\n    branches: [main]\n",
    "  workflow_dispatch: {}\n",
    TRIGGERS
  ),
  noTriggers: edit(
    "workflow",
    "on:\n  pull_request: {}\n  push:\n    branches: [main]\n",
    "",
    TRIGGERS
  ),
  filteredTriggers: edit(
    "workflow",
    "  pull_request: {}\n",
    "  pull_request: { paths: [docs] }\n",
    []
  ),
  swallowed: edit(
    "workflow",
    TEST,
    run("make test || true"),
    NEUTRAL,
    NEUTRAL_PINNED
  ),
  echoed: edit(
    "workflow",
    TEST,
    run("echo make test"),
    NEUTRAL,
    NEUTRAL_PINNED
  ),
  unreachable: edit(
    "workflow",
    TEST,
    "        run: |\n          exit 0\n          make test\n",
    NEUTRAL,
    NEUTRAL_PINNED
  ),
  piped: edit(
    "workflow",
    TEST,
    run("make test | cat"),
    NEUTRAL,
    NEUTRAL_PINNED
  ),
  replaced: edit(
    "workflow",
    TEST,
    run("make nothing"),
    ["missing-required-gate"],
    [MISMATCH]
  ),
  customShell: edit(
    "workflow",
    TEST,
    step('shell: "true {0}"'),
    ["unpinned-shell"],
    [MISMATCH, "unpinned-shell"]
  ),
  jobShell: edit(
    "workflow",
    GATE_JOB,
    `${GATE_JOB}    defaults: { run: { shell: "bash {0} || true" } }\n`,
    ["unpinned-shell"],
    [MISMATCH, "unpinned-shell"]
  ),
  workflowShell: edit(
    "workflow",
    "env:\n",
    'defaults: { run: { shell: "true {0}" } }\nenv:\n',
    ["unpinned-shell"]
  ),
  environment: edit("workflow", 'LEVEL: "1"', "BASH_ENV: hook.sh", []),
  appended: edit("workflow", TEST, run("make test extra"), []),
  otherStep: edit("workflow", "run: make report", "run: make nothing", []),
  ignoredOtherStep: edit(
    "workflow",
    "        run: make report\n",
    "        run: make report\n        continue-on-error: true\n",
    [],
    [MISMATCH, ...IGNORED]
  ),
} as const satisfies Record<string, Edit>;
type Name = keyof typeof EDITS;

const LOCAL_EDITS = {
  gutted: edit(
    "action",
    "    - run: ./install.sh\n",
    "    - run: echo skipped\n",
    []
  ),
  guttedScript: edit("script", "make install", "true", []),
  guttedInner: edit("inner", "make inner", "true", []),
  guttedWorkflow: edit("reused", "make scan", "true", []),
  mutableAction: edit(
    "action",
    `cache@${SHA}`,
    "cache@v4",
    [],
    [MISMATCH, "unpinned-action-sha"]
  ),
  droppedUse: edit("workflow", LOCAL_STEP, "", []),
  otherUse: edit(
    "workflow",
    LOCAL_STEP,
    "      - uses: ./.github/actions/absent\n",
    [],
    [MISMATCH, "local-action-missing"]
  ),
  escapingUse: edit(
    "workflow",
    LOCAL_STEP,
    "      - uses: ./../outside\n",
    [],
    [MISMATCH, "local-action-missing", "unpinned-action-sha"]
  ),
  unreadable: edit(
    "action",
    "name: setup",
    "name: &x setup",
    [],
    [MISMATCH, "local-action-missing"]
  ),
  newUse: edit(
    "inner",
    "    - run: make inner\n      shell: bash\n",
    "    - uses: ./.github/actions/setup\n",
    []
  ),
} as const satisfies Record<string, Edit>;
type LocalName = keyof typeof LOCAL_EDITS;

const NAMES = Rec.keys(EDITS) as ReadonlyArray<Name>;
const LOCAL_NAMES = Rec.keys(LOCAL_EDITS) as ReadonlyArray<LocalName>;
const editOf = (name: Name | LocalName): Edit =>
  ({ ...EDITS, ...LOCAL_EDITS })[name];

const apply = (files: Files, name: Name | LocalName): Files | undefined => {
  const { file, find, replace } = editOf(name);
  const parts = Str.split(find)(files[file]);
  return parts.length === 2
    ? { ...files, [file]: Arr.join(parts, replace) }
    : undefined;
};
const applied = (files: Files, name: Name | LocalName): Files =>
  apply(files, name) ?? assert.fail(`${name} does not apply`);

const settled = <A, E>(result: Result.Result<A, E>): A =>
  Result.isFailure(result)
    ? assert.fail(JSON.stringify(result.failure))
    : result.success;
const localFiles = (files: Files) => ({
  [LOCATION.action]: files.action,
  [LOCATION.script]: files.script,
  [LOCATION.inner]: files.inner,
  [LOCATION.reused]: files.reused,
});
const sourceOf = (files: Files, allowContinueOnError = false) => ({
  id: "ci",
  path: PATH,
  yaml: files.workflow,
  localFiles: localFiles(files),
  allowContinueOnError,
});
const manifestOf = (
  rule: C.WorkflowContractRule,
  invariants: ReadonlyArray<C.LockedInvariantEntry> = []
) => settled(C.makeContractLockManifest({ workflows: [rule], invariants }));
const evaluate = (
  files: Files,
  manifest: C.ContractLockManifest,
  extra: Partial<C.ContractLockGateInput> = {}
) =>
  C.evaluateContractLock({
    manifest,
    workflows: { [PATH]: files.workflow },
    localFiles: localFiles(files),
    ...extra,
  });
const codesOf = (verdict: C.ContractLockVerdict) =>
  Arr.dedupe(Arr.map(verdict.violations, (v) => v.code));

const PLAIN: Files = {
  ...FILES,
  workflow: Str.replace(
    REUSED_JOB,
    ""
  )(Str.replace(LOCAL_STEP, "")(FILES.workflow)),
};
const FLOOR_RULE: C.WorkflowContractRule = {
  id: "ci",
  path: PATH,
  maxPermissions: { contents: "read" },
  requireExplicitWorkflowPermissions: true,
  requireExplicitJobPermissions: false,
  requiredConcurrencyGroupPatterns: [],
  requirePinnedActionShas: true,
  requiredJobs: [],
  requiredGateSteps: [
    { job: "gate", stepName: "Test", runIncludes: "make test" },
  ],
};
const floorLock = () => manifestOf(FLOOR_RULE);
const pinnedRule = () => settled(C.lockWorkflow(sourceOf(FILES)));

it.effect(
  "an unpinned lock refuses skipped, ignored, neutralized, and untriggered gates",
  () =>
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
    }),
  30_000
);

it.effect(
  "a pinned lock refuses every change to triggers, jobs, steps, and local actions",
  () =>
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
        seed: 0x256_0002,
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
    }),
  30_000
);

const without = (
  rule: C.WorkflowContractRule,
  change: (pins: C.WorkflowPins) => C.WorkflowPins
): C.WorkflowContractRule => ({
  ...rule,
  ...(rule.pins === undefined ? {} : { pins: change(rule.pins) }),
});

it.effect(
  "conditions and continue-on-error pass only when the lock spells them out",
  () =>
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
      const verdict = yield* exhaustive({
        axes: { name: cases, allow: [true, false] },
        prop: ({ name, allow }) =>
          Effect.sync(() => {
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
                steps: Arr.map(
                  pins.steps,
                  ({ job, stepName = "", digest }) => ({
                    job,
                    stepName,
                    digest,
                  })
                ),
              }));
              assert.sameMembers(
                codesOf(evaluate(files, manifestOf(hidden))),
                ignores ? [...IGNORED] : [...CONDITION],
                name
              );
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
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
    }),
  30_000
);

const invariant = (
  id: string,
  over: Partial<C.LockedInvariantEntry> = {}
): C.LockedInvariantEntry => ({
  id,
  category: "workflow",
  oracleDigest: C.sha256Digest(id),
  sourcePath: PATH,
  minAssertions: 1,
  description: id,
  ...over,
});
const observedOf = (
  entries: ReadonlyArray<C.LockedInvariantEntry>
): ReadonlyArray<C.ObservedInvariant> =>
  Arr.map(entries, ({ id, oracleDigest }) => ({
    id,
    oracleDigest,
    assertions: 1,
    passed: true,
  }));

it.effect(
  "an invariant stands in for a condition pin only on its own job or step, and never for a dead one",
  () =>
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
    }),
  30_000
);

const other = C.sha256Digest("other");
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

it.effect(
  "a base lock refuses dropped, changed, or widened pins, and first pins that admit what it refused",
  () =>
    Effect.gen(function* () {
      const FLOOR = floorLock();
      const files = applied(FILES, "stepConditional");
      const rule = settled(C.lockWorkflow(sourceOf(files)));
      const base = manifestOf(rule);
      const changes = { ...LOOSER, ...TIGHTER };
      const verdict = yield* exhaustive({
        axes: { name: Rec.keys(changes) },
        prop: ({ name }) =>
          Effect.sync(() => {
            const change: Change = changes[name];
            const head = manifestOf(without(rule, change));
            const diff = C.diffContractLockManifests({ base, head });
            const tighter = Arr.some(
              Rec.keys(TIGHTER),
              (kept) => kept === name
            );
            assert.strictEqual(diff.accepted, tighter, name);
            if (!tighter)
              assert.deepStrictEqual(codesOf(diff), ["workflow-lock-weakened"]);
            assert.strictEqual(
              head.manifestDigest === base.manifestDigest,
              name === "same",
              name
            );
          }),
      });
      assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      const { pins: _, ...unpinned } = rule;
      assert.isFalse(
        C.diffContractLockManifests({ base, head: manifestOf(unpinned) })
          .accepted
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
    }),
  30_000
);

it.effect(
  "pins are sorted, unique, and select a step",
  () =>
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
    }),
  30_000
);

it.effect(
  "a locked or observed source file must be among the files found on disk",
  () =>
    Effect.gen(function* () {
      const verdict = yield* checkTape({
        seed: 0x256_0003,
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
    }),
  30_000
);
