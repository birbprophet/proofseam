import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

const SHA = "11d5960a326750d5838078e36cf38b85af677262";
export const PATH = ".github/workflows/ci.yml";
export const SETUP = ".github/actions/setup";
export const INNER = ".github/actions/inner";
export const REUSED = ".github/workflows/reused.yml";

const LOCAL_STEP = `      - uses: ./${SETUP}\n`;
const REUSED_JOB = `  reused:\n    uses: ./${REUSED}\n`;
export const FILES = {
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
export type Files = Readonly<Record<keyof typeof FILES, string>>;
export const LOCATION = {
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
export const GATE_JOB = "    needs: [prepare]\n";
const PREPARE_JOB = "  prepare:\n";
const run = (command: string) => `        run: ${command}\n`;
export const CONDITION: ReadonlyArray<Code> = ["unpinned-condition"];
export const IGNORED: ReadonlyArray<Code> = ["unpinned-continue-on-error"];
export const NEUTRAL: ReadonlyArray<Code> = ["neutralized-gate-command"];
const NEUTRAL_PINNED: ReadonlyArray<Code> = [
  "workflow-pin-mismatch",
  ...NEUTRAL,
];
const TRIGGERS: ReadonlyArray<Code> = ["unpinned-triggers"];
export const MISMATCH: Code = "workflow-pin-mismatch";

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

export const NAMES = Rec.keys(EDITS) as ReadonlyArray<Name>;
export const LOCAL_NAMES = Rec.keys(LOCAL_EDITS) as ReadonlyArray<LocalName>;
export const editOf = (name: Name | LocalName): Edit =>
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

export const settled = <A, E>(result: Result.Result<A, E>): A =>
  Result.isFailure(result)
    ? assert.fail(JSON.stringify(result.failure))
    : result.success;
export const localFiles = (files: Files) => ({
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
export const codesOf = (verdict: C.ContractLockVerdict) =>
  Arr.dedupe(Arr.map(verdict.violations, (v) => v.code));

export const PLAIN: Files = {
  ...FILES,
  workflow: Str.replace(
    REUSED_JOB,
    ""
  )(Str.replace(LOCAL_STEP, "")(FILES.workflow)),
};
export const FLOOR_RULE: C.WorkflowContractRule = {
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
export const floorLock = () => manifestOf(FLOOR_RULE);
export const pinnedRule = () => settled(C.lockWorkflow(sourceOf(FILES)));

const without = (
  rule: C.WorkflowContractRule,
  change: (pins: C.WorkflowPins) => C.WorkflowPins
): C.WorkflowContractRule => ({
  ...rule,
  ...(rule.pins === undefined ? {} : { pins: change(rule.pins) }),
});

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
export const observedOf = (
  entries: ReadonlyArray<C.LockedInvariantEntry>
): ReadonlyArray<C.ObservedInvariant> =>
  Arr.map(entries, ({ id, oracleDigest }) => ({
    id,
    oracleDigest,
    assertions: 1,
    passed: true,
  }));

export const other = C.sha256Digest("other");

export const workflowPinsOps = {
  applied,
  apply,
  evaluate,
  invariant,
  manifestOf,
  sourceOf,
  without,
};
