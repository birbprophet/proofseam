import { spawnSync } from "node:child_process";
import { mkdtempSync, realpathSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import { assert, it } from "@effect/vitest";
import { checkTape, exhaustive } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Result from "effect/Result";
import * as Str from "effect/String";

const SPOCK_BIN = join(
  realpathSync(
    join(import.meta.dirname, "../../../../node_modules/@milkenjoyer/formal")
  ),
  "../../spock-cli/vendor",
  `${process.platform}-${process.arch}`,
  process.platform === "win32" ? "spock.exe" : "spock"
);

const runSpockTraceRaw = (
  specSource: string,
  modelName: string,
  traceNdjson: string,
  complete = true
): { readonly status: number; readonly stdout: string } => {
  const dir = mkdtempSync(join(tmpdir(), "sct-trace-"));
  try {
    const specFile = join(dir, "model.spock");
    const traceFile = join(dir, "trace.jsonl");
    writeFileSync(specFile, specSource);
    writeFileSync(traceFile, traceNdjson);
    const args = [
      "trace",
      "--model",
      modelName,
      ...(complete ? ["--complete"] : []),
      "--json",
      specFile,
      traceFile,
    ];
    const res = spawnSync(SPOCK_BIN, args, {
      encoding: "utf8",
      timeout: 15000,
    });
    return { status: res.status ?? -1, stdout: res.stdout };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
};

const runSpockCheckRaw = (
  specSource: string,
  modelName: string
): { readonly status: number; readonly stdout: string } => {
  const dir = mkdtempSync(join(tmpdir(), "sct-check-"));
  try {
    const specFile = join(dir, "model.spock");
    writeFileSync(specFile, specSource);
    const res = spawnSync(
      SPOCK_BIN,
      ["check", "--model", modelName, "--no-cache", "--json", specFile],
      { encoding: "utf8", timeout: 15000 }
    );
    return { status: res.status ?? -1, stdout: res.stdout };
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
};

const makeCounterSpock = (cap: number, withGuarantees = false): string => {
  const guaranteesBlock = withGuarantees
    ? `\nfn cap_law() -> Temporal {\n    guarantees(\n        always(fn(s: State) { s.value >= 0 }),\n        always(fn(s: State) { s.value <= ${String(cap)} })\n    )\n}\n`
    : "";
  const propLine = withGuarantees ? "    properties = [cap_law];\n" : "";
  return Arr.join(
    [
      "struct State {",
      "    value: Int,",
      "    locked: Bool,",
      "}",
      "",
      "impl State {",
      "    action init() -> State {",
      "        State { value: 0, locked: false }",
      "    }",
      "",
      "    action inc(self) -> State",
      `        requires !self.locked && self.value < ${String(cap)}`,
      "        ensures result.value == self.value + 1",
      "    {",
      "        State { value: self.value + 1, locked: false }",
      "    }",
      "",
      "    action lock(self) -> State",
      "        requires !self.locked",
      "        ensures result.locked",
      "    {",
      "        State { value: self.value, locked: true }",
      "    }",
      "",
      "    action reset(self) -> State",
      "        requires self.locked",
      "        ensures result.value == 0 && !result.locked",
      "    {",
      "        State { value: 0, locked: false }",
      "    }",
      "",
      "    action next(self) -> State {",
      "        any {",
      `            { require !self.locked && self.value < ${String(cap)}; self.inc() },`,
      "            { require !self.locked; self.lock() },",
      "            { require self.locked; self.reset() },",
      "        }",
      "    }",
      "",
      "    fn in_bounds(self) -> Bool {",
      `        self.value >= 0 && self.value <= ${String(cap)}`,
      "    }",
      "",
      "    fn monotone_unlocked(self, next: State) -> Bool {",
      "        next.value >= self.value || self.locked",
      "    }",
      "}",
      guaranteesBlock,
      "model counter {",
      "    init = State::init;",
      "    next = State::next;",
      "    invariants = [State::in_bounds];",
      "    step_properties = [State::monotone_unlocked];",
      propLine,
      "    deadlock = false;",
      "    expect = ok;",
      "}",
      "",
    ],
    "\n"
  );
};

const CODE_PATH = "src/counter.ts";
const TEST_PATH = "src/counter.mbt.test.ts";
const SPEC_PATH = "formal/counter.spock";
const COMMIT_SHA = "1111111111111111111111111111111111111111";

const CODE_SOURCE = Arr.join(
  [
    "export function stepCounter(value: number, cap: number): number {",
    "  if (value >= cap) return value;",
    "  return value + 1;",
    "}",
    "",
    "export function helperCount(value: number): number {",
    "  return value;",
    "}",
    "",
  ],
  "\n"
);

const TEST_TITLE = "replays counter model steps against stepCounter";

const TEST_SOURCE = Arr.join(
  [
    'import { assert, it } from "@effect/vitest";',
    'import { stepCounter } from "./counter.ts";',
    "",
    `it("${TEST_TITLE}", () => {`,
    "  assert.strictEqual(stepCounter(0, 3), 1);",
    "});",
    "",
  ],
  "\n"
);

const BASE_SPEC_SOURCE = makeCounterSpock(3, false);
const BASE_STEPS: ReadonlyArray<C.SpecCodeTwinTraceStep> = [
  { action: "State::init", state: { value: 0, locked: false } },
  { action: "State::inc", state: { value: 1, locked: false } },
  { action: "State::lock", state: { value: 1, locked: true } },
  { action: "State::reset", state: { value: 0, locked: false } },
];

const formatOrFail = (
  steps: ReadonlyArray<C.SpecCodeTwinTraceStep>,
  complete: boolean
): string => {
  const res = C.formatSpockTraceNdjson({ steps, complete });
  if (Result.isFailure(res)) assert.fail(res.failure);
  return res.success;
};

const BASE_NDJSON = formatOrFail(BASE_STEPS, true);
const BASE_SPOCK_OUT = runSpockTraceRaw(
  BASE_SPEC_SOURCE,
  "counter",
  BASE_NDJSON,
  true
);
const BASE_CODE_DIGEST = (() => {
  const res = C.extractSpecCodeTwinSymbol({
    path: CODE_PATH,
    content: CODE_SOURCE,
    language: "typescript",
    symbol: "stepCounter",
  });
  if (Result.isFailure(res)) assert.fail(res.failure);
  return res.success.digest;
})();

const makeReport = (
  sources: ReadonlyArray<C.SpecCodeTwinSource>,
  overrides?: Partial<C.SpecCodeTwinTestReport> & {
    readonly assertion?: Partial<C.SpecCodeTwinAssertionResult>;
    readonly assertions?: ReadonlyArray<C.SpecCodeTwinAssertionResult>;
  }
): C.SpecCodeTwinTestReport => {
  const digests: Record<string, C.Sha256Digest> = {};
  for (const s of sources) {
    if ((s.path === CODE_PATH || s.path === TEST_PATH) && s.content !== null) {
      digests[s.path] = C.sha256Digest(s.content);
    }
  }
  const baseAssertion: C.SpecCodeTwinAssertionResult = {
    title: TEST_TITLE,
    status: "passed",
    numPassingAsserts: 1,
    retryCount: 0,
    invocations: 1,
    failureMessages: [],
    ...overrides?.assertion,
  };
  return {
    sourceDigests: overrides?.sourceDigests ?? digests,
    ...(overrides?.filtered === undefined
      ? {}
      : { filtered: overrides.filtered }),
    ...(overrides?.filterPattern === undefined
      ? {}
      : { filterPattern: overrides.filterPattern }),
    testResults: overrides?.testResults ?? [
      {
        name: TEST_PATH,
        status: "passed",
        assertionResults: overrides?.assertions ?? [baseAssertion],
      },
    ],
  };
};

const makeBaseSources = (): ReadonlyArray<C.SpecCodeTwinSource> => [
  { path: SPEC_PATH, content: BASE_SPEC_SOURCE },
  { path: CODE_PATH, content: CODE_SOURCE },
  { path: TEST_PATH, content: TEST_SOURCE },
];

const makeBaseSpec = (
  sources: ReadonlyArray<C.SpecCodeTwinSource>,
  withCommit = false
): C.SpecCodeTwinSpec => ({
  id: "counter-spec",
  specPath: SPEC_PATH,
  modelName: "counter",
  symbols: [
    {
      id: "step-counter",
      language: "typescript",
      path: CODE_PATH,
      symbol: "stepCounter",
      contentDigest: BASE_CODE_DIGEST,
      ...(withCommit ? { commit: COMMIT_SHA } : {}),
    },
  ],
  twinTestRef: {
    path: TEST_PATH,
    test: TEST_TITLE,
    requireAssertions: true,
    receiptFile: {
      filePath: TEST_PATH,
      status: "passed",
      totalTests: 1,
      passedTests: 1,
      failedTests: 0,
      skippedTests: 0,
      todoTests: 0,
      pendingTests: 0,
      executedAssertions: 1,
      assertionCount: 1,
      required: true,
    },
    report: makeReport(sources),
  },
  refinement: {
    traces: [
      {
        traceId: "main-trace",
        steps: BASE_STEPS,
        complete: true,
        exitCode: BASE_SPOCK_OUT.status,
        spockTraceJson: BASE_SPOCK_OUT.stdout,
        spockTraceDigest: C.sha256Digest(BASE_NDJSON),
      },
    ],
  },
});

const buildCompleteFixture = (): {
  readonly input: C.SpecCodeTwinInput;
  readonly sources: ReadonlyArray<C.SpecCodeTwinSource>;
  readonly gitState: C.SpecCodeTwinGitState;
} => {
  const sources = makeBaseSources();
  const baseSpec = makeBaseSpec(sources, true);
  const gitState: C.SpecCodeTwinGitState = {
    shallow: false,
    commits: [{ sha: COMMIT_SHA, present: true }],
    snapshots: [{ commit: COMMIT_SHA, path: CODE_PATH, content: CODE_SOURCE }],
  };

  const withCode = (content: string): ReadonlyArray<C.SpecCodeTwinSource> => [
    { path: SPEC_PATH, content: BASE_SPEC_SOURCE },
    { path: CODE_PATH, content },
    { path: TEST_PATH, content: TEST_SOURCE },
  ];
  const withTest = (content: string): ReadonlyArray<C.SpecCodeTwinSource> => [
    { path: SPEC_PATH, content: BASE_SPEC_SOURCE },
    { path: CODE_PATH, content: CODE_SOURCE },
    { path: TEST_PATH, content },
  ];
  const syncReportFor = (
    spec: C.SpecCodeTwinSpec,
    srcs: ReadonlyArray<C.SpecCodeTwinSource>
  ): C.SpecCodeTwinSpec => ({
    ...spec,
    twinTestRef: { ...spec.twinTestRef, report: makeReport(srcs) },
  });

  const changedCode = Str.replace("value + 1", "value + 2")(CODE_SOURCE);
  const changedSources = withCode(changedCode);
  const renamedCode = Str.replace(
    "function stepCounter",
    "function renamedCounter"
  )(CODE_SOURCE);
  const renamedSources = withCode(renamedCode);
  const movedFromCode =
    "export function helperCount(value: number): number { return value; }\n";
  const movedToPath = "src/counter-moved.ts";
  const movedSources: ReadonlyArray<C.SpecCodeTwinSource> = [
    { path: SPEC_PATH, content: BASE_SPEC_SOURCE },
    { path: CODE_PATH, content: movedFromCode },
    { path: movedToPath, content: CODE_SOURCE },
    { path: TEST_PATH, content: TEST_SOURCE },
  ];
  const deletedSources = withCode(movedFromCode);

  const missingTestSrc =
    'import { assert, it } from "@effect/vitest";\nit("other", () => { assert.strictEqual(1, 1); });\n';
  const missingTestSources = withTest(missingTestSrc);
  const repeatedTestSrc = `${TEST_SOURCE}\nit("${TEST_TITLE}", () => { assert.strictEqual(1, 1); });\n`;
  const repeatedTestSources = withTest(repeatedTestSrc);
  const skippedTestSrc = Str.replace(
    `it("${TEST_TITLE}"`,
    `it.skip("${TEST_TITLE}"`
  )(TEST_SOURCE);
  const skippedTestSources = withTest(skippedTestSrc);
  const focusedTestSrc = `${TEST_SOURCE}\nit.only("other", () => { assert.strictEqual(1, 1); });\n`;
  const focusedTestSources = withTest(focusedTestSrc);

  const reqFailSpock = Arr.join(
    [
      "struct State { value: Int, locked: Bool }",
      "impl State {",
      "    action init() -> State { State { value: 0, locked: false } }",
      "    action inc(self) -> State requires self.value < 0 { State { value: self.value + 1, locked: false } }",
      "    action next(self) -> State { self.inc() }",
      "}",
      "model counter { init = State::init; next = State::next; deadlock = false; expect = ok; }",
    ],
    "\n"
  );
  const reqFailSteps: ReadonlyArray<C.SpecCodeTwinTraceStep> = [
    { action: "State::init", state: { value: 0, locked: false } },
    { action: "State::inc", state: { value: 1, locked: false } },
  ];
  const reqFailNdjson = formatOrFail(reqFailSteps, true);
  const reqFailOut = runSpockTraceRaw(
    reqFailSpock,
    "counter",
    reqFailNdjson,
    true
  );

  const ensFailSpock = Arr.join(
    [
      "struct State { value: Int, locked: Bool }",
      "impl State {",
      "    action init() -> State { State { value: 0, locked: false } }",
      "    action inc(self) -> State requires true ensures result.value > self.value { State { value: self.value, locked: false } }",
      "    action next(self) -> State { self.inc() }",
      "}",
      "model counter { init = State::init; next = State::next; deadlock = false; expect = ok; }",
    ],
    "\n"
  );
  const ensFailSteps: ReadonlyArray<C.SpecCodeTwinTraceStep> = [
    { action: "State::init", state: { value: 0, locked: false } },
    { action: "State::inc", state: { value: 0, locked: false } },
  ];
  const ensFailNdjson = formatOrFail(ensFailSteps, true);
  const ensFailOut = runSpockTraceRaw(
    ensFailSpock,
    "counter",
    ensFailNdjson,
    true
  );

  const invFailSpock = Arr.join(
    [
      "struct State { value: Int, locked: Bool }",
      "impl State {",
      "    action init() -> State { State { value: 0, locked: false } }",
      "    action inc(self) -> State { State { value: 9, locked: false } }",
      "    action next(self) -> State { self.inc() }",
      "    fn in_bounds(self) -> Bool { self.value <= 3 }",
      "}",
      "model counter { init = State::init; next = State::next; invariants = [State::in_bounds]; deadlock = false; expect = ok; }",
    ],
    "\n"
  );
  const invFailSteps: ReadonlyArray<C.SpecCodeTwinTraceStep> = [
    { action: "State::init", state: { value: 0, locked: false } },
    { action: "State::inc", state: { value: 9, locked: false } },
  ];
  const invFailNdjson = formatOrFail(invFailSteps, true);
  const invFailOut = runSpockTraceRaw(
    invFailSpock,
    "counter",
    invFailNdjson,
    true
  );

  const guarFailSpock = Arr.join(
    [
      "struct State { value: Int, locked: Bool }",
      "impl State {",
      "    action init() -> State { State { value: 0, locked: false } }",
      "    action inc(self) -> State { State { value: 9, locked: false } }",
      "    action next(self) -> State { self.inc() }",
      "}",
      "fn cap_law() -> Temporal { guarantees(always(fn(s: State) { s.value <= 3 }), always(fn(s: State) { s.value <= 3 })) }",
      "model counter { init = State::init; next = State::next; properties = [cap_law]; deadlock = false; expect = ok; }",
    ],
    "\n"
  );
  const guarFailCheck = runSpockCheckRaw(guarFailSpock, "counter");

  const unknownSteps: ReadonlyArray<C.SpecCodeTwinTraceStep> = [
    { action: "State::init", state: { value: 0, locked: false } },
    { action: "State::bogus", state: { value: 1, locked: false } },
  ];
  const unknownNdjson = formatOrFail(unknownSteps, true);
  const unknownOut = runSpockTraceRaw(
    BASE_SPEC_SOURCE,
    "counter",
    unknownNdjson,
    true
  );

  const divergedSteps: ReadonlyArray<C.SpecCodeTwinTraceStep> = [
    { action: "State::init", state: { value: 0, locked: false } },
    { action: "State::inc", state: { value: 99, locked: false } },
  ];
  const divergedNdjson = formatOrFail(divergedSteps, true);
  const divergedOut = runSpockTraceRaw(
    BASE_SPEC_SOURCE,
    "counter",
    divergedNdjson,
    true
  );

  const staleDigest = C.sha256Digest("stale-source");

  const plantedControls: ReadonlyArray<C.SpecCodeTwinPlantedControl> = [
    {
      controlId: "ctrl-symbol-changed",
      targetRule: "symbol-changed",
      baselineSpecId: baseSpec.id,
      mutatedSpec: syncReportFor(baseSpec, changedSources),
      mutatedSources: changedSources,
    },
    {
      controlId: "ctrl-symbol-renamed",
      targetRule: "symbol-renamed",
      baselineSpecId: baseSpec.id,
      mutatedSpec: syncReportFor(baseSpec, renamedSources),
      mutatedSources: renamedSources,
    },
    {
      controlId: "ctrl-symbol-moved",
      targetRule: "symbol-moved",
      baselineSpecId: baseSpec.id,
      mutatedSpec: syncReportFor(baseSpec, movedSources),
      mutatedSources: movedSources,
    },
    {
      controlId: "ctrl-symbol-deleted",
      targetRule: "symbol-deleted",
      baselineSpecId: baseSpec.id,
      mutatedSpec: syncReportFor(baseSpec, deletedSources),
      mutatedSources: deletedSources,
    },
    {
      controlId: "ctrl-commit-content-mismatch",
      targetRule: "commit-content-mismatch",
      baselineSpecId: baseSpec.id,
      mutatedSpec: baseSpec,
      mutatedGitState: {
        shallow: false,
        commits: [{ sha: COMMIT_SHA, present: true }],
        snapshots: [
          { commit: COMMIT_SHA, path: CODE_PATH, content: changedCode },
        ],
      },
    },
    {
      controlId: "ctrl-shallow-clone",
      targetRule: "shallow-clone",
      baselineSpecId: baseSpec.id,
      mutatedSpec: baseSpec,
      mutatedGitState: {
        shallow: true,
        commits: [{ sha: COMMIT_SHA, present: true }],
        snapshots: [
          { commit: COMMIT_SHA, path: CODE_PATH, content: CODE_SOURCE },
        ],
      },
    },
    {
      controlId: "ctrl-missing-commit",
      targetRule: "missing-commit",
      baselineSpecId: baseSpec.id,
      mutatedSpec: baseSpec,
      mutatedGitState: {
        shallow: false,
        commits: [{ sha: COMMIT_SHA, present: false }],
        snapshots: [],
      },
    },
    {
      controlId: "ctrl-twin-test-missing",
      targetRule: "twin-test-missing",
      baselineSpecId: baseSpec.id,
      mutatedSpec: syncReportFor(baseSpec, missingTestSources),
      mutatedSources: missingTestSources,
    },
    {
      controlId: "ctrl-twin-test-repeated",
      targetRule: "twin-test-repeated",
      baselineSpecId: baseSpec.id,
      mutatedSpec: syncReportFor(baseSpec, repeatedTestSources),
      mutatedSources: repeatedTestSources,
    },
    {
      controlId: "ctrl-twin-test-skipped",
      targetRule: "twin-test-skipped",
      baselineSpecId: baseSpec.id,
      mutatedSpec: syncReportFor(baseSpec, skippedTestSources),
      mutatedSources: skippedTestSources,
    },
    {
      controlId: "ctrl-twin-test-focused",
      targetRule: "twin-test-focused",
      baselineSpecId: baseSpec.id,
      mutatedSpec: syncReportFor(baseSpec, focusedTestSources),
      mutatedSources: focusedTestSources,
    },
    {
      controlId: "ctrl-twin-test-filtered",
      targetRule: "twin-test-filtered",
      baselineSpecId: baseSpec.id,
      mutatedSpec: {
        ...baseSpec,
        twinTestRef: {
          ...baseSpec.twinTestRef,
          report: makeReport(sources, { filtered: true }),
        },
      },
    },
    {
      controlId: "ctrl-twin-test-retried",
      targetRule: "twin-test-retried",
      baselineSpecId: baseSpec.id,
      mutatedSpec: {
        ...baseSpec,
        twinTestRef: {
          ...baseSpec.twinTestRef,
          report: makeReport(sources, { assertion: { retryCount: 1 } }),
        },
      },
    },
    {
      controlId: "ctrl-twin-test-stale",
      targetRule: "twin-test-stale",
      baselineSpecId: baseSpec.id,
      mutatedSpec: {
        ...baseSpec,
        twinTestRef: {
          ...baseSpec.twinTestRef,
          report: makeReport(sources, {
            sourceDigests: {
              [CODE_PATH]: staleDigest,
              [TEST_PATH]: C.sha256Digest(TEST_SOURCE),
            },
          }),
        },
      },
    },
    {
      controlId: "ctrl-twin-test-receipt-violation",
      targetRule: "twin-test-receipt-violation",
      baselineSpecId: baseSpec.id,
      mutatedSpec: {
        ...baseSpec,
        twinTestRef: {
          ...baseSpec.twinTestRef,
          receiptFile: {
            ...baseSpec.twinTestRef.receiptFile,
            executedAssertions: 0,
            assertionCount: 0,
          },
        },
      },
    },
    {
      controlId: "ctrl-unsupported-spock-version",
      targetRule: "unsupported-spock-version",
      baselineSpecId: baseSpec.id,
      mutatedSpec: baseSpec,
      mutatedSpockVersion: "0.20.9",
    },
    {
      controlId: "ctrl-empty-trace",
      targetRule: "empty-trace",
      baselineSpecId: baseSpec.id,
      mutatedSpec: {
        ...baseSpec,
        refinement: {
          traces: [{ traceId: "empty", steps: [], complete: true }],
        },
      },
    },
    {
      controlId: "ctrl-truncated-trace",
      targetRule: "truncated-trace",
      baselineSpecId: baseSpec.id,
      mutatedSpec: {
        ...baseSpec,
        refinement: {
          traces: [{ traceId: "cutoff", steps: BASE_STEPS, complete: false }],
        },
      },
    },
    {
      controlId: "ctrl-unknown-action",
      targetRule: "unknown-action",
      baselineSpecId: baseSpec.id,
      mutatedSpec: {
        ...baseSpec,
        refinement: {
          traces: [
            {
              traceId: "unknown-act",
              steps: unknownSteps,
              complete: true,
              exitCode: unknownOut.status,
              spockTraceJson: unknownOut.stdout,
              spockTraceDigest: C.sha256Digest(unknownNdjson),
            },
          ],
        },
      },
    },
    {
      controlId: "ctrl-spock-timeout",
      targetRule: "spock-timeout",
      baselineSpecId: baseSpec.id,
      mutatedSpec: {
        ...baseSpec,
        refinement: {
          traces: [
            {
              traceId: "timed-out",
              steps: BASE_STEPS,
              complete: true,
              timedOut: true,
            },
          ],
        },
      },
    },
    {
      controlId: "ctrl-refinement-requires-failed",
      targetRule: "refinement-requires-failed",
      baselineSpecId: baseSpec.id,
      mutatedSpec: {
        ...baseSpec,
        refinement: {
          traces: [
            {
              traceId: "req-fail",
              steps: reqFailSteps,
              complete: true,
              exitCode: reqFailOut.status,
              spockTraceJson: reqFailOut.stdout,
              spockTraceDigest: C.sha256Digest(reqFailNdjson),
            },
          ],
        },
      },
      mutatedSources: [{ path: SPEC_PATH, content: reqFailSpock }],
    },
    {
      controlId: "ctrl-refinement-ensures-failed",
      targetRule: "refinement-ensures-failed",
      baselineSpecId: baseSpec.id,
      mutatedSpec: {
        ...baseSpec,
        refinement: {
          traces: [
            {
              traceId: "ens-fail",
              steps: ensFailSteps,
              complete: true,
              exitCode: ensFailOut.status,
              spockTraceJson: ensFailOut.stdout,
              spockTraceDigest: C.sha256Digest(ensFailNdjson),
            },
          ],
        },
      },
      mutatedSources: [{ path: SPEC_PATH, content: ensFailSpock }],
    },
    {
      controlId: "ctrl-refinement-invariant-failed",
      targetRule: "refinement-invariant-failed",
      baselineSpecId: baseSpec.id,
      mutatedSpec: {
        ...baseSpec,
        refinement: {
          traces: [
            {
              traceId: "inv-fail",
              steps: invFailSteps,
              complete: true,
              exitCode: invFailOut.status,
              spockTraceJson: invFailOut.stdout,
              spockTraceDigest: C.sha256Digest(invFailNdjson),
            },
          ],
        },
      },
      mutatedSources: [{ path: SPEC_PATH, content: invFailSpock }],
    },
    {
      controlId: "ctrl-refinement-guarantee-failed",
      targetRule: "refinement-guarantee-failed",
      baselineSpecId: baseSpec.id,
      mutatedSpec: {
        ...baseSpec,
        refinement: {
          traces: baseSpec.refinement.traces,
          spockCheckJson: guarFailCheck.stdout,
        },
      },
      mutatedSources: [{ path: SPEC_PATH, content: guarFailSpock }],
    },
    {
      controlId: "ctrl-refinement-diverged",
      targetRule: "refinement-diverged",
      baselineSpecId: baseSpec.id,
      mutatedSpec: {
        ...baseSpec,
        refinement: {
          traces: [
            {
              traceId: "div-trace",
              steps: divergedSteps,
              complete: true,
              exitCode: divergedOut.status,
              spockTraceJson: divergedOut.stdout,
              spockTraceDigest: C.sha256Digest(divergedNdjson),
            },
          ],
        },
      },
    },
  ];

  const input: C.SpecCodeTwinInput = {
    schemaVersion: C.SPEC_CODE_TWIN_SCHEMA_VERSION,
    seamId: "counter-twin-seam",
    spockVersion: C.SUPPORTED_SPOCK_VERSION,
    specs: [baseSpec],
    plantedControls,
  };

  return { input, sources, gitState };
};

const codesOf = (v: C.SpecCodeTwinVerdict): ReadonlyArray<string> =>
  Arr.dedupe(Arr.map(v.findings, (f) => f.code));

it.effect(
  "verifies complete spec-code-twin fixture with one isolated planted control per rule",
  () =>
    Effect.sync(() => {
      const fx = buildCompleteFixture();
      const verdict = C.evaluateSpecCodeTwinSeam(fx);
      assert.isTrue(verdict.accepted, JSON.stringify(verdict.findings));
      assert.strictEqual(verdict.scopeNote, C.SPEC_CODE_TWIN_SCOPE_NOTE);
      assert.strictEqual(verdict.counts.specs, 1);
      assert.strictEqual(verdict.counts.symbols, 1);
      assert.strictEqual(verdict.counts.twinTests, 1);
      assert.strictEqual(verdict.counts.traces, 1);
      assert.strictEqual(
        verdict.counts.plantedControls,
        C.SPEC_CODE_TWIN_RULES.length
      );
      assert.strictEqual(
        verdict.counts.totalChecked,
        4 + C.SPEC_CODE_TWIN_RULES.length
      );
      assert.strictEqual(verdict.counts.findings, 0);
      assert.strictEqual(verdict.counts.refusals, 0);
      assert.isTrue(verdict.couldNotCheck.length >= 1);

      const replay = C.evaluateSpecCodeTwinSeam(fx);
      assert.strictEqual(replay.verdictDigest, verdict.verdictDigest);

      const roundtrip = C.evaluateSpecCodeTwinSeamJson({
        inputJson: JSON.stringify(fx.input),
        sources: fx.sources,
        gitState: fx.gitState,
      });
      assert.isTrue(roundtrip.accepted);
      assert.strictEqual(roundtrip.verdictDigest, verdict.verdictDigest);
      assert.deepStrictEqual(
        C.specCodeTwinSourcePaths(fx.input).includes(SPEC_PATH),
        true
      );
      assert.deepStrictEqual(
        C.specCodeTwinSourcePaths(fx.input).includes(CODE_PATH),
        true
      );
      assert.deepStrictEqual(
        C.specCodeTwinSourcePaths(fx.input).includes(TEST_PATH),
        true
      );
    })
);

it.effect(
  "refuses missing, duplicate, no-op, unnoticed, and misattributed planted controls",
  () =>
    Effect.sync(() => {
      const fx = buildCompleteFixture();
      const firstCtrl = fx.input.plantedControls[0];
      assert.isDefined(firstCtrl);
      const baseSpec = fx.input.specs[0];
      assert.isDefined(baseSpec);

      const missing = C.evaluateSpecCodeTwinSeam({
        ...fx,
        input: {
          ...fx.input,
          plantedControls: Arr.drop(fx.input.plantedControls, 1),
        },
      });
      assert.isFalse(missing.accepted);
      assert.include(codesOf(missing), "missing-planted-control");

      const dupId = C.evaluateSpecCodeTwinSeam({
        ...fx,
        input: {
          ...fx.input,
          plantedControls: [...fx.input.plantedControls, { ...firstCtrl }],
        },
      });
      assert.isFalse(dupId.accepted);
      assert.include(codesOf(dupId), "duplicate-planted-control");

      const dupPayload = C.evaluateSpecCodeTwinSeam({
        ...fx,
        input: {
          ...fx.input,
          plantedControls: [
            ...fx.input.plantedControls,
            { ...firstCtrl, controlId: "ctrl-dup-payload" },
          ],
        },
      });
      assert.isFalse(dupPayload.accepted);
      assert.include(codesOf(dupPayload), "duplicate-planted-control");

      const noop = C.evaluateSpecCodeTwinSeam({
        ...fx,
        input: {
          ...fx.input,
          plantedControls: Arr.map(fx.input.plantedControls, (c, i) => {
            if (i !== 0) return c;
            const { mutatedSources: _m, ...rest } = c;
            return { ...rest, mutatedSpec: baseSpec };
          }),
        },
      });
      assert.isFalse(noop.accepted);
      assert.include(codesOf(noop), "noop-planted-control");

      const unnoticed = C.evaluateSpecCodeTwinSeam({
        ...fx,
        input: {
          ...fx.input,
          plantedControls: Arr.map(fx.input.plantedControls, (c, i) => {
            if (i !== 0) return c;
            const { mutatedSources: _m, ...rest } = c;
            return {
              ...rest,
              mutatedSpec: { ...baseSpec, id: "unnoticed-spec" },
            };
          }),
        },
      });
      assert.isFalse(unnoticed.accepted);
      assert.include(codesOf(unnoticed), "unnoticed-planted-control");

      const misattr = C.evaluateSpecCodeTwinSeam({
        ...fx,
        input: {
          ...fx.input,
          plantedControls: Arr.map(fx.input.plantedControls, (c, i) =>
            i === 0 ? { ...c, targetRule: "symbol-deleted" } : c
          ),
        },
      });
      assert.isFalse(misattr.accepted);
      assert.include(codesOf(misattr), "misattributed-planted-control");
    })
);

it.effect(
  "refines generated counter models with real Spock 0.21.0 and catches single-change mutations",
  () =>
    Effect.gen(function* () {
      const fx = buildCompleteFixture();
      const baseSpec = fx.input.specs[0];
      assert.isDefined(baseSpec);
      const reached = new Set<string>();

      const verdict = yield* checkTape({
        seed: 0x66501,
        runs: 18,
        gen: (t) => {
          const cap = t.int(1, 3);
          const incCount = t.int(1, cap);
          const mutation =
            t.pick([
              "clean",
              "wrong-value",
              "wrong-order",
              "unknown-action",
              "missing-end",
              "stale-report",
            ]) ?? "clean";
          return { cap, incCount, mutation };
        },
        prop: ({ cap, incCount, mutation }) =>
          Effect.sync(() => {
            reached.add(mutation);
            const spockSrc = makeCounterSpock(cap, false);
            const steps: Array<C.SpecCodeTwinTraceStep> = [
              { action: "State::init", state: { value: 0, locked: false } },
            ];
            let v = 0;
            for (let i = 0; i < incCount; i += 1) {
              v += 1;
              steps.push({
                action: "State::inc",
                state: { value: v, locked: false },
              });
            }
            let complete = true;
            let expectCode: string | undefined;
            const sources: ReadonlyArray<C.SpecCodeTwinSource> = [
              { path: SPEC_PATH, content: spockSrc },
              { path: CODE_PATH, content: CODE_SOURCE },
              { path: TEST_PATH, content: TEST_SOURCE },
            ];
            let report = makeReport(sources);

            if (mutation === "wrong-value") {
              const last = steps[steps.length - 1];
              if (last !== undefined) {
                steps[steps.length - 1] = {
                  ...last,
                  state: { value: v + 1, locked: false },
                };
              }
              expectCode = "refinement-diverged";
            } else if (mutation === "wrong-order") {
              steps.push({
                action: "State::reset",
                state: { value: 0, locked: false },
              });
              expectCode = "refinement-diverged";
            } else if (mutation === "unknown-action") {
              steps.push({
                action: "State::noop",
                state: { value: v, locked: false },
              });
              expectCode = "unknown-action";
            } else if (mutation === "missing-end") {
              complete = false;
              expectCode = "truncated-trace";
            } else if (mutation === "stale-report") {
              report = makeReport(sources, {
                sourceDigests: {
                  [CODE_PATH]: C.sha256Digest("changed-earlier"),
                  [TEST_PATH]: C.sha256Digest(TEST_SOURCE),
                },
              });
              expectCode = "twin-test-stale";
            }

            const ndjson = formatOrFail(steps, complete);
            const spockOut = runSpockTraceRaw(
              spockSrc,
              "counter",
              ndjson,
              true
            );
            const baseSym = baseSpec.symbols[0];
            assert.isDefined(baseSym);
            const { commit: _c, ...symNoCommit } = baseSym;
            const spec: C.SpecCodeTwinSpec = {
              ...baseSpec,
              symbols: [symNoCommit],
              twinTestRef: { ...baseSpec.twinTestRef, report },
              refinement: {
                traces: [
                  {
                    traceId: `gen-${String(cap)}-${String(incCount)}-${mutation}`,
                    steps,
                    complete,
                    exitCode: spockOut.status,
                    spockTraceJson: spockOut.stdout,
                    spockTraceDigest: C.sha256Digest(ndjson),
                  },
                ],
              },
            };
            const res = C.evaluateSpecCodeTwinSeam({
              input: {
                schemaVersion: C.SPEC_CODE_TWIN_SCHEMA_VERSION,
                seamId: "gen-check",
                spockVersion: C.SUPPORTED_SPOCK_VERSION,
                specs: [spec],
                plantedControls: [],
              },
              sources,
            });
            if (expectCode === undefined) {
              assert.deepStrictEqual(
                Arr.filter(
                  codesOf(res),
                  (c) => c !== "missing-planted-control"
                ),
                []
              );
              const cov = res.modelCoverage[0];
              assert.isDefined(cov);

              assert.include(cov.unusedActions, "State::lock");
              assert.include(cov.unusedActions, "State::reset");
              assert.include(cov.unusedRules, "State::lock::requires");
              assert.include(cov.unusedRules, "State::reset::ensures");
            } else {
              assert.include(codesOf(res), expectCode);
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed");
      assert.strictEqual(reached.has("clean"), true);
      assert.strictEqual(reached.has("wrong-value"), true);
      assert.strictEqual(reached.has("wrong-order"), true);
      assert.strictEqual(reached.has("unknown-action"), true);
      assert.strictEqual(reached.has("missing-end"), true);
      assert.strictEqual(reached.has("stale-report"), true);
    })
);

it.effect(
  "extracts TS, JS, Rust, and Lean symbols structurally and rejects unparseable sources",
  () =>
    Effect.gen(function* () {
      const cases = [
        {
          language: "typescript" as const,
          path: "src/mod.ts",
          symbol: "calcFee",
          valid:
            "export function calcFee(x: number): number { return x + 1; }\n",
          changed:
            "export function calcFee(x: number): number { return x + 2; }\n",
          renamed:
            "export function calcFeeRenamed(x: number): number { return x + 1; }\n",
          broken: "export function calcFee( { return 1;\n",
        },
        {
          language: "javascript" as const,
          path: "src/mod.js",
          symbol: "Vault.open",
          valid: "export class Vault { open() { return 1; } }\n",
          changed: "export class Vault { open() { return 2; } }\n",
          renamed: "export class Vault { openRenamed() { return 1; } }\n",
          broken: "export class Vault { open( }\n",
        },
        {
          language: "rust" as const,
          path: "rust/src/lib.rs",
          symbol: "Pool::deposit",
          valid:
            "pub struct Pool;\nimpl Pool { pub fn deposit(&self, x: u64) -> u64 { x + 1 } }\n",
          changed:
            "pub struct Pool;\nimpl Pool { pub fn deposit(&self, x: u64) -> u64 { x + 2 } }\n",
          renamed:
            "pub struct Pool;\nimpl Pool { pub fn deposit_v2(&self, x: u64) -> u64 { x + 1 } }\n",
          broken: 'pub fn deposit( { let s = "unterminated;\n',
        },
        {
          language: "lean" as const,
          path: "lean/Model.lean",
          symbol: "Core.stepFn",
          valid:
            "namespace Core\ndef stepFn (x : Nat) : Nat := x + 1\nend Core\n",
          changed:
            "namespace Core\ndef stepFn (x : Nat) : Nat := x + 2\nend Core\n",
          renamed:
            "namespace Core\ndef stepFnNew (x : Nat) : Nat := x + 1\nend Core\n",
          broken: "/- unterminated comment\ndef stepFn := 1\n",
        },
      ] as const;

      const verdict = yield* exhaustive({
        axes: { idx: [0, 1, 2, 3] },
        prop: ({ idx }) =>
          Effect.sync(() => {
            const tc = cases[idx];
            assert.isDefined(tc);
            const a = C.extractSpecCodeTwinSymbol({
              path: tc.path,
              content: tc.valid,
              language: tc.language,
              symbol: tc.symbol,
            });
            const b = C.extractSpecCodeTwinSymbol({
              path: tc.path,
              content: tc.changed,
              language: tc.language,
              symbol: tc.symbol,
            });
            const renamedSymMap = {
              typescript: "calcFeeRenamed",
              javascript: "Vault.openRenamed",
              rust: "Pool::deposit_v2",
              lean: "Core.stepFnNew",
            } as const;
            const renamedSym = renamedSymMap[tc.language];
            const r = C.extractSpecCodeTwinSymbol({
              path: tc.path,
              content: tc.renamed,
              language: tc.language,
              symbol: renamedSym,
            });
            const bad = C.extractSpecCodeTwinSymbol({
              path: tc.path,
              content: tc.broken,
              language: tc.language,
              symbol: tc.symbol,
            });
            assert.isTrue(Result.isSuccess(a), tc.language);
            assert.isTrue(Result.isSuccess(b), tc.language);
            assert.isTrue(Result.isSuccess(r), tc.language);
            assert.isTrue(Result.isFailure(bad), tc.language);
            if (
              Result.isSuccess(a) &&
              Result.isSuccess(b) &&
              Result.isSuccess(r)
            ) {
              assert.notStrictEqual(
                a.success.digest,
                b.success.digest,
                tc.language
              );
              assert.strictEqual(
                a.success.digest,
                r.success.digest,
                tc.language
              );
            }
          }),
      });
      assert.strictEqual(verdict._tag, "Passed");
    })
);

it.effect(
  "enforces guarantees check via spock check, strict JSON, empty declaration, unread source, and version range",
  () =>
    Effect.sync(() => {
      const fx = buildCompleteFixture();
      const baseSpec = fx.input.specs[0];
      assert.isDefined(baseSpec);
      const baseSym = baseSpec.symbols[0];
      assert.isDefined(baseSym);
      const { commit: _c, ...symNoCommit } = baseSym;

      assert.isTrue(C.isSupportedSpockVersion("0.21.0"));
      assert.isTrue(C.isSupportedSpockVersion("spock 0.21.0"));
      assert.isTrue(C.isSupportedSpockVersion("0.21.9"));
      assert.isFalse(C.isSupportedSpockVersion("0.20.9"));
      assert.isFalse(C.isSupportedSpockVersion("0.22.0"));
      assert.isFalse(C.isSupportedSpockVersion("0.21.0-alpha.1"));
      assert.isFalse(C.isSupportedSpockVersion("invalid"));

      const emptyDecl = C.evaluateSpecCodeTwinSeam({
        input: {
          schemaVersion: C.SPEC_CODE_TWIN_SCHEMA_VERSION,
          seamId: "empty",
          spockVersion: C.SUPPORTED_SPOCK_VERSION,
          specs: [],
          plantedControls: [],
        },
        sources: fx.sources,
      });
      assert.isFalse(emptyDecl.accepted);
      assert.include(codesOf(emptyDecl), "empty-declaration");

      const unread = C.evaluateSpecCodeTwinSeam({
        input: { ...fx.input, plantedControls: [] },
        sources: [
          { path: SPEC_PATH, content: BASE_SPEC_SOURCE },
          { path: CODE_PATH, content: null },
          { path: TEST_PATH, content: TEST_SOURCE },
        ],
      });
      assert.isFalse(unread.accepted);
      assert.include(codesOf(unread), "unresolved-source");

      const guarSpock = makeCounterSpock(3, true);
      const guarSources: ReadonlyArray<C.SpecCodeTwinSource> = [
        { path: SPEC_PATH, content: guarSpock },
        { path: CODE_PATH, content: CODE_SOURCE },
        { path: TEST_PATH, content: TEST_SOURCE },
      ];
      const guarCheck = runSpockCheckRaw(guarSpock, "counter");
      const guarSpecMissingCheck: C.SpecCodeTwinSpec = {
        ...baseSpec,
        symbols: [symNoCommit],
        twinTestRef: {
          ...baseSpec.twinTestRef,
          report: makeReport(guarSources),
        },
        refinement: {
          traces: baseSpec.refinement.traces,
        },
      };
      const missingCheckVerdict = C.evaluateSpecCodeTwinSeam({
        input: {
          ...fx.input,
          specs: [guarSpecMissingCheck],
          plantedControls: [],
        },
        sources: guarSources,
      });
      assert.include(
        codesOf(missingCheckVerdict),
        "refinement-guarantees-unchecked"
      );

      const withCheckVerdict = C.evaluateSpecCodeTwinSeam({
        input: {
          ...fx.input,
          specs: [
            {
              ...guarSpecMissingCheck,
              refinement: {
                traces: baseSpec.refinement.traces,
                spockCheckJson: guarCheck.stdout,
              },
            },
          ],
          plantedControls: [],
        },
        sources: guarSources,
      });
      assert.notInclude(
        codesOf(withCheckVerdict),
        "refinement-guarantees-unchecked"
      );
      assert.include(
        withCheckVerdict.modelCoverage[0]?.exercisedRules ?? [],
        "cap_law"
      );

      const dupJson = C.evaluateSpecCodeTwinSeamJson({
        inputJson: '{"seamId":"a","seamId":"b"}',
        sources: fx.sources,
      });
      assert.isFalse(dupJson.accepted);
      assert.include(codesOf(dupJson), "invalid-input");

      const protoJson = C.evaluateSpecCodeTwinSeamJson({
        inputJson: '{"schemaVersion":"spec-code-twin-seam/1","__proto__":{}}',
        sources: fx.sources,
      });
      assert.isFalse(protoJson.accepted);
      assert.include(codesOf(protoJson), "invalid-input");

      const baseOnlyRes = C.evaluateSpecCodeTwinSeam({
        input: {
          ...fx.input,
          specs: [
            {
              ...baseSpec,
              symbols: [symNoCommit],
              twinTestRef: {
                ...baseSpec.twinTestRef,
                report: makeReport(fx.sources),
              },
            },
          ],
          plantedControls: [],
        },
        sources: fx.sources,
      });
      assert.notInclude(codesOf(baseOnlyRes), "shallow-clone");
      assert.notInclude(codesOf(baseOnlyRes), "missing-commit");
    })
);
