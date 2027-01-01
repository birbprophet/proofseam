import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";

export const BASE_FILE_A: C.TestReceiptFileEntry = {
  filePath: "src/a.test.ts",
  status: "passed",
  totalTests: 3,
  passedTests: 3,
  failedTests: 0,
  skippedTests: 0,
  todoTests: 0,
  pendingTests: 0,
  executedAssertions: 5,
  assertionCount: 5,
  required: true,
};

export const BASE_FILE_B: C.TestReceiptFileEntry = {
  filePath: "src/b.test.ts",
  status: "passed",
  totalTests: 2,
  passedTests: 2,
  failedTests: 0,
  skippedTests: 0,
  todoTests: 0,
  pendingTests: 0,
  executedAssertions: 4,
};

export const BASE_INPUT: C.TestReceiptIntegrityInput = {
  schemaVersion: C.TEST_RECEIPT_INTEGRITY_SCHEMA_VERSION,
  receiptId: "ci-receipt-1",
  parserPolicy: {
    minExecutedPassedTests: 1,
    minExecutedAssertions: 1,
    requireExecutedCountsOnPassed: true,
  },
  workerPool: {
    isolate: false,
    sharedWorker: true,
  },
  requiredFiles: ["src/a.test.ts", "src/b.test.ts"],
  files: [BASE_FILE_A, BASE_FILE_B],
  hygiene: [
    {
      filePath: "src/a.test.ts",
      inlineSource:
        'import { afterEach, expect, it, vi } from "vitest";\nit("x", () => { vi.stubGlobal("fetch", () => null); expect(1).toBe(1); });\nafterEach(() => { vi.unstubAllGlobals(); vi.resetModules(); });\n',
    },
    {
      filePath: "src/b.test.ts",
      inlineSource:
        'import { afterAll, expect, it, vi } from "vitest";\nvi.mock("./dep");\nit("y", () => { expect(2).toBe(2); });\nafterAll(() => { vi.doUnmock("./dep"); vi.resetModules(); });\n',
    },
  ],
};

export const violationCodes = (v: C.TestReceiptIntegrityVerdict) =>
  Arr.dedupe(Arr.map(v.violations, (f) => f.code));

export const CLEAN_SOURCE_CASES = {
  plainClean:
    'import { expect, it } from "vitest";\nit("ok", () => { expect(1).toBe(1); });\n',
  commentAndStringSpoofMutation:
    '// globalThis.foo = 1;\n/* vi.mock("./x"); */\nconst s = "process.env.BAR = 1; vi.stubGlobal(\'z\', 1)";\nconst t = `globalThis.baz = 2`;\n',
  stubGlobalWithReset:
    'vi.stubGlobal("fetch", fn);\nafterEach(() => { vi.unstubAllGlobals(); vi.resetModules(); });\n',
  stubEnvWithReset:
    'vi.stubEnv("NODE_ENV", "test");\nafterEach(() => { vi.unstubAllEnvs(); vi.resetModules(); });\n',
  spyGlobalWithReset:
    'vi.spyOn(globalThis, "fetch");\nafterEach(() => { vi.restoreAllMocks(); vi.resetModules(); });\n',
  globalAssignExplicitRestore:
    "globalThis.foo = 1;\nafterEach(() => { delete globalThis.foo; vi.resetModules(); });\n",
  globalAssignSavedOriginalRestore:
    "const origFoo = globalThis.foo;\nglobalThis.foo = 1;\nafterEach(() => { globalThis.foo = origFoo; vi.resetModules(); });\n",
  globalReflectDeleteRestore:
    'globalThis.foo = 1;\nafterEach(() => { Reflect.deleteProperty(globalThis, "foo"); vi.resetModules(); });\n',
  globalDefineExplicitRestore:
    'Object.defineProperty(globalThis, "bar", { value: 1 });\nafterAll(() => { delete globalThis.bar; vi.resetModules(); });\n',
  envAssignExplicitRestore:
    'process.env.TOKEN = "abc";\nafterEach(() => { delete process.env.TOKEN; vi.resetModules(); });\n',
  envSavedOriginalRestore:
    'let prevToken;\nbeforeEach(() => { prevToken = process.env.TOKEN; });\nprocess.env.TOKEN = "abc";\nafterEach(() => { process.env.TOKEN = prevToken; vi.resetModules(); });\n',
  mockWithUnmock:
    'vi.mock("./dep");\nafterEach(() => { vi.doUnmock("./dep"); vi.resetModules(); });\n',
  doMockWithRestore:
    'vi.doMock("./dep");\nafterEach(() => { vi.doUnmock("./dep"); vi.resetModules(); });\n',
  hoistedWithMockAndReset:
    'const h = vi.hoisted(() => ({ x: 1 }));\nvi.mock("./dep", () => h);\nafterEach(() => { vi.doUnmock("./dep"); vi.resetModules(); });\n',
  nestedGlobalExplicitRestore:
    "globalThis.cfg.a = 1;\nafterEach(() => { delete globalThis.cfg.a; vi.resetModules(); });\n",
  nestedGlobalSavedOriginalBeforeMutation:
    "const origA = globalThis.cfg.a;\nglobalThis.cfg.a = 1;\nafterEach(() => { globalThis.cfg.a = origA; vi.resetModules(); });\n",
  globalRestoreAfterRemutation:
    "globalThis.x = 1;\nafterEach(() => { delete globalThis.x; globalThis.x = 2; delete globalThis.x; vi.resetModules(); });\n",
  nestedDescribeCoveredByOuterHook:
    'describe("outer", () => { afterEach(() => { delete globalThis.x; vi.resetModules(); }); describe("inner", () => { globalThis.x = 1; }); });\n',
  labeledBreakCaughtBeforeReset:
    "globalThis.x = 1;\nafterEach(() => { out: { break out; } delete globalThis.x; vi.resetModules(); });\n",
  mixedStubAndDirectGlobalWithBothResets:
    'vi.stubGlobal("a", 1);\nglobalThis.b = 2;\nafterEach(() => { vi.unstubAllGlobals(); delete globalThis.b; vi.resetModules(); });\n',
  mixedStubAndDirectEnvWithBothResets:
    'vi.stubEnv("A", "1");\nprocess.env.B = "2";\nafterEach(() => { vi.unstubAllEnvs(); delete process.env.B; vi.resetModules(); });\n',
  describeScopedHook:
    'describe("suite", () => { vi.stubGlobal("fetch", fn); afterEach(() => { vi.unstubAllGlobals(); vi.resetModules(); }); });\n',
  tryFinallyReset:
    'vi.stubGlobal("fetch", fn);\nafterEach(() => { try { noop(); } finally { vi.unstubAllGlobals(); vi.resetModules(); } });\n',
  aliasedVitestImport:
    'import { vi as v, afterEach as teardown } from "vitest";\nv.stubGlobal("fetch", fn);\nteardown(() => { v.unstubAllGlobals(); v.resetModules(); });\n',
  namespaceVitestImport:
    'import * as vitest from "vitest";\nvitest.vi.stubGlobal("fetch", fn);\nvitest.afterEach(() => { vitest.vi.unstubAllGlobals(); vitest.vi.resetModules(); });\n',
} as const;

export const CLEAN_SOURCE_NAMES = [
  "plainClean",
  "commentAndStringSpoofMutation",
  "stubGlobalWithReset",
  "stubEnvWithReset",
  "spyGlobalWithReset",
  "globalAssignExplicitRestore",
  "globalAssignSavedOriginalRestore",
  "globalReflectDeleteRestore",
  "globalDefineExplicitRestore",
  "envAssignExplicitRestore",
  "envSavedOriginalRestore",
  "mockWithUnmock",
  "doMockWithRestore",
  "hoistedWithMockAndReset",
  "nestedGlobalExplicitRestore",
  "nestedGlobalSavedOriginalBeforeMutation",
  "globalRestoreAfterRemutation",
  "nestedDescribeCoveredByOuterHook",
  "labeledBreakCaughtBeforeReset",
  "mixedStubAndDirectGlobalWithBothResets",
  "mixedStubAndDirectEnvWithBothResets",
  "describeScopedHook",
  "tryFinallyReset",
  "aliasedVitestImport",
  "namespaceVitestImport",
] as const satisfies ReadonlyArray<keyof typeof CLEAN_SOURCE_CASES>;

export interface HygieneFaultCase {
  readonly rec: C.TestFileHygieneRecord;
  readonly codes: ReadonlyArray<C.TestReceiptIntegrityViolationCode>;
}
