import type { HygieneFaultCase } from "./fixtures.fake.ts";

export const HYGIENE_FAULT_SOURCE_1 = {
  globalAssignNoReset: {
    rec: { filePath: "src/a.test.ts", inlineSource: "globalThis.foo = 1;\n" },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  globalObjAssignNoReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: "Object.assign(globalThis, { foo: 1 });\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  globalDefineNoReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: 'Reflect.defineProperty(global, "foo", { value: 1 });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  globalWrongTargetRestore: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.foo = 1;\nafterEach(() => { globalThis.bar = 2; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  globalDeleteWrongTarget: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.foo = 1;\nglobalThis.bar = 2;\nafterEach(() => { delete globalThis.bar; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  globalConstantWriteInTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.foo = 1;\nafterEach(() => { globalThis.foo = 2; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  globalStandaloneWriteInTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: "afterEach(() => { globalThis.x = 1; });\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  globalPoisonedOriginalRestore: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "let orig = globalThis.foo;\norig = 2;\nglobalThis.foo = 1;\nafterEach(() => { globalThis.foo = orig; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  globalShadowedOriginalRestore: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "const orig = globalThis.foo;\nglobalThis.foo = 1;\nafterEach(() => { const orig = 2; globalThis.foo = orig; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  globalWrongOriginalRestore: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "const origBar = globalThis.bar;\nglobalThis.foo = 1;\nafterEach(() => { globalThis.foo = origBar; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  globalCapturedInsideTeardownRestore: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.foo = 1;\nafterEach(() => { const orig = globalThis.foo; globalThis.foo = orig; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  globalDefineInTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'globalThis.foo = 1;\nafterEach(() => { Object.defineProperty(globalThis, "foo", { value: 2 }); vi.resetModules(); });\n',
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  globalUpdateInTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "afterEach(() => { globalThis.x++; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  directGlobalWithUnstubAllOnly: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.x = 1;\nafterEach(() => { vi.unstubAllGlobals(); vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  directEnvWithUnstubAllOnly: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'process.env.X = "1";\nafterEach(() => { vi.unstubAllEnvs(); vi.resetModules(); });\n',
    },
    codes: ["missing-env-restore-in-teardown"],
  },
  mixedStubAndDirectGlobalMissingDirect: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("a", 1);\nglobalThis.b = 2;\nafterEach(() => { vi.unstubAllGlobals(); vi.resetModules(); });\n',
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  mixedStubAndDirectGlobalMissingStub: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("a", 1);\nglobalThis.b = 2;\nafterEach(() => { delete globalThis.b; vi.resetModules(); });\n',
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  mixedStubAndDirectEnvMissingDirect: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubEnv("A", "1");\nprocess.env.B = "2";\nafterEach(() => { vi.unstubAllEnvs(); vi.resetModules(); });\n',
    },
    codes: ["missing-env-restore-in-teardown"],
  },
  mixedStubAndDirectEnvMissingStub: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubEnv("A", "1");\nprocess.env.B = "2";\nafterEach(() => { delete process.env.B; vi.resetModules(); });\n',
    },
    codes: ["missing-env-restore-in-teardown"],
  },
  envAssignNoReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: 'process.env.KEY = "1";\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-env-restore-in-teardown",
    ],
  },
  stubGlobalNoReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: 'vi.stubGlobal("fetch", fn);\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  stubGlobalOnlyResetModules: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { vi.resetModules(); });\n',
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  stubEnvOnlyResetModules: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubEnv("NODE_ENV", "test");\nafterEach(() => { vi.resetModules(); });\n',
    },
    codes: ["missing-env-restore-in-teardown"],
  },
  spyGlobalOnlyResetModules: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.spyOn(globalThis, "fetch");\nafterEach(() => { vi.resetModules(); });\n',
    },
    codes: ["missing-mock-restore-in-teardown"],
  },
  mockOnlyResetModules: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.mock("./dep");\nafterEach(() => { vi.resetModules(); });\n',
    },
    codes: ["missing-mock-restore-in-teardown"],
  },
  mockWrongDoUnmockTarget: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.mock("./a");\nafterEach(() => { vi.doUnmock("./b"); vi.resetModules(); });\n',
    },
    codes: ["missing-mock-restore-in-teardown"],
  },
  mockSpyRestoreOnly: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.mock("./a");\nafterEach(() => { vi.restoreAllMocks(); vi.resetModules(); });\n',
    },
    codes: ["missing-mock-restore-in-teardown"],
  },
  mockDynamicSpecifier: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'const p = "./a";\nvi.mock(p);\nafterEach(() => { vi.unmock("./a"); vi.resetModules(); });\n',
    },
    codes: ["missing-mock-restore-in-teardown"],
  },
  mockDynamicUnmockSpecifier: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'const p = "./a";\nvi.mock("./a");\nafterEach(() => { vi.unmock(p); vi.resetModules(); });\n',
    },
    codes: ["missing-mock-restore-in-teardown"],
  },
  multiMockPartialUnmock: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.mock("./a");\nvi.doMock("./b");\nafterEach(() => { vi.unmock("./a"); vi.resetModules(); });\n',
    },
    codes: ["missing-mock-restore-in-teardown"],
  },
  doMockNoReset: {
    rec: { filePath: "src/a.test.ts", inlineSource: 'vi.doMock("./dep");\n' },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-mock-restore-in-teardown",
    ],
  },
  hoistedMockNoReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'const h = vi.hoisted(() => ({}));\nvi.mock("./dep", () => h);\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-mock-restore-in-teardown",
    ],
  },
  commentedOutReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => {\n  // vi.resetModules();\n  // vi.unstubAllGlobals();\n});\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  deadIfFalseReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { if (false) { vi.resetModules(); vi.unstubAllGlobals(); } });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  deadIfZeroReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { if (0) { vi.resetModules(); vi.unstubAllGlobals(); } });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  deadIfNotTrueReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { if (!true) { vi.resetModules(); vi.unstubAllGlobals(); } });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  deadAndShortCircuitReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { false && vi.resetModules(); false && vi.unstubAllGlobals(); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  deadOrShortCircuitReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { true || vi.resetModules(); true || vi.unstubAllGlobals(); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
} satisfies Record<string, HygieneFaultCase>;
