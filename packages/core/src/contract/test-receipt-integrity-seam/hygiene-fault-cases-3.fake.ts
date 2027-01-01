import type { HygieneFaultCase } from "./fixtures.fake.ts";

export const HYGIENE_FAULT_SOURCE_3 = {
  globalRemutatedInSecondHook: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.x = 1;\nafterEach(() => { delete globalThis.x; vi.resetModules(); });\nafterEach(() => { globalThis.x = 2; });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  mockRemockedAfterDoUnmock: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.mock("./a");\nafterEach(() => { vi.doUnmock("./a"); vi.doMock("./a"); vi.resetModules(); });\n',
    },
    codes: ["missing-mock-restore-in-teardown"],
  },
  stubGlobalRestubbedInTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("a", 1);\nafterEach(() => { vi.unstubAllGlobals(); vi.stubGlobal("a", 2); vi.resetModules(); });\n',
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  stubEnvRestubbedInTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubEnv("A", "1");\nafterEach(() => { vi.unstubAllEnvs(); vi.stubEnv("A", "2"); vi.resetModules(); });\n',
    },
    codes: ["missing-env-restore-in-teardown"],
  },
  spyRespiedInTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.spyOn(globalThis, "fetch");\nafterEach(() => { vi.restoreAllMocks(); vi.spyOn(globalThis, "fetch"); vi.resetModules(); });\n',
    },
    codes: ["missing-mock-restore-in-teardown"],
  },
  nestedGlobalWrongSiblingDelete: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.cfg.a = 1;\nafterEach(() => { delete globalThis.cfg.b; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  nestedEnvWrongSiblingDelete: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'process.env.cfg.a = "1";\nafterEach(() => { delete process.env.cfg.b; vi.resetModules(); });\n',
    },
    codes: ["missing-env-restore-in-teardown"],
  },
  computedNestedGlobalKey: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'const k = "a";\nglobalThis.cfg[k] = 1;\nafterEach(() => { delete globalThis.cfg.a; vi.resetModules(); });\n',
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  nestedGlobalDeleteParentOnly: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.cfg.a = 1;\nafterEach(() => { delete globalThis.cfg; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  dottedKeyNoCollision: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'globalThis["a.b"] = 1;\nafterEach(() => { delete globalThis.a.b; vi.resetModules(); });\n',
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  deadAfterLabeledBreakReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.x = 1;\nafterEach(() => { out: { break out; delete globalThis.x; vi.resetModules(); } });\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  deadAfterNestedLabeledBreakReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.x = 1;\nafterEach(() => { out: { inner: { break out; } delete globalThis.x; vi.resetModules(); } });\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  deadAfterConditionalLabeledBreakReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.x = 1;\nafterEach(() => { out: { if (flag) break out; delete globalThis.x; vi.resetModules(); } });\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  shadowedAfterEachConst: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.x = 1;\nconst afterEach = (fn) => {};\nafterEach(() => { delete globalThis.x; vi.resetModules(); });\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  shadowedAfterEachFunction: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.x = 1;\nfunction afterEach(fn) {}\nafterEach(() => { delete globalThis.x; vi.resetModules(); });\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  shadowedAfterEachParam: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.x = 1;\nconst run = (afterEach) => { afterEach(() => { delete globalThis.x; vi.resetModules(); }); };\nrun(() => {});\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  shadowedAfterEachImport: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'import { afterEach } from "./fake";\nglobalThis.x = 1;\nafterEach(() => { delete globalThis.x; vi.resetModules(); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  shadowedAfterAllInDescribe: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'describe("s", () => { const afterAll = () => {}; globalThis.x = 1; afterAll(() => { delete globalThis.x; vi.resetModules(); }); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  unrelatedDescribeHookForTopLevel: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'globalThis.x = 1;\ndescribe("unrelated", () => { afterEach(() => { delete globalThis.x; vi.resetModules(); }); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  unrelatedDescribeHookForSiblingDescribe: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'describe("a", () => { globalThis.x = 1; });\ndescribe("unrelated", () => { afterEach(() => { delete globalThis.x; vi.resetModules(); }); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  childDescribeHookForParentDescribe: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'describe("outer", () => { globalThis.x = 1; describe("inner", () => { afterEach(() => { delete globalThis.x; vi.resetModules(); }); }); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  destructureObjectAssignGlobal: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: "({ x: globalThis.x } = { x: 1 });\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  destructureArrayAssignGlobal: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: "[globalThis.x] = [1];\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  destructureNestedAssignEnv: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: '({ a: [process.env.TOKEN] } = { a: ["x"] });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-env-restore-in-teardown",
    ],
  },
  forOfRightMutation: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: "for (const x of (globalThis.x = [1])) { void x; }\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  forInRightMutation: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: "for (const k in (globalThis.x = { a: 1 })) { void k; }\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  forOfLeftMutation: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: "for (globalThis.x of [1, 2]) {}\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  forInLeftDestructureMutation: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: "for ([globalThis.x] in { a: 1 }) {}\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  doWhileTestMutation: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: "do {} while ((globalThis.x = 1) && false);\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  wholeProcessEnvReplace: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: 'process.env = { NODE_ENV: "test" };\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-env-restore-in-teardown",
    ],
  },
  wholeProcessEnvDeleteInTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'process.env.A = "1";\nafterEach(() => { delete process.env; vi.resetModules(); });\n',
    },
    codes: ["missing-env-restore-in-teardown"],
  },
  wholeProcessEnvReflectDelete: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: 'Reflect.deleteProperty(process, "env");\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-env-restore-in-teardown",
    ],
  },
  nonFunctionHookArgIife: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "afterEach((() => { globalThis.x = 1; return () => {}; })());\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  mockHoistedUnmockInTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.mock("./a");\nafterEach(() => { vi.unmock("./a"); vi.resetModules(); });\n',
    },
    codes: ["missing-mock-restore-in-teardown"],
  },
  doMockHoistedUnmockInTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.doMock("./a");\nafterAll(() => { vi.unmock("./a"); vi.resetModules(); });\n',
    },
    codes: ["missing-mock-restore-in-teardown"],
  },
} satisfies Record<string, HygieneFaultCase>;
