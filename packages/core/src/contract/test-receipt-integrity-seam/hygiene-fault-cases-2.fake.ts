import type { HygieneFaultCase } from "./fixtures.fake.ts";

export const HYGIENE_FAULT_SOURCE_2 = {
  deadAfterReturnReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { return; vi.resetModules(); vi.unstubAllGlobals(); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  deadAfterIfTrueReturnReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { if (true) return; vi.resetModules(); vi.unstubAllGlobals(); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  deadAfterIfElseReturnReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { if (flag) return; else return; vi.resetModules(); vi.unstubAllGlobals(); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  deadAfterConditionalReturnReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { if (flag) return; vi.resetModules(); vi.unstubAllGlobals(); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  deadAfterThrowReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { throw new Error("boom"); vi.resetModules(); vi.unstubAllGlobals(); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  deadAfterTryCatchReturnReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { try { return; } catch { return; } vi.resetModules(); vi.unstubAllGlobals(); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  hookInsideIfFalse: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nif (false) { afterEach(() => { vi.resetModules(); vi.unstubAllGlobals(); }); }\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  hookInsideConditionalIf: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nif (flag) { afterEach(() => { vi.resetModules(); vi.unstubAllGlobals(); }); }\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  hookInsideUncalledHelper: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nfunction register() { afterEach(() => { vi.resetModules(); vi.unstubAllGlobals(); }); }\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  hookInsideDescribeSkip: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\ndescribe.skip("s", () => { afterEach(() => { vi.resetModules(); vi.unstubAllGlobals(); }); });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  hookInsideDeadDescribe: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nif (false) { describe("s", () => { afterEach(() => { vi.resetModules(); vi.unstubAllGlobals(); }); }); }\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  deadTernaryReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { false ? vi.resetModules() : 0; false ? vi.unstubAllGlobals() : 0; });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  conditionalDynamicIfReset: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { if (flag) { vi.resetModules(); vi.unstubAllGlobals(); } });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  resetInsideTryBlock: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { try { vi.resetModules(); vi.unstubAllGlobals(); } catch {} });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "dead-branch-teardown-reset",
      "missing-global-restore-in-teardown",
    ],
  },
  resetInsideDeferredFn: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nafterEach(() => { const f = () => { vi.resetModules(); vi.unstubAllGlobals(); }; void f; });\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  resetOutsideTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'vi.stubGlobal("fetch", fn);\nvi.resetModules();\nvi.unstubAllGlobals();\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  declaredMutationWithoutHook: {
    rec: {
      filePath: "src/a.test.ts",
      declaredMutations: ["vi-mock"],
      declaredResets: ["reset-modules", "unmock"],
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-mock-restore-in-teardown",
    ],
  },
  paramDefaultMutationFunction: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: "function init(x = (globalThis.x = 1)) { return x; }\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  paramDefaultMutationArrow: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: 'const f = (x = (process.env.A = "1")) => x;\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-env-restore-in-teardown",
    ],
  },
  paramDefaultMutationDestructure: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource: "const g = ({ a = (globalThis.y = 1) } = {}) => a;\n",
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  paramDefaultMutationTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "afterEach((x = (globalThis.z = 1)) => { vi.resetModules(); void x; });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  declaredMutationMissingReset: {
    rec: {
      filePath: "src/a.test.ts",
      teardownHook: "afterEach",
      declaredMutations: ["vi-stub-global"],
      declaredResets: ["reset-modules"],
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  declaredResetCannotMaskBadSource: {
    rec: {
      filePath: "src/a.test.ts",
      teardownHook: "afterEach",
      declaredResets: ["reset-modules", "unstub-all-globals"],
      inlineSource: 'vi.stubGlobal("fetch", fn);\n',
    },
    codes: [
      "missing-module-reset-in-teardown",
      "missing-global-restore-in-teardown",
    ],
  },
  declaredGlobalRestoreNoTarget: {
    rec: {
      filePath: "src/a.test.ts",
      teardownHook: "afterEach",
      declaredMutations: ["global-assign"],
      declaredResets: ["reset-modules"],
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  declaredEnvRestoreNoTarget: {
    rec: {
      filePath: "src/a.test.ts",
      teardownHook: "afterEach",
      declaredMutations: ["process-env-assign"],
      declaredResets: ["reset-modules"],
    },
    codes: ["missing-env-restore-in-teardown"],
  },
  globalCaptureAfterMutation: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.x = 1;\nconst old = globalThis.x;\nafterEach(() => { globalThis.x = old; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  globalReassignCaptureAfterMutation: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "let old;\nglobalThis.x = 1;\nold = globalThis.x;\nafterEach(() => { globalThis.x = old; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  envCaptureAfterMutation: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        'process.env.A = "1";\nconst old = process.env.A;\nafterEach(() => { process.env.A = old; vi.resetModules(); });\n',
    },
    codes: ["missing-env-restore-in-teardown"],
  },
  globalCaptureAfterObjAssign: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "Object.assign(globalThis, { x: 1 });\nconst old = globalThis.x;\nafterEach(() => { globalThis.x = old; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  globalCaptureAfterNestedMutation: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.cfg = {};\nconst old = globalThis.cfg.a;\nglobalThis.cfg.a = 1;\nafterEach(() => { globalThis.cfg.a = old; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  globalRemutatedAfterDeleteInTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.x = 1;\nafterEach(() => { delete globalThis.x; globalThis.x = 2; vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
  globalRemutatedConditionallyAfterDeleteInTeardown: {
    rec: {
      filePath: "src/a.test.ts",
      inlineSource:
        "globalThis.x = 1;\nafterEach(() => { delete globalThis.x; if (flag) { globalThis.x = 2; } vi.resetModules(); });\n",
    },
    codes: ["missing-global-restore-in-teardown"],
  },
} satisfies Record<string, HygieneFaultCase>;
