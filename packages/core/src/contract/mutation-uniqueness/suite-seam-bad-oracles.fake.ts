import * as Str from "effect/String";

import {
  BASE_SOURCES,
  CAND_FILE,
  CAND_SRC,
  MBT_ORACLE,
  PROP_ORACLE,
  SPOCK_ORACLE,
} from "./suite-seam-fixtures.fake.ts";

export const BAD_ORACLE_CASES = [
  {
    name: "unit-test-rejected",
    oracle: {
      kind: "mbt" as const,
      target: "tests/plain.test.ts",
      check: "unit",
    },
    sources: BASE_SOURCES,
    expected: "invalid-oracle-binding",
    skippedMsg: false,
  },
  {
    name: "spock-wrong-ext",
    oracle: {
      kind: "spock" as const,
      target: MBT_ORACLE,
      check: "step_positive",
    },
    sources: BASE_SOURCES,
    expected: "invalid-oracle-binding",
    skippedMsg: false,
  },
  {
    name: "oracle-missing",
    oracle: {
      kind: "mbt" as const,
      target: "tests/missing.mbt.test.ts",
      check: "seam step agrees",
    },
    sources: [
      ...BASE_SOURCES,
      { path: "tests/missing.mbt.test.ts", content: null },
    ],
    expected: "oracle-missing",
    skippedMsg: false,
  },
  {
    name: "oracle-skipped-test",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "seam step agrees",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content: 'it.skip("seam step agrees", () => {});\n',
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: true,
  },
  {
    name: "oracle-describe-skip-nested",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "seam step agrees",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content:
          'describe.skip("s", () => { it("seam step agrees", () => {}); });\n',
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: true,
  },
  {
    name: "oracle-describe-skip-deep-nested",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "seam step agrees",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content:
          'describe.skip("outer", () => { describe("inner", () => { it.live("seam step agrees", () => {}); }); });\n',
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: true,
  },
  {
    name: "oracle-suite-skip-nested",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "seam step agrees",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content:
          'suite.skip("s", () => { test("seam step agrees", () => {}); });\n',
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: true,
  },
  {
    name: "oracle-describe-todo-nested",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "seam step agrees",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content:
          'describe.todo("s", () => { it("seam step agrees", () => {}); });\n',
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: true,
  },
  {
    name: "oracle-test-bodyless-todo",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "seam step agrees",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content: 'it("seam step agrees");\n',
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: true,
  },
  {
    name: "oracle-unused-const",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "step_positive",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content: "const step_positive = false;\n",
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: false,
  },
  {
    name: "oracle-unused-fn-decl",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "step_positive",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content: "function step_positive() { return false; }\n",
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: false,
  },
  {
    name: "oracle-uncalled-helper-test",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "seam step agrees",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content:
          'function neverCalled() { it("seam step agrees", () => {}); }\n',
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: false,
  },
  {
    name: "oracle-empty-describe-only",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "seam step agrees",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content: 'describe("seam step agrees", () => {});\n',
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: false,
  },
  {
    name: "spock-comment-decoy",
    oracle: {
      kind: "spock" as const,
      target: SPOCK_ORACLE,
      check: "State::step_positive",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: SPOCK_ORACLE,
        content: "// invariant step_positive { count > 0 }\nmodel empty {}\n",
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: false,
  },
  {
    name: "oracle-if-false-test",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "seam step agrees",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content:
          'const fn = () => {}; if (false) { test("seam step agrees", fn); }\n',
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: false,
  },
  {
    name: "oracle-while-loop-test",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "seam step agrees",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content: 'while (false) { test("seam step agrees", () => {}); }\n',
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: false,
  },
  {
    name: "oracle-for-loop-test",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "seam step agrees",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content:
          'for (let i = 0; i < 0; i += 1) { test("seam step agrees", () => {}); }\n',
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: false,
  },
  {
    name: "oracle-ternary-test",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "seam step agrees",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content:
          'const c = false; c ? test("seam step agrees", () => {}) : null;\n',
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: false,
  },
  {
    name: "oracle-dead-after-return",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "seam step agrees",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content:
          'describe("s", () => { return; test("seam step agrees", () => {}); });\n',
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: false,
  },
  {
    name: "oracle-conditional-early-return",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "seam step agrees",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content:
          'describe("s", () => { if (true) return; test("seam step agrees", () => {}); });\n',
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: false,
  },
  {
    name: "oracle-options-skip-true",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "seam step agrees",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content:
          'const fn = () => {}; test("seam step agrees", { skip: true }, fn);\n',
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: true,
  },
  {
    name: "oracle-options-todo-true",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "seam step agrees",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content: 'test("seam step agrees", { todo: true }, () => {});\n',
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: true,
  },
  {
    name: "oracle-options-skip-third-arg",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "seam step agrees",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content: 'test("seam step agrees", () => {}, { skip: true });\n',
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: true,
  },
  {
    name: "oracle-options-skip-dynamic",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "seam step agrees",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content:
          'const flag = true; test("seam step agrees", { skip: flag }, () => {});\n',
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: true,
  },
  {
    name: "oracle-suite-options-skip",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "seam step agrees",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content:
          'describe("s", { skip: true }, () => { test("seam step agrees", () => {}); });\n',
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: true,
  },
  {
    name: "oracle-run-if-false",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "seam step agrees",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content: 'test.runIf(false)("seam step agrees", () => {});\n',
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: true,
  },
  {
    name: "js-syntax-error",
    oracle: {
      kind: "property" as const,
      target: PROP_ORACLE,
      check: "step monotonicity",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: PROP_ORACLE,
        content: "it.live('step monotonicity', () => {",
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: false,
  },
  {
    name: "oracle-labeled-break-exit",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "claim",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content:
          'describe("s", () => { done: { break done; test("claim", () => {}); } });\n',
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: false,
  },
  {
    name: "oracle-labeled-block-fail-closed",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "claim",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content:
          'describe("s", () => { done: { test("claim", () => {}); } });\n',
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: false,
  },
  {
    name: "oracle-labeled-expr-fail-closed",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "claim",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content: 'describe("s", () => { done: test("claim", () => {}); });\n',
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: false,
  },
  {
    name: "oracle-dead-after-throw",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "claim",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content:
          'describe("s", () => { throw new Error("stop"); test("claim", () => {}); });\n',
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: false,
  },
  {
    name: "oracle-deep-block-throw-exit",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "claim",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content: `describe("s", () => { ${Str.repeat(100)("{")}throw new Error("stop");${Str.repeat(100)("}")} test("claim", () => {}); });\n`,
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: false,
  },
  {
    name: "oracle-deep-if-throw-exit",
    oracle: {
      kind: "mbt" as const,
      target: MBT_ORACLE,
      check: "claim",
    },
    sources: [
      { path: CAND_FILE, content: CAND_SRC },
      {
        path: MBT_ORACLE,
        content: `describe("s", () => { if (true) ${Str.repeat(40)("{")}throw new Error("stop");${Str.repeat(40)("}")} test("claim", () => {}); });\n`,
      },
    ],
    expected: "oracle-check-unbound",
    skippedMsg: false,
  },
] as const;
