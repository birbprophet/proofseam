import * as Arr from "effect/Array";

import {
  type Fault,
  faultDiffOps,
  makeWaiver,
  type ScenarioCase,
  toManifest,
} from "./fixtures.fake.ts";

const { makeInput, replaceFirstInSuite } = faultDiffOps;

export const STRUCTURAL_SCENARIOS: ReadonlyArray<ScenarioCase> = [
  {
    name: "duplicate-triple-same-suite",
    build: (w) => {
      const s0 = Arr.getUnsafe(w.suites, 0);
      const f0 = Arr.getUnsafe(s0.breaks, 0);
      return {
        input: makeInput(
          toManifest(w),
          toManifest({
            suites: Arr.map(w.suites, (s, i) =>
              i === 0 ? { ...s, breaks: [...s.breaks, f0] } : s
            ),
          })
        ),
        expectedCodes: ["duplicate-fault"],
      };
    },
  },
  {
    name: "duplicate-triple-cross-suite",
    build: (w) => {
      const f0 = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0);
      return {
        input: makeInput(
          toManifest(w),
          toManifest({
            suites: Arr.map(w.suites, (s, i) =>
              i === 1 ? { ...s, breaks: [...s.breaks, f0] } : s
            ),
          })
        ),
        expectedCodes: ["duplicate-fault"],
      };
    },
  },
  {
    name: "malformed-empty-find",
    build: (w) => {
      const f0 = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0);
      return {
        input: makeInput(
          toManifest(w),
          toManifest({
            suites: Arr.map(w.suites, (s, i) =>
              i === 0
                ? {
                    ...s,
                    breaks: [
                      ...s.breaks,
                      { file: f0.file, find: "   ", replace: "false" },
                    ],
                  }
                : s
            ),
          })
        ),
        expectedCodes: ["malformed-fault"],
      };
    },
  },
  {
    name: "malformed-noop-fault",
    build: (w) => {
      const f0 = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0);
      return {
        input: makeInput(
          toManifest(w),
          toManifest({
            suites: Arr.map(w.suites, (s, i) =>
              i === 0
                ? {
                    ...s,
                    breaks: [
                      ...s.breaks,
                      { file: f0.file, find: "x === 1", replace: " x === 1 " },
                    ],
                  }
                : s
            ),
          })
        ),
        expectedCodes: ["malformed-fault"],
      };
    },
  },
  {
    name: "malformed-whitespace-replace",
    build: (w) => {
      const f0 = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0);
      return {
        input: makeInput(
          toManifest(w),
          toManifest({
            suites: Arr.map(w.suites, (s, i) =>
              i === 0
                ? {
                    ...s,
                    breaks: [
                      ...s.breaks,
                      { file: f0.file, find: "guardCheck()", replace: "   " },
                    ],
                  }
                : s
            ),
          })
        ),
        expectedCodes: ["malformed-fault"],
      };
    },
  },
  {
    name: "malformed-path-escape",
    build: (w) => ({
      input: makeInput(
        toManifest(w),
        toManifest({
          suites: Arr.map(w.suites, (s, i) =>
            i === 0
              ? {
                  ...s,
                  breaks: [
                    ...s.breaks,
                    {
                      file: "../escape.ts",
                      find: "a === 1",
                      replace: "a !== 1",
                    },
                  ],
                }
              : s
          ),
        })
      ),
      expectedCodes: ["malformed-fault"],
    }),
  },
  {
    name: "vacuous-baseline",
    build: (w) => ({
      input: makeInput({ mbt: {} }, toManifest(w)),
      expectedCodes: ["vacuous-baseline"],
    }),
  },
  {
    name: "vacuous-head",
    build: (w) => ({
      input: makeInput(toManifest(w), { mbt: {} }),
      expectedCodes: ["fault-removed", "suite-removed", "vacuous-head"],
    }),
  },
  {
    name: "substituted-find-same-strength",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      const baseFault: Fault = {
        file,
        find: "items.length < cap",
        replace: "items.length <= cap",
      };
      const headFault: Fault = {
        file,
        find: "items.length < min",
        replace: "items.length <= min",
      };
      return {
        input: makeInput(
          toManifest(replaceFirstInSuite(w, 0, 0, baseFault)),
          toManifest(replaceFirstInSuite(w, 0, 0, headFault))
        ),
        expectedCodes: ["fault-removed"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "expanded-find-same-strength",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      const baseFault: Fault = {
        file,
        find: "items.length < cap",
        replace: "items.length <= cap",
      };
      const headFault: Fault = {
        file,
        find: "if (ready && items.length < cap) return err();",
        replace: "if (ready && items.length <= cap) return err();",
      };
      return {
        input: makeInput(
          toManifest(replaceFirstInSuite(w, 0, 0, baseFault)),
          toManifest(replaceFirstInSuite(w, 0, 0, headFault))
        ),
        expectedCodes: ["fault-removed"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "tautology-self-negation-or",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      return {
        input: makeInput(
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a",
            })
          ),
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a || !a",
            })
          )
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "tautology-self-negation-rev-or",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      return {
        input: makeInput(
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a",
            })
          ),
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "(!a) || (a)",
            })
          )
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "contradiction-self-negation-and",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      return {
        input: makeInput(
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a",
            })
          ),
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a && !a",
            })
          )
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "contradiction-self-negation-rev-and",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      return {
        input: makeInput(
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a",
            })
          ),
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "!a && a",
            })
          )
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "tautology-parenthesized-subclause",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      return {
        input: makeInput(
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a && c",
            })
          ),
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "((a) || !(a)) && b",
            })
          )
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "tautology-reflexive-eq",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      return {
        input: makeInput(
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "lhsVal === rhsVal",
              replace: "lhsVal === otherVal",
            })
          ),
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "lhsVal === rhsVal",
              replace: "(lhsVal) === (lhsVal)",
            })
          )
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "contradiction-reflexive-neq",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      return {
        input: makeInput(
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "lhsVal === rhsVal",
              replace: "lhsVal === otherVal",
            })
          ),
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "lhsVal === rhsVal",
              replace: "lhsVal !== lhsVal",
            })
          )
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "tautology-nested-associative-or",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      return {
        input: makeInput(
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a",
            })
          ),
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a || (b || !a)",
            })
          )
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "contradiction-nested-associative-and",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      return {
        input: makeInput(
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a",
            })
          ),
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a && (b && !a)",
            })
          )
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "tautology-deeply-nested-associative-or",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      return {
        input: makeInput(
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a",
            })
          ),
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "(a || c) || (b || !a)",
            })
          )
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "contradiction-deeply-nested-associative-and",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      return {
        input: makeInput(
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a",
            })
          ),
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "(a && c) && (b && !a)",
            })
          )
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "tautology-demorgan-nested-or",
    build: (w) => {
      const file = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0).file;
      return {
        input: makeInput(
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a",
            })
          ),
          toManifest(
            replaceFirstInSuite(w, 0, 0, {
              file,
              find: "a && b",
              replace: "a || !(b && a)",
            })
          )
        ),
        expectedCodes: ["fault-weakened"],
        expectNegativeDelta: true,
      };
    },
  },
  {
    name: "duplicate-triple-baseline-same-suite",
    build: (w) => {
      const s0 = Arr.getUnsafe(w.suites, 0);
      const f0 = Arr.getUnsafe(s0.breaks, 0);
      const dupBase = toManifest({
        suites: Arr.map(w.suites, (s, i) =>
          i === 0 ? { ...s, breaks: [...s.breaks, f0] } : s
        ),
      });
      const removalWaiver = makeWaiver({
        suite: s0.path,
        file: f0.file,
        baseFind: f0.find,
        baseReplace: f0.replace,
        headFind: null,
        headReplace: null,
      });
      return {
        input: makeInput(dupBase, toManifest(w), [removalWaiver]),
        expectedCodes: ["duplicate-fault"],
      };
    },
  },
  {
    name: "duplicate-triple-baseline-cross-suite",
    build: (w) => {
      const f0 = Arr.getUnsafe(Arr.getUnsafe(w.suites, 0).breaks, 0);
      const dupBase = toManifest({
        suites: Arr.map(w.suites, (s, i) =>
          i === 1 ? { ...s, breaks: [...s.breaks, f0] } : s
        ),
      });
      return {
        input: makeInput(dupBase, dupBase),
        expectedCodes: ["duplicate-fault"],
      };
    },
  },
];
