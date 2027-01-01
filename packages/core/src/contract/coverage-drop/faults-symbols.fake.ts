import * as Arr from "effect/Array";

import {
  coverageDropOps,
  digest,
  type Fault,
  firstSuite,
  inputOf,
  LIVE,
  type World,
} from "./fixtures.fake.ts";

const { discloseAll, edit, excuseAll, mapSuites, nameKillers } =
  coverageDropOps;

export const SYMBOL_FAULTS = {
  suiteFileDeletedButListed: ({ w, file }) => {
    const covering = Arr.map(
      Arr.filter(w.suites, (s) => s.covers.includes(file)),
      (s) => s.path
    );
    const input = inputOf({ base: w, head: w, deleted: covering });
    return {
      input: {
        ...input,
        files: Arr.map(input.files, (f) => ({
          ...f,
          base: f.base === null ? null : { ...f.base, exports: [] },
          head: f.head === null ? null : { ...f.head, exports: [] },
        })),
      },
      codes: [
        "mutation-break-deleted",
        "mutation-coverage-dropped",
        "suite-coverage-dropped",
        "unresolved-file",
      ],
    };
  },
  breakDeleted: ({ w, file }) => {
    const extra = edit(file, 500);
    const base = mapSuites(w, (s) =>
      s.covers.includes(file) ? { ...s, breaks: [...s.breaks, extra] } : s
    );
    return {
      input: inputOf({ base, head: w }),
      codes: ["mutation-break-deleted"],
    };
  },
  duplicateBreakDeleted: ({ w, file }) => {
    const twin = edit(file, 501);
    const add = (n: number) =>
      mapSuites(w, (s) =>
        s.covers.includes(file)
          ? { ...s, breaks: [...s.breaks, ...Arr.makeBy(n, () => twin)] }
          : s
      );
    return {
      input: inputOf({ base: add(2), head: add(1) }),
      codes: ["mutation-break-deleted"],
    };
  },
  breakDeletionDisclosed: ({ w, file }) => {
    const extra = edit(file, 502);
    const base: World = {
      ...w,
      suites: [
        ...w.suites,
        { path: "test/x.test.ts", covers: [file], breaks: [extra], tests: [] },
      ],
    };
    return {
      input: inputOf({
        base,
        head: w,
        disclosures: [
          {
            _tag: "mutationBreak",
            file,
            find: extra.find,
            replace: extra.replace,
            reason: "guard folded into its caller",
          },
        ],
      }),
      codes: [],
    };
  },
  replacementWeakened: ({ w, file }) => ({
    input: inputOf({
      base: w,
      head: mapSuites(w, (s) => ({
        ...s,
        breaks: Arr.map(s.breaks, (b) =>
          b.file === file ? { ...b, replace: `${b.replace} softer` } : b
        ),
      })),
    }),
    codes: ["mutation-break-weakened"],
  }),
  killerNamed: ({ w }) => ({
    input: inputOf({ base: w, head: nameKillers(w, "gate refuses") }),
    codes: [],
  }),
  killerRenamed: ({ w }) => ({
    input: inputOf({
      base: nameKillers(w, "gate refuses"),
      head: nameKillers(w, "gate rejects"),
    }),
    codes: [],
  }),
  killerRemoved: ({ w }) => ({
    input: inputOf({ base: nameKillers(w, "gate refuses"), head: w }),
    codes: [],
  }),
  killerCannotHideWeakening: ({ w, file }) => ({
    input: inputOf({
      base: w,
      head: nameKillers(
        mapSuites(w, (s) => ({
          ...s,
          breaks: Arr.map(s.breaks, (b) =>
            b.file === file ? { ...b, replace: `${b.replace} softer` } : b
          ),
        })),
        "gate refuses"
      ),
    }),
    codes: ["mutation-break-weakened"],
  }),
  compileErrorExcused: ({ w, file }) => ({
    input: inputOf({
      base: w,
      head: mapSuites(w, (s) => ({
        ...s,
        breaks: Arr.map(s.breaks, (b) =>
          b.file === file ? { ...b, expectCompileError: true } : b
        ),
      })),
    }),
    codes: ["mutation-break-weakened"],
  }),
  compileErrorExcuseRemoved: ({ w }) => ({
    input: inputOf({ base: excuseAll(w, true), head: w }),
    codes: ["mutation-break-weakened"],
  }),
  compileErrorFlagMadeImplicit: ({ w }) => ({
    input: inputOf({ base: excuseAll(w, false), head: w }),
    codes: ["mutation-break-weakened"],
  }),
  compileErrorChangeDisclosed: ({ w }) => ({
    input: inputOf({
      base: excuseAll(w, true),
      head: w,
      disclosures: Arr.flatMap(LIVE, (f) => discloseAll(w, f)),
    }),
    codes: [],
  }),
  requiredTestDropped: ({ w }) => ({
    input: inputOf({
      base: w,
      head: mapSuites(w, (s) => ({ ...s, tests: s.tests.slice(1) })),
    }),
    codes: ["required-test-dropped"],
  }),
  requiredTestDisclosed: ({ w }) => ({
    input: inputOf({
      base: w,
      head: mapSuites(w, (s) =>
        s.path === firstSuite(w).path ? { ...s, tests: s.tests.slice(1) } : s
      ),
      disclosures: [
        {
          _tag: "requiredTest",
          suite: firstSuite(w).path,
          test: Arr.getUnsafe(firstSuite(w).tests, 0),
          reason: "case merged into its edge variant",
        },
      ],
    }),
    codes: [],
  }),
  staleDisclosure: ({ w, file }) => ({
    input: inputOf({
      base: w,
      head: w,
      disclosures: discloseAll(w, file).slice(0, 1),
    }),
    codes: ["stale-disclosure"],
  }),
  modelRemoved: ({ w }) => ({
    input: inputOf({ base: w, head: { ...w, models: {} } }),
    codes: ["model-coverage-dropped"],
  }),
  symbolLostCoverage: ({ w, file }) => {
    const input = inputOf({ base: w, head: w });
    return {
      input: {
        ...input,
        files: Arr.map(input.files, (f) =>
          f.path === file && f.head !== null
            ? {
                ...f,
                head: {
                  ...f.head,
                  exports: [
                    {
                      name: "run",
                      digest: digest("run"),
                      suites: [],
                      breaks: [],
                    },
                  ],
                },
              }
            : f
        ),
      },
      codes: [
        "symbol-mutation-coverage-dropped",
        "symbol-suite-coverage-dropped",
      ],
    };
  },
  symbolOmitted: ({ w, file }) => {
    const input = inputOf({ base: w, head: w });
    return {
      input: {
        ...input,
        files: Arr.map(input.files, (f) =>
          f.path === file && f.head !== null
            ? { ...f, head: { ...f.head, exports: [] } }
            : f
        ),
      },
      codes: [
        "symbol-mutation-coverage-dropped",
        "symbol-suite-coverage-dropped",
        "unresolved-symbols",
      ],
    };
  },
  symbolClaimInvented: ({ w, file }) => {
    const input = inputOf({ base: w, head: w });
    return {
      input: {
        ...input,
        files: Arr.map(input.files, (f) =>
          f.path === file && f.head !== null
            ? {
                ...f,
                head: {
                  ...f.head,
                  exports: Arr.map(f.head.exports, (e) => ({
                    ...e,
                    suites: ["test/ghost.test.ts"],
                  })),
                },
              }
            : f
        ),
      },
      codes: ["unsubstantiated-symbol-coverage"],
    };
  },
  symbolBreakInvented: ({ w, file }) => {
    const input = inputOf({ base: w, head: w });
    return {
      input: {
        ...input,
        files: Arr.map(input.files, (f) =>
          f.path === file && f.head !== null
            ? {
                ...f,
                head: {
                  ...f.head,
                  exports: Arr.map(f.head.exports, (e) => ({
                    ...e,
                    breaks: [{ find: "ghost", replace: "gone" }],
                  })),
                },
              }
            : f
        ),
      },
      codes: ["unsubstantiated-symbol-coverage"],
    };
  },
  snapshotOmitted: ({ w, file }) => {
    const input = inputOf({ base: w, head: w });
    return {
      input: {
        ...input,
        files: Arr.filter(input.files, (f) => f.path !== file),
      },
      codes: ["unresolved-file"],
    };
  },
  baseSnapshotMissing: ({ w, file }) => {
    const input = inputOf({ base: w, head: w });
    return {
      input: {
        ...input,
        files: Arr.map(input.files, (f) =>
          f.path === file ? { ...f, base: null } : f
        ),
      },
      codes: ["unresolved-file"],
    };
  },
  emptyHead: ({ w }) => ({
    input: {
      ...inputOf({ base: w, head: w, deleted: LIVE }),
      headManifest: {},
    },
    codes: ["mutation-break-deleted", "vacuous-head-coverage"],
  }),
  emptyBase: ({ w }) => ({
    input: { ...inputOf({ base: w, head: w }), baseManifest: {} },
    codes: ["vacuous-base-coverage"],
  }),
} satisfies Readonly<Record<string, Fault>>;
