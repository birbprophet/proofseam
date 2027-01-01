import * as Arr from "effect/Array";
import * as Str from "effect/String";

import {
  coverageDropOps,
  digest,
  type Fault,
  inputOf,
  LIVE,
  ZEROED,
} from "./fixtures.fake.ts";

const {
  discloseAll,
  edit,
  erased,
  excuseIn,
  mapSuites,
  withExports,
  without,
} = coverageDropOps;

export const COVERAGE_FAULTS = {
  unchanged: ({ w }) => ({ input: inputOf({ base: w, head: w }), codes: [] }),
  splitAcrossSuites: ({ w }) => ({
    input: inputOf({
      base: w,
      head: {
        ...w,
        suites: Arr.flatMap(w.suites, (s) =>
          Arr.map(s.breaks, (b, i) => ({
            ...s,
            path: `test/part-${i}-${Str.replace("test/", "")(s.path)}`,
            breaks: [b],
          }))
        ),
      },
    }),
    codes: [],
  }),
  addedCoverage: ({ w, file }) => ({
    input: inputOf({
      base: w,
      head: {
        ...w,
        suites: [
          ...w.suites,
          {
            path: "test/extra.test.ts",
            covers: [file],
            breaks: [edit(file, 999)],
            tests: [],
          },
        ],
      },
    }),
    codes: [],
  }),
  editedExportMayDrop: ({ w, file }) => ({
    input: withExports(
      inputOf({
        base: w,
        head: without(w, file),
        touched: [file],
        disclosures: discloseAll(w, file),
      }),
      file,
      "head",
      Arr.map((e) => ({ ...e, digest: digest("run edited") }))
    ),
    codes: [],
  }),
  removedExportMayDrop: ({ w, file }) => ({
    input: withExports(
      inputOf({
        base: w,
        head: without(w, file),
        touched: [file],
        disclosures: discloseAll(w, file),
      }),
      file,
      "head",
      () => []
    ),
    codes: [],
  }),
  unchangedExportInTouchedFile: ({ w, file }) => ({
    input: inputOf({ base: w, head: without(w, file), touched: [file] }),
    codes: [
      "mutation-break-deleted",
      "symbol-mutation-coverage-dropped",
      "symbol-suite-coverage-dropped",
    ],
  }),
  touchedFileWithoutSymbols: ({ w, file }) => ({
    input: withExports(
      withExports(
        inputOf({ base: w, head: without(w, file), touched: [file] }),
        file,
        "base",
        () => []
      ),
      file,
      "head",
      () => []
    ),
    codes: ["mutation-break-deleted", "unresolved-symbols"],
  }),
  untouchedFileChangedSymbol: ({ w, file }) => ({
    input: withExports(
      inputOf({ base: w, head: w }),
      file,
      "head",
      Arr.map((e) => ({ ...e, digest: digest("run edited") }))
    ),
    codes: ["unresolved-symbols"],
  }),
  deletedFileMayDrop: ({ w, file }) => ({
    input: inputOf({
      base: w,
      head: erased(w, file),
      deleted: [file],
      disclosures: discloseAll(w, file),
    }),
    codes: [],
  }),
  deletedFileUndisclosed: ({ w, file }) => ({
    input: inputOf({ base: w, head: erased(w, file), deleted: [file] }),
    codes: ["mutation-break-deleted"],
  }),
  deletedSourceStillTargeted: ({ w, file }) => ({
    input: inputOf({ base: w, head: w, deleted: [file] }),
    codes: ["mutation-break-deleted", "unresolved-file"],
  }),
  deletedSourceStillTargetedDisclosed: ({ w, file }) => ({
    input: inputOf({
      base: w,
      head: w,
      deleted: [file],
      disclosures: discloseAll(w, file),
    }),
    codes: ["unresolved-file"],
  }),
  deletedSourceStillCovered: ({ w, file }) => {
    const head = erased(w, file);
    const extra = {
      path: "test/extra.test.ts",
      covers: [...Arr.filter(LIVE, (f) => f !== file).slice(0, 1), file],
      breaks: [edit(Arr.getUnsafe(LIVE, file === "src/a.ts" ? 1 : 0), 998)],
      tests: [],
    };
    return {
      input: inputOf({
        base: w,
        head: { ...head, suites: [...head.suites, extra] },
        deleted: [file],
        disclosures: discloseAll(w, file),
      }),
      codes: ["unresolved-file"],
    };
  },
  deletedSourceStillBroken: ({ w, file }) => ({
    input: inputOf({
      base: w,
      head: {
        ...erased(w, file),
        suites: mapSuites(w, (s) => {
          const covers = Arr.filter(s.covers, (c) => c !== file);
          return covers.length === 0 ? null : { ...s, covers };
        }).suites,
      },
      deleted: [file],
      disclosures: discloseAll(w, file),
    }),
    codes: ["unresolved-file"],
  }),
  deletedSourceStillModelled: ({ w, file }) => ({
    input: inputOf({
      base: { ...w, models: { "formal/a.spock": file } },
      head: { ...without(w, file), models: { "formal/a.spock": file } },
      deleted: [file],
      disclosures: discloseAll(w, file),
    }),
    codes: ["unresolved-file"],
  }),
  touchedFileKeepsRecordsMayDrop: ({ w, file }) => ({
    input: inputOf({ base: w, head: w, touched: [file] }),
    codes: [],
  }),
  touchedFileFlagDropped: ({ w, file }) => ({
    input: inputOf({ base: excuseIn(w, file), head: w, touched: [file] }),
    codes: ["mutation-break-weakened"],
  }),
  touchedFileFlagDisclosed: ({ w, file }) => ({
    input: inputOf({
      base: excuseIn(w, file),
      head: w,
      touched: [file],
      disclosures: discloseAll(w, file),
    }),
    codes: [],
  }),
  allSuitesRemoved: ({ w, file }) => ({
    input: inputOf({ base: w, head: without(w, file) }),
    codes: ["mutation-break-deleted", ...ZEROED],
  }),
  disclosureCannotWaiveZero: ({ w, file }) => ({
    input: inputOf({
      base: w,
      head: without(w, file),
      disclosures: discloseAll(w, file),
    }),
    codes: ZEROED,
  }),
} satisfies Readonly<Record<string, Fault>>;
