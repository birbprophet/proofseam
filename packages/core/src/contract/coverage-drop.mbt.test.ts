import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

import { assert, describe, it } from "@effect/vitest";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import { checkTapeRuns, type Tape } from "../tape-replay.fake.ts";

type Input = C.CoverageDropGateInput;
type Break = C.MutationBreak;
interface Suite {
  readonly path: string;
  readonly covers: ReadonlyArray<string>;
  readonly breaks: ReadonlyArray<Break>;
  readonly tests: ReadonlyArray<string>;
}
interface World {
  readonly suites: ReadonlyArray<Suite>;
  readonly models: Readonly<Record<string, string>>;
}

const LIVE = ["src/a.ts", "src/b.ts", "src/c.ts"] as const;
const isLive = (file: string) => Arr.some(LIVE, (l) => l === file);
const digest = (text: string) => C.sha256Digest(text);
const edit = (file: string, n: number): Break => ({
  file,
  find: `find ${file} ${n}`,
  replace: `replace ${n}`,
});
const nonEmpty = <T>(xs: ReadonlyArray<T>) => {
  if (!Arr.isReadonlyArrayNonEmpty(xs)) throw new TypeError("empty group");
  return xs;
};
const manifestOf = (w: World): C.CoverageManifest => ({
  mbt: Rec.fromEntries(
    Arr.map(w.suites, (s) => [
      s.path,
      {
        covers: nonEmpty(s.covers),
        breaks: nonEmpty(s.breaks),
        ...(s.tests.length === 0 ? {} : { tests: nonEmpty(s.tests) }),
      },
    ])
  ),
  specs: Rec.map(w.models, (file) => ({ covers: nonEmpty([file]) })),
});
const symbolsOf = (w: World, file: string): C.CoverageFileSide["exports"] => [
  {
    name: "run",
    digest: digest("run"),
    suites: Arr.map(
      Arr.filter(w.suites, (s) => s.covers.includes(file)),
      (s) => s.path
    ),
    breaks: Arr.flatMap(w.suites, (s) =>
      Arr.map(
        Arr.filter(s.breaks, (b) => b.file === file),
        ({ find, replace }) => ({ find, replace })
      )
    ),
  },
];
const inputOf = (o: {
  readonly base: World;
  readonly head: World;
  readonly touched?: ReadonlyArray<string>;
  readonly deleted?: ReadonlyArray<string>;
  readonly disclosures?: Input["disclosures"];
}): Input => {
  const listed = (w: World) => [
    ...Arr.map(w.suites, (s) => s.path),
    ...Rec.keys(w.models),
  ];
  const entries = (w: World) => new Set(listed(w));
  const [inBase, inHead] = [entries(o.base), entries(o.head)];
  const side = (w: World, file: string, text: string) => ({
    digest: digest(text),
    exports: isLive(file) ? symbolsOf(w, file) : [],
  });
  const paths = Arr.dedupe([...LIVE, ...inBase, ...inHead]);
  return {
    schemaVersion: C.COVERAGE_DROP_SCHEMA_VERSION,
    baseManifest: manifestOf(o.base),
    headManifest: manifestOf(o.head),
    files: Arr.map(paths, (file) => {
      const live = isLive(file);
      const gone = o.deleted?.includes(file) === true;
      const edited = o.touched?.includes(file) === true;
      return {
        path: file,
        base: live || inBase.has(file) ? side(o.base, file, file) : null,
        head:
          (live || inHead.has(file)) && !gone
            ? side(o.head, file, edited ? `${file} edited` : file)
            : null,
      };
    }),
    ...(o.disclosures === undefined ? {} : { disclosures: o.disclosures }),
  };
};
const withExports = (
  input: Input,
  file: string,
  side: "base" | "head",
  edit: (xs: C.CoverageFileSide["exports"]) => C.CoverageFileSide["exports"]
): Input => ({
  ...input,
  files: Arr.map(input.files, (f) => {
    const at = f[side];
    return f.path === file && at !== null
      ? { ...f, [side]: { ...at, exports: edit(at.exports) } }
      : f;
  }),
});
const genWorld = (t: Tape): World => ({
  suites: Arr.makeBy(t.int(3, 6), (i) => {
    const own = Arr.getUnsafe(LIVE, i % LIVE.length);
    const covers = Arr.filter(LIVE, (f) => f === own || t.int(0, 2) === 0);
    return {
      path: `test/s${i}.test.ts`,
      covers,
      breaks: Arr.flatMap(covers, (f) =>
        Arr.makeBy(t.int(1, 3), (n) => edit(f, i * 10 + n))
      ),
      tests: [`case ${i}`, `case ${i} edge`],
    };
  }),
  models: { "formal/a.spock": "src/a.ts" },
});
const codesOf = (v: C.CoverageDropVerdict) =>
  Arr.sort(Arr.dedupe(Arr.map(v.violations, (x) => x.code)), Order.String);
const gate = (input: Input): C.CoverageDropVerdict => {
  const v = C.evaluateCoverageDrop(input);
  const json = S.encodeSync(S.fromJsonString(C.CoverageDropGateInput))(input);
  assert.deepStrictEqual(C.evaluateCoverageDropJson(json), v);
  assert.isTrue(Result.isSuccess(S.decodeResult(C.CoverageDropVerdict)(v)));
  return v;
};
const mapSuites = (w: World, f: (s: Suite) => Suite | null): World => ({
  ...w,
  suites: Arr.flatMap(w.suites, (s) => {
    const out = f(s);
    return out === null ? [] : [out];
  }),
});
const without = (w: World, file: string): World =>
  mapSuites(w, (s) => {
    const covers = Arr.filter(s.covers, (c) => c !== file);
    const breaks = Arr.filter(s.breaks, (b) => b.file !== file);
    return covers.length === 0 || breaks.length === 0
      ? null
      : { ...s, covers, breaks };
  });
const erased = (w: World, file: string): World => ({
  ...without(w, file),
  models: Rec.filter(w.models, (covered) => covered !== file),
});
const discloseAll = (
  w: World,
  file: string
): NonNullable<Input["disclosures"]> =>
  Arr.flatMap(w.suites, (s) =>
    Arr.map(
      Arr.filter(s.breaks, (b) => b.file === file),
      ({ find, replace }) => ({
        _tag: "mutationBreak" as const,
        file,
        find,
        replace,
        reason: "boundary moved to another module",
      })
    )
  );

const excuseAll = (w: World, expectCompileError: boolean): World =>
  mapSuites(w, (s) => ({
    ...s,
    breaks: Arr.map(s.breaks, (b) => ({ ...b, expectCompileError })),
  }));

const excuseIn = (w: World, file: string): World =>
  mapSuites(w, (s) => ({
    ...s,
    breaks: Arr.map(s.breaks, (b) =>
      b.file === file ? { ...b, expectCompileError: true } : b
    ),
  }));

const nameKillers = (w: World, killedBy: string): World =>
  mapSuites(w, (s) => ({
    ...s,
    breaks: Arr.map(s.breaks, (b) => ({ ...b, killedBy })),
  }));

type Fault = (o: { readonly w: World; readonly file: string }) => {
  readonly input: Input;
  readonly codes: ReadonlyArray<C.CoverageDropViolationCode>;
};
const ZEROED = [
  "mutation-coverage-dropped",
  "suite-coverage-dropped",
  "symbol-mutation-coverage-dropped",
  "symbol-suite-coverage-dropped",
] as const;
const firstSuite = (w: World) => Arr.getUnsafe(w.suites, 0);
const FAULTS = {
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
const NAMES = Rec.keys(FAULTS);

const MALFORMED: ReadonlyArray<(json: string) => string> = [
  () => "",
  () => "{}",
  Str.replace("{", '{"schemaVersion":"coverage-drop/1",'),
  Str.replace("coverage-drop/1", "coverage-drop/2"),
  Str.replace("{", '{"surprise":1,'),
  Str.replaceAll("src/a.ts", "../a.ts"),
  Str.replaceAll("src/a.ts", "src/*.ts"),
  Str.replaceAll("src/a.ts", "./src/a.ts"),
  Str.replaceAll("src/b.ts", "src/a.ts"),
  Str.replace(/"replace":"[^"]*"/u, '"replace":7'),
  Str.replace('"replace":', '"killedBy":"","replace":'),
  Str.replace('"replace":', '"killedBy":" \\t","replace":'),
  Str.replace('"replace":', '"killedBy":7,"replace":'),
  Str.replaceAll(
    /"find":"([^"]*)","replace":"[^"]*"/gu,
    '"find":"$1","replace":"$1"'
  ),
  Str.replace(/"sha256:[0-9a-f]{64}"/u, '"sha256:0"'),
  Str.replace('"baseManifest":{', '"baseManifest":{"includes":["x.json"],'),
];

const REPO = fileURLToPath(new URL("../../../../", import.meta.url));
const ownManifest = Effect.fnUntraced(function* () {
  const raw = fs.readFileSync(path.join(REPO, "specs.json"), "utf8");
  return yield* S.decodeEffect(S.fromJsonString(C.CoverageManifest))(raw);
});

describe("@proofseam/core/contract coverage-drop gate", () => {
  it.effect(
    "refuses malformed, ambiguous, and unresolvable gate input",
    () =>
      checkTapeRuns({
        seed: 0x0246_1003,
        runs: MALFORMED.length * 2,
        concurrency: 1,
        gen: (t, run) => ({
          w: genWorld(t),
          corrupt: Arr.getUnsafe(MALFORMED, run % MALFORMED.length),
        }),
        prop: ({ w, corrupt }) =>
          Effect.sync(() => {
            const json = JSON.stringify(inputOf({ base: w, head: w }));
            const v = C.evaluateCoverageDropJson(corrupt(json));
            assert.isFalse(v.accepted);
            assert.deepStrictEqual(codesOf(v), ["invalid-input"]);
          }),
      }),
    30_000
  );

  it.effect(
    "reports exactly the violation codes each coverage fault causes and accepts every preserving refactor",
    () =>
      checkTapeRuns({
        seed: 0x0246_1001,
        runs: NAMES.length * 6,
        concurrency: 1,
        gen: (t, run) => ({
          name: Arr.getUnsafe(NAMES, run % NAMES.length),
          w: genWorld(t),
          file: t.pick(LIVE) ?? "src/a.ts",
        }),
        prop: ({ name, w, file }) =>
          Effect.sync(() => {
            const fault = FAULTS[name];
            const { input, codes } = fault({ w, file });
            const v = gate(input);
            assert.deepStrictEqual(
              codesOf(v),
              Arr.sort(codes, Order.String),
              `${name} ${file} ${JSON.stringify(v.violations)}`
            );
            assert.strictEqual(v.accepted, codes.length === 0);
            const edited =
              Str.endsWith("MayDrop")(name) ||
              name === "deletedFileUndisclosed" ||
              Str.startsWith("deletedSource")(name) ||
              Str.startsWith("touchedFileFlag")(name) ||
              name === "unchangedExportInTouchedFile" ||
              name === "touchedFileWithoutSymbols";
            const touched = name === "emptyHead" ? LIVE : [file];
            assert.deepStrictEqual(
              v.touchedFiles,
              edited || name === "emptyHead" ? touched : []
            );
          }),
      }),
    30_000
  );

  it.effect(
    "protects this repository's own specs.json against removing any one suite",
    () =>
      Effect.gen(function* () {
        const manifest = yield* ownManifest();
        const mbt = manifest.mbt ?? {};
        const side = (file: string) => ({ digest: digest(file), exports: [] });
        const names = Arr.dedupe([
          ...Rec.keys(mbt),
          ...Rec.keys(manifest.specs ?? {}),
          ...Arr.flatMap(Rec.values(mbt), (s) => [
            ...s.covers,
            ...Arr.map(s.breaks, (b) => b.file),
          ]),
          ...Arr.flatMap(Rec.values(manifest.specs ?? {}), (s) => s.covers),
        ]);
        const input: Input = {
          schemaVersion: C.COVERAGE_DROP_SCHEMA_VERSION,
          baseManifest: manifest,
          headManifest: manifest,
          files: Arr.map(names, (file) => ({
            path: file,
            base: side(file),
            head: side(file),
          })),
        };
        const same = C.evaluateCoverageDrop(input);
        assert.isTrue(same.accepted, JSON.stringify(same.violations));
        assert.isAtLeast(same.checkedFiles.length, 50);
        const verdict = yield* checkTape({
          seed: 0x0246_1004,
          runs: 6,
          gen: (t) => t.pick(Rec.keys(mbt)) ?? "",
          prop: (suite) =>
            Effect.sync(() => {
              const v = C.evaluateCoverageDrop({
                ...input,
                headManifest: { ...manifest, mbt: Rec.remove(mbt, suite) },
              });
              assert.isFalse(v.accepted);
              assert.strictEqual(
                Arr.filter(
                  v.violations,
                  (x) => x.code === "mutation-break-deleted"
                ).length,
                mbt[suite]?.breaks.length
              );
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
      }),
    30_000
  );

  it.effect(
    "matches an independent count of lost records under random suite and break removal",
    () =>
      Effect.gen(function* () {
        const seen = { accepted: 0, zero: 0, partial: 0 };
        const verdict = yield* checkTape({
          seed: 0x0246_1002,
          runs: 600,
          gen: (t) => {
            const base = genWorld(t);
            const head = mapSuites(base, (s) => {
              if (t.int(0, 3) === 0) return null;
              const breaks = Arr.filter(s.breaks, () => t.int(0, 5) !== 0);
              return breaks.length === 0 ? null : { ...s, breaks };
            });
            return {
              base,
              head,
              touched: Arr.filter(LIVE, () => t.int(0, 4) === 0),
              deleted: Arr.filter(
                LIVE.slice(t.int(0, 8)),
                () => t.int(0, 1) === 0
              ),
            };
          },
          prop: ({ base, head, touched, deleted }) =>
            Effect.sync(() => {
              const v = gate(inputOf({ base, head, touched, deleted }));
              const kept = Arr.filter(
                LIVE,
                (f) => !touched.includes(f) && !deleted.includes(f)
              );
              const count = (w: World, file: string) =>
                Arr.reduce(
                  w.suites,
                  0,
                  (n, s) =>
                    n + Arr.filter(s.breaks, (b) => b.file === file).length
                );
              const suites = (w: World, file: string) =>
                Arr.filter(w.suites, (s) => s.covers.includes(file)).length;
              const lost = Arr.reduce(
                LIVE,
                0,
                (n, f) =>
                  n +
                  count(base, f) -
                  (deleted.includes(f) ? 0 : count(head, f))
              );
              const has = (code: C.CoverageDropViolationCode) =>
                Arr.filter(v.violations, (x) => x.code === code);
              assert.strictEqual(has("mutation-break-deleted").length, lost);
              assert.deepStrictEqual(
                Arr.map(has("mutation-coverage-dropped"), (x) => x.target),
                Arr.filter(kept, (f) => count(head, f) === 0)
              );
              assert.deepStrictEqual(
                Arr.map(has("suite-coverage-dropped"), (x) => x.target),
                Arr.filter(kept, (f) => suites(head, f) === 0)
              );
              const targeted = Arr.dedupe([
                ...Arr.flatMap(head.suites, (s) => [
                  ...s.covers,
                  ...Arr.map(s.breaks, (b) => b.file),
                ]),
                ...Rec.values(head.models),
              ]);
              assert.deepStrictEqual(
                Arr.map(has("unresolved-file"), (x) => x.target),
                Arr.filter(deleted, (f) => targeted.includes(f))
              );
              assert.isFalse(v.accepted && lost > 0);
              assert.isFalse(v.accepted && deleted.length > 0);
              if (v.accepted) seen.accepted += 1;
              else if (has("mutation-coverage-dropped").length > 0)
                seen.zero += 1;
              else seen.partial += 1;
            }),
        });
        assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
        assert.isAtLeast(Math.min(seen.accepted, seen.zero, seen.partial), 5);
      }),
    30_000
  );
});
