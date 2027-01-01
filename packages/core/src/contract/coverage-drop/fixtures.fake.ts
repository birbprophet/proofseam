import * as fs from "node:fs";
import * as path from "node:path";
import { fileURLToPath } from "node:url";

import { assert } from "@effect/vitest";
import * as C from "@proofseam/core/contract";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as Rec from "effect/Record";
import * as Result from "effect/Result";
import * as S from "effect/Schema";
import * as Str from "effect/String";

import type { Tape } from "../../tape-replay.fake.ts";

export type Input = C.CoverageDropGateInput;
type Break = C.MutationBreak;
interface Suite {
  readonly path: string;
  readonly covers: ReadonlyArray<string>;
  readonly breaks: ReadonlyArray<Break>;
  readonly tests: ReadonlyArray<string>;
}
export interface World {
  readonly suites: ReadonlyArray<Suite>;
  readonly models: Readonly<Record<string, string>>;
}
export type Fault = (o: { readonly w: World; readonly file: string }) => {
  readonly input: Input;
  readonly codes: ReadonlyArray<C.CoverageDropViolationCode>;
};

export const LIVE = ["src/a.ts", "src/b.ts", "src/c.ts"] as const;
export const ZEROED = [
  "mutation-coverage-dropped",
  "suite-coverage-dropped",
  "symbol-mutation-coverage-dropped",
  "symbol-suite-coverage-dropped",
] as const;

const isLive = (file: string) => Arr.some(LIVE, (l) => l === file);
export const digest = (text: string) => C.sha256Digest(text);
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
export const inputOf = (o: {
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
  editExports: (
    xs: C.CoverageFileSide["exports"]
  ) => C.CoverageFileSide["exports"]
): Input => ({
  ...input,
  files: Arr.map(input.files, (f) => {
    const at = f[side];
    return f.path === file && at !== null
      ? { ...f, [side]: { ...at, exports: editExports(at.exports) } }
      : f;
  }),
});
export const genWorld = (t: Tape): World => ({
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
export const codesOf = (v: C.CoverageDropVerdict) =>
  Arr.sort(Arr.dedupe(Arr.map(v.violations, (x) => x.code)), Order.String);
export const gate = (input: Input): C.CoverageDropVerdict => {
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
export const firstSuite = (w: World) => Arr.getUnsafe(w.suites, 0);

export const MALFORMED: ReadonlyArray<(json: string) => string> = [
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

const REPO = fileURLToPath(new URL("../../../../../", import.meta.url));
const readUtf8 = (file: string): string =>
  new TextDecoder("utf-8", { fatal: true }).decode(fs.readFileSync(file));
const OwnManifestFile = S.Struct({
  ...C.CoverageManifest.fields,
  includes: S.optionalKey(S.Array(S.String)),
});
const decodeOwnManifestFile = S.decodeEffect(S.fromJsonString(OwnManifestFile));
export const ownManifest = Effect.fnUntraced(function* () {
  const root = yield* decodeOwnManifestFile(
    readUtf8(path.join(REPO, "specs.json"))
  );
  const mbt = { ...root.mbt };
  const specs = { ...root.specs };
  for (const inc of root.includes ?? []) {
    const child = yield* decodeOwnManifestFile(readUtf8(path.join(REPO, inc)));
    Object.assign(mbt, child.mbt);
    Object.assign(specs, child.specs);
  }
  const merged: C.CoverageManifest = {
    ...(root.critical === undefined ? {} : { critical: root.critical }),
    ...(root.arithmetic === undefined ? {} : { arithmetic: root.arithmetic }),
    specs,
    mbt,
  };
  return merged;
});

export const coverageDropOps = {
  discloseAll,
  edit,
  erased,
  excuseAll,
  excuseIn,
  mapSuites,
  nameKillers,
  withExports,
  without,
};
