import * as fs from "node:fs";
import * as path from "node:path";

import * as NodeServices from "@effect/platform-node/NodeServices";
import { assert } from "@effect/vitest";
import { loadSpecsManifest, selectFormalTargets } from "@milkenjoyer/formal";
import { checkTape } from "@milkenjoyer/formal/mbt";
import * as Arr from "effect/Array";
import * as Effect from "effect/Effect";
import * as Order from "effect/Order";
import * as R from "effect/Record";
import * as Result from "effect/Result";
import * as Str from "effect/String";

import { exhaustive } from "../../../core/src/exhaustive.fake.ts";
import {
  FORMAL_SHARD_TARGET_SECONDS,
  type FormalSuite,
  formalSuiteSeconds,
  MAX_FORMAL_SHARDS,
  packFormalShards,
  parseFormalSuites,
  splitOriginal,
} from "../select-shards.ts";
import {
  assertFormalShards,
  SAFE_EXTRA_FILES,
  selectShardOps,
} from "./assertions.fake.ts";
import {
  BALANCE_SECONDS,
  BREAKS,
  EMPTY_TRIGGERS,
  EXTRACTED_SUITES,
  LONGEST_SLOT_SECONDS,
  REPO_ROOT,
  SUITES,
} from "./fixtures.fake.ts";

const { outputOf } = selectShardOps;

const modelSchedule = (suites: ReadonlyArray<FormalSuite>, count: number) => {
  const shards = Arr.makeBy(count, (id) => ({
    id,
    seconds: 0,
    slots: new Array<number>(),
  }));
  const workers = Arr.flatMap(shards, (shard) =>
    Arr.makeBy(3, () => ({ shard, free: 0 }))
  );
  const numbered = [...suites].sort((a, b) =>
    a.breaks === b.breaks ? Order.String(a.path, b.path) : b.breaks - a.breaks
  );
  const jobs = Arr.map(numbered, (suite, index) => ({
    slot: index + 1,
    cost: formalSuiteSeconds(suite),
  }));
  for (const job of jobs.sort((a, b) => b.cost - a.cost)) {
    const [worker] = workers.sort((a, b) => {
      if (a.free !== b.free) return a.free - b.free;
      if (a.shard.seconds !== b.shard.seconds)
        return a.shard.seconds - b.shard.seconds;
      return a.shard.id - b.shard.id;
    });
    assert.isDefined(worker);
    worker.free += job.cost;
    worker.shard.seconds += job.cost;
    worker.shard.slots.push(job.slot);
  }
  return Arr.map(shards, ({ slots }) => slots);
};

const assertBalanced = (suites: ReadonlyArray<FormalSuite>) => {
  const shards = packFormalShards(suites);
  const work = Arr.reduce(
    suites,
    0,
    (sum, suite) => sum + formalSuiteSeconds(suite)
  );
  const expectedCount = Math.max(
    1,
    Math.min(
      suites.length,
      MAX_FORMAL_SHARDS,
      Math.ceil(work / FORMAL_SHARD_TARGET_SECONDS)
    )
  );
  assert.strictEqual(shards.length, expectedCount);
  const average = work / expectedCount;
  for (const { seconds } of shards) {
    assert.closeTo(seconds, average, BALANCE_SECONDS);
    if (expectedCount < MAX_FORMAL_SHARDS)
      assert.closeTo(seconds, FORMAL_SHARD_TARGET_SECONDS, BALANCE_SECONDS);
  }
  assert.deepStrictEqual(
    Arr.map(shards, ({ slots }) => slots),
    modelSchedule(suites, expectedCount)
  );
};

const assertGrowthBalance = (ordered: ReadonlyArray<FormalSuite>) => {
  const suites = Arr.map(ordered, (suite) => ({ ...suite }));
  let added = 0;
  while (added < 500) {
    const before = added;
    for (const suite of suites) {
      if (
        formalSuiteSeconds({ ...suite, breaks: suite.breaks + 1 }) >
        LONGEST_SLOT_SECONDS
      )
        continue;
      suite.breaks += 1;
      added += 1;
      if (added === 50 || added === 200 || added === 500)
        assertBalanced(suites);
      if (added === 500) return;
    }
    assert.isAbove(added, before);
  }
};

export const testManifestShardPacking = () =>
  Effect.gen(function* () {
    const manifest = yield* loadSpecsManifest(
      path.join(REPO_ROOT, "specs.json")
    );
    assert.deepStrictEqual([...manifest.problems], []);
    const entries = R.values(manifest.file.mbt ?? {});
    assert.strictEqual(SUITES.length, entries.length);
    assert.strictEqual(
      Arr.reduce(SUITES, 0, (sum, suite) => sum + suite.breaks),
      Arr.reduce(entries, 0, (sum, entry) => sum + entry.breaks.length)
    );
    assert.strictEqual(packFormalShards(SUITES).length, 25);
    assertBalanced(SUITES);
    const byCost = [...SUITES].sort(
      (a, b) => formalSuiteSeconds(a) - formalSuiteSeconds(b)
    );
    assertGrowthBalance(SUITES);
    assertGrowthBalance(byCost);
    assertGrowthBalance(byCost.reverse());
    assertBalanced(
      Arr.makeBy(210, (index) => ({
        path: `formal/uncapped-${index}.test.ts`,
        breaks: 19,
        inputs: EMPTY_TRIGGERS,
      }))
    );
    const known = Arr.map(SUITES, ({ path: suite }) => suite);
    const verdict = yield* checkTape({
      seed: 0x222_5107,
      runs: 200,
      gen: (t) =>
        Arr.take(
          Arr.makeBy(90, (index) => ({
            name:
              t.int(0, 1) === 1
                ? (known[index] ?? `formal/s${index}.test.ts`)
                : `formal/s${index}.test.ts`,
            breaks: t.int(0, 40),
          })),
          t.int(0, 90)
        ),
      prop: (entries) =>
        Effect.sync(() => {
          const suites = parseFormalSuites({
            mbt: R.fromEntries(
              Arr.map(entries, ({ name, breaks }) => [
                name,
                {
                  covers: ["docs/a.md"],
                  breaks: Arr.take(BREAKS, breaks),
                },
              ])
            ),
          });
          assert.deepStrictEqual(
            Arr.map(suites, ({ breaks }) => breaks),
            Arr.map(entries, ({ breaks }) => breaks)
          );
          const plan = { ids: ["formal"], fullFormal: true };
          assertFormalShards({
            out: outputOf(plan, [], suites),
            scoped: false,
            total: Math.max(1, suites.length),
            label: "generated",
          });
          const shards = packFormalShards(suites);
          assert.deepStrictEqual(
            packFormalShards([...suites].reverse()),
            shards
          );
          if (suites.length > 0)
            assert.deepStrictEqual(
              Arr.map(shards, ({ slots }) => slots),
              modelSchedule(suites, shards.length)
            );
          const longest = Math.max(0, ...Arr.map(suites, formalSuiteSeconds));
          for (const { seconds } of shards)
            assert.isAtMost(seconds, FORMAL_SHARD_TARGET_SECONDS + longest);
        }),
    });
    assert.strictEqual(verdict._tag, "Passed", JSON.stringify(verdict));
    for (const suite of SUITES)
      assert.isAtMost(
        formalSuiteSeconds(suite),
        LONGEST_SLOT_SECONDS,
        suite.path
      );
  }).pipe(Effect.provide(NodeServices.layer));

export const testSplitFamilySelection = () =>
  Effect.gen(function* () {
    const manifest = yield* loadSpecsManifest(
      path.join(REPO_ROOT, "specs.json")
    );
    assert.deepStrictEqual([...manifest.problems], []);
    const mbt = manifest.file.mbt ?? {};
    const suites = R.keys(mbt);
    const wrappers = Arr.flatMap(suites, (wrapper) =>
      Arr.filterMap(
        Arr.fromIterable(
          Str.matchAll(
            fs.readFileSync(path.join(REPO_ROOT, wrapper), "utf8"),
            /["'](\.{1,2}\/[^"'\n]+\.test\.ts)["']/gu
          )
        ),
        ([, specifier]) => {
          const original = path.posix.join(
            path.posix.dirname(wrapper),
            specifier ?? ""
          );
          return Arr.contains(suites, original)
            ? Result.succeed({ original, wrapper })
            : Result.failVoid;
        }
      )
    );
    const groupOf = (original: string): ReadonlyArray<string> => [
      original,
      ...Arr.map(
        Arr.filter(wrappers, (edge) => edge.original === original),
        (edge) => edge.wrapper
      ),
    ];
    const originals = Arr.dedupe(Arr.map(wrappers, (edge) => edge.original));
    const parts = Arr.filter(suites, (suite) => splitOriginal(suite) !== suite);
    assert.deepStrictEqual(
      wrappers,
      Arr.map(parts, (wrapper) => ({
        original: splitOriginal(wrapper),
        wrapper,
      }))
    );
    assert.deepStrictEqual(
      Arr.map(SUITES, ({ path: key, breaks }) => [key, breaks]),
      Arr.map(suites, (key) => [key, mbt[key]?.breaks.length])
    );
    const triples = (keys: ReadonlyArray<string>) =>
      Arr.flatMap(keys, (key) =>
        Arr.map(mbt[key]?.breaks ?? [], ({ file, find, replace }) =>
          JSON.stringify([file, find, replace])
        )
      );
    const identities = triples(suites);
    assert.strictEqual(new Set(identities).size, identities.length);
    const repo = {
      root: REPO_ROOT,
      tracked: [],
      file: manifest.file,
      manifestFiles: manifest.files,
      spockSpecs: [],
      decodeErrors: [],
    };

    const extracted = R.toEntries(EXTRACTED_SUITES);
    const extractedSuites: ReadonlyArray<string> = Arr.flatMap(
      extracted,
      ([original, family]) => [original, ...family.suites]
    );
    const families = [
      ...Arr.map(extracted, ([original, { suites: parts, ...family }]) => ({
        ...family,
        members: Arr.flatMap([original, ...parts], groupOf),
      })),
      ...Arr.map(
        Arr.filter(
          originals,
          (original) => !Arr.contains(extractedSuites, original)
        ),
        (original) => ({
          helper: undefined,
          members: groupOf(original),
        })
      ),
    ];
    const assigned = Arr.flatMap(families, ({ members }) => members);
    const expected = Arr.dedupe([...parts, ...originals, ...extractedSuites]);
    assert.deepStrictEqual(
      Arr.sort(assigned, Order.String),
      Arr.sort(expected, Order.String)
    );
    for (const { helper, members } of families) {
      assert.isAbove(members.length, 1);
      if (helper === undefined) continue;
      const importers = Arr.flatMap(
        Arr.filter(
          suites,
          (suite) =>
            path.posix.dirname(suite) === path.posix.dirname(helper) &&
            Str.includes(`"./${path.posix.basename(helper)}"`)(
              fs.readFileSync(path.join(REPO_ROOT, suite), "utf8")
            )
        ),
        groupOf
      );
      assert.isAbove(importers.length, 0, helper);
      for (const suite of importers) assert.include(members, suite, helper);
    }
    const edits = Arr.flatMap(families, (family) =>
      Arr.map(
        [
          ...family.members,
          ...(family.helper === undefined ? [] : [family.helper]),
        ],
        (file) => ({ ...family, file })
      )
    );

    const coverageVerdict = yield* exhaustive({
      axes: {
        edit: edits,
        extra: [undefined, ...SAFE_EXTRA_FILES, ...originals],
      },
      prop: ({ edit: { file, members }, extra }) =>
        Effect.sync(() => {
          const selection = selectFormalTargets(repo, {
            changed: extra === undefined ? [file] : [extra, file],
          });
          assert.isFalse(selection.all, file);
          assert.isFalse(selection.fallbackToAll, file);
          const selected = Arr.filter(members, (suite) =>
            Arr.contains(selection.mbt, suite)
          );
          assert.deepStrictEqual(selected, [...members], file);
          assert.deepStrictEqual(triples(selected), triples(members), file);
        }),
    });
    assert.strictEqual(
      coverageVerdict._tag,
      "Passed",
      JSON.stringify(coverageVerdict)
    );

    const omissions = Arr.flatMap(edits, ({ file, members }) =>
      Arr.map(
        Arr.filter(members, (suite) => suite !== file),
        (suite) => ({ file, members, suite })
      )
    );
    const omissionVerdict = yield* exhaustive({
      axes: {
        omission: omissions,
      },
      prop: ({ omission: { file, members, suite } }) =>
        Effect.sync(() => {
          const entry = mbt[suite];
          assert.isDefined(entry);
          const [head, ...tail] = Arr.filter(
            entry.covers,
            (covered) => covered !== file
          );
          assert.isDefined(head);
          const selection = selectFormalTargets(
            {
              ...repo,
              file: {
                ...manifest.file,
                mbt: {
                  ...mbt,
                  [suite]: { ...entry, covers: [head, ...tail] },
                },
              },
            },
            { changed: [file] }
          );
          assert.deepStrictEqual(
            Arr.filter(members, (member) =>
              Arr.contains(selection.mbt, member)
            ),
            Arr.filter(members, (member) => member !== suite),
            `${suite} without ${file}`
          );
        }),
    });
    assert.strictEqual(
      omissionVerdict._tag,
      "Passed",
      JSON.stringify(omissionVerdict)
    );
  }).pipe(Effect.provide(NodeServices.layer));
